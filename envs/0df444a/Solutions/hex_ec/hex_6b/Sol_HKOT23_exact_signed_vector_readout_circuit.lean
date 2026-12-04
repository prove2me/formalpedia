-- Prove2me | solution 1 for HKOT23.exact_signed_vector_readout_circuit
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-04T01:49:11.604583+00:00
-- url     : https://prove2.me/submissions/278cfbfe-70ff-44fc-8710-31b96259aa40

import Mathlib
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_f2.hex_cd.Def_Section5Verified_Section5TwosComplement
import Definitions.hex_69.hex_3a.Def_Section5Verified_Section5SignedDotCircuit
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev

import Theorems.hex_f2.hex_bf.Thm_section5_dyadic_public_output_circuit
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Thm49Primitives
theorem solution
    {N W a f : ℕ} (src dst : Fin N → Fin (a+1) ↪ Fin W)
    (hpair : ∀ i j, i ≠ j → ∀ e k, dst i e ≠ dst j k)
    (hdisj : ∀ i j e k, src i e ≠ dst j k) :
    ∃ c : Circuit gatesRev W, c.size ≤ 2*(a+1)*N ∧
      ∀ z : Qubits W, (∀ i e, z (dst i e)=false) →
        (∀ i, -(2:ℤ)^a ≤ section5_integer_bit_value (section5_twos_coefficient (a+1)) (z ∘ src i)) →
        (∀ i, section5_integer_bit_value (section5_twos_coefficient (a+1)) (z ∘ src i) < (2:ℤ)^a) →
        ∃ z' : Qubits W, act c.unitary (ket z)=ket z' ∧
          (∀ j, (∀ i, j ∉ Set.range (dst i)) → z' j=z j) ∧
          ∀ i, readFp (⟨fun e => dst i e.rev, fun _ _ h => Fin.rev_injective ((dst i).injective h)⟩) f z' =
            (section5_integer_bit_value (section5_twos_coefficient (a+1)) (z ∘ src i):ℝ)/(2:ℝ)^f := by
  classical
  let rev (i : Fin N) : Fin (a+1) ↪ Fin W :=
    ⟨fun e => dst i e.rev, fun _ _ h => Fin.rev_injective ((dst i).injective h)⟩
  let value (z : Qubits W) (i : Fin N) :=
    section5_integer_bit_value (section5_twos_coefficient (a+1)) (z ∘ src i)
  have hc (i : Fin N) : ∃ c : Circuit gatesRev W, c.size ≤ 2*(a+1) ∧
      ∀ z : Qubits W, (∀ e, z (dst i e)=false) →
        -(2:ℤ)^a ≤ value z i → value z i < (2:ℤ)^a →
        ∃ z' : Qubits W, act c.unitary (ket z)=ket z' ∧
          (∀ j, j ∉ Set.range (dst i) → z' j=z j) ∧
          readFp (rev i) f z' = (value z i : ℝ)/(2:ℝ)^f := by
    obtain ⟨c,hsize,hact⟩ := section5_dyadic_public_output_circuit (src i) (dst i) 0 (by omega) (hdisj i i)
    refine ⟨c,hsize,?_⟩
    intro z hzero hlo hhi
    obtain ⟨z',hz',hkeep,hread⟩ := hact z hzero
    have hh := hread f (by simpa [value] using hlo) (by simpa [value] using hhi)
    exact ⟨z',hz',hkeep,by simpa [rev,value] using hh⟩
  have hall (s : Finset (Fin N)) :
      ∃ c : Circuit gatesRev W, c.size ≤ 2*(a+1)*s.card ∧
        ∀ z : Qubits W, (∀ i e, z (dst i e)=false) →
          (∀ i, -(2:ℤ)^a ≤ value z i) → (∀ i, value z i < (2:ℤ)^a) →
          ∃ z' : Qubits W, act c.unitary (ket z)=ket z' ∧
            (∀ j, (∀ i ∈ s, j ∉ Set.range (dst i)) → z' j=z j) ∧
            ∀ i ∈ s, readFp (rev i) f z' = (value z i : ℝ)/(2:ℝ)^f := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨[],by simp [Circuit.size],?_⟩
      intro z _ _ _
      exact ⟨z,by simp [Circuit.unitary,act],fun _ _ => rfl,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨P,hP,hact⟩ := ih
      obtain ⟨Q,hQ,hnew⟩ := hc i
      refine ⟨P++Q,?_,?_⟩
      · have hsize : Circuit.size (P++Q) = P.size+Q.size := by simp [Circuit.size]
        rw [hsize,Finset.card_insert_of_notMem hi,Nat.mul_add,Nat.mul_one]
        exact Nat.add_le_add hP hQ
      · intro z hz hlo hhi
        obtain ⟨z',hz',hkeep,hread⟩ := hact z hz hlo hhi
        have hzero (e : Fin (a+1)) : z' (dst i e)=false := by
          rw [hkeep _ (fun j hj ⟨k,hk⟩ => hpair j i (fun h => hi (h ▸ hj)) k e hk)]
          exact hz i e
        have hval : value z' i = value z i := by
          have hv : z' ∘ src i = z ∘ src i := by
            funext e
            exact hkeep _ (fun j _ ⟨k,hk⟩ => hdisj i j e k hk.symm)
          simp only [value,hv]
        obtain ⟨z'',hz'',hkeep',hread'⟩ := hnew z' hzero
          (by rw [hval]; exact hlo i) (by rw [hval]; exact hhi i)
        refine ⟨z'',?_,?_,?_⟩
        · rw [circuit_unitary_append,act_mul,hz',hz'']
        · intro j hj
          rw [hkeep' j (hj i (Finset.mem_insert_self _ _)),
            hkeep j (fun k hk => hj k (Finset.mem_insert_of_mem hk))]
        · intro j hj
          rcases Finset.mem_insert.mp hj with h | h
          · subst j
            rwa [hval] at hread'
          · have hv : z'' ∘ rev j = z' ∘ rev j := by
              funext e
              exact hkeep' _ (fun ⟨k,hk⟩ => hpair i j (fun he => hi (he.symm ▸ h)) k e.rev hk)
            unfold readFp
            rw [hv]
            exact hread j h
  obtain ⟨c,hsize,hact⟩ := hall Finset.univ
  refine ⟨c,by simpa using hsize,?_⟩
  intro z hz hlo hhi
  obtain ⟨z',hz',hkeep,hread⟩ := hact z hz hlo hhi
  exact ⟨z',hz',fun j hj => hkeep j (fun i _ => hj i),fun i => hread i (Finset.mem_univ _)⟩
