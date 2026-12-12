-- Prove2me | solution 1 for HKOT23.FiniteSampler.seeded_adjoint_local_step
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:28:52.247071+00:00
-- url     : https://prove2.me/submissions/29515f7e-c4d8-414e-8be3-a1a6ec1c9279

import Mathlib
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Theorems.hex_c5.hex_ae.Thm_HKOT23_FiniteSampler_uniform_controlled_synthesis_for_finite_entries
import Theorems.hex_ac.hex_1d.Thm_HKOT23_FiniteSampler_placed_seed_gate_branch
import Theorems.hex_25.hex_ab.Thm_HKOT23_FiniteSampler_seed_code_multiplexer
import Theorems.hex_7e.hex_33.Thm_HKOT23_FiniteSampler_single_local_gate_circuit

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

open Matrix QAlgorithms QuantumLTF.Membership Thm49Primitives HKOT23.FiniteSampler

open Classical in
theorem solution :
    ∃ K : ℕ, ∀ {b h : ℕ}, 1 ≤ b →
      ∀ (g : Qubits h → Matrix.unitaryGroup (Qubits b) ℂ),
        (∀ w, ∃ (q : ℕ) (e : Fin q ↪ Fin b) (A : Matrix.unitaryGroup (Qubits q) ℂ),
          q ≤ 2 ∧ (g w).val = embedOp A.val e ∧
          ∀ i j, ∃ re im : Fin 11, A.val i j = ((re.val:ℂ)-5+((im.val:ℂ)-5)*Complex.I)/5) →
        (∀ w, ∃ C : Circuit gates12 b, C.size ≤ 1 ∧ C.unitary = (g w).valᴴ) ∧
        ∀ {s B : ℕ} (loc : Fin h ↪ Fin s) (register : Fin b ↪ Fin B),
          ∃ C : Circuit gates12 (s+B+(h+1)), C.size ≤ 2^h*K*(h+1) ∧
            ∀ (r r' : Qubits s) (x y : Qubits B) (a : Qubits (h+1)),
              C.unitary (Fin.append (Fin.append r' y) a) (Fin.append (Fin.append r x) (fun _ => false)) =
                if r'=r ∧ a=(fun _ => false) then (embedOp (g (r ∘ loc)).valᴴ register) y x else 0 := by
  classical
  let F : Finset ℂ :=
    (Finset.univ : Finset (Fin 11 × Fin 11)).image
      (fun z => star (((z.1.val:ℂ)-5+((z.2.val:ℂ)-5)*Complex.I)/5))
  obtain ⟨K₀,h₀⟩ := uniform_controlled_synthesis_for_finite_entries 0 F
  obtain ⟨K₁,h₁⟩ := uniform_controlled_synthesis_for_finite_entries 1 F
  obtain ⟨K₂,h₂⟩ := uniform_controlled_synthesis_for_finite_entries 2 F
  let K := K₀+K₁+K₂
  refine ⟨K+24,?_⟩
  intro b h hb g hLocal
  have H (w : Qubits h) :
      ∃ (q : ℕ) (e : Fin q ↪ Fin b) (U : Matrix.unitaryGroup (Qubits q) ℂ),
        q ≤ 2 ∧ (g w).valᴴ = embedOp U.val e ∧ ∀ i j, U.val i j ∈ F := by
    obtain ⟨q,e,A,hq,hA,hEntry⟩ := hLocal w
    refine ⟨q,e,A⁻¹,hq,?_,?_⟩
    · rw [hA]
      exact (embedOp_star A.val e).symm
    · intro i j
      obtain ⟨re,im,H⟩ := hEntry j i
      refine Finset.mem_image.mpr ⟨(re,im),Finset.mem_univ _,?_⟩
      change star (((re.val:ℂ)-5+((im.val:ℂ)-5)*Complex.I)/5) = star (A.val j i)
      rw [H]
  refine ⟨?_,?_⟩
  · intro w
    obtain ⟨q,e,U,hq,hU,_⟩ := H w
    rw [hU]
    exact single_local_gate_circuit hb hq e U
  intro s B loc register
  have code (w : Qubits h) :
      ∃ C : Circuit gates12 (s+B+(h+1)), C.size ≤ K+24*(h+1) ∧
        ∀ (r r' : Qubits s) (x y : Qubits B) (a : Qubits (h+1)),
          C.unitary (Fin.append (Fin.append r' y) a) (Fin.append (Fin.append r x) (fun _ => false)) =
            if r'=r ∧ a=(fun _ => false) then
              (if r ∘ loc=w then embedOp (g w).valᴴ register else 1) y x else 0 := by
    obtain ⟨q,e,U,hq,hU,hF⟩ := H w
    have T : ∃ G : Circuit gates12 (q+1), G.size ≤ K ∧
        ∀ x y, G.unitary x y =
          if x (Fin.last q) = y (Fin.last q) then
            if x (Fin.last q) then U.val (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
            else (1 : Matrix (Qubits q) (Qubits q) ℂ) (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
          else 0 := by
      interval_cases q
      · obtain ⟨G,hs,h⟩ := h₀ U hF
        exact ⟨G,hs.trans (by dsimp [K]; omega),h⟩
      · obtain ⟨G,hs,h⟩ := h₁ U hF
        exact ⟨G,hs.trans (by dsimp [K]; omega),h⟩
      · obtain ⟨G,hs,h⟩ := h₂ U hF
        exact ⟨G,hs.trans (by dsimp [K]; omega),h⟩
    obtain ⟨G,hG,hC⟩ := T
    obtain ⟨C,hCSize,hCU⟩ := placed_seed_gate_branch loc (e.trans register) w U.val G hG hC
    refine ⟨C,hCSize,?_⟩
    intro r r' x y a
    have E : embedOp (g w).valᴴ register = embedOp U.val (e.trans register) := by
      rw [hU,embedOp_embedOp]
    rw [E]
    exact hCU r r' x y a
  choose D hD hDC using code
  obtain ⟨C,hC,hU⟩ := seed_code_multiplexer h s B (h+1) (K+24*(h+1)) loc
    (fun w => embedOp (g w).valᴴ register) D hD hDC
  refine ⟨C,hC.trans ?_,hU⟩
  have E : K+24*(h+1) ≤ (K+24)*(h+1) := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left K (show 1 ≤ h+1 by omega)) _
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2^h) E
