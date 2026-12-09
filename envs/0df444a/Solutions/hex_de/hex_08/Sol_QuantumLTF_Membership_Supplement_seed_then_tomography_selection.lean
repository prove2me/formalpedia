-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.seed_then_tomography_selection
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T01:05:24.798791+00:00
-- url     : https://prove2.me/submissions/f69afd52-2ee0-4530-b3a4-ce39ea264235

import Theorems.hex_21.hex_9f.Thm_QuantumLTF_Membership_Supplement_tomography_selection_action
import Theorems.hex_48.hex_50.Thm_QuantumLTF_Membership_Supplement_circuit_place_on_wires
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Mathlib
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Example Thm410Router

private noncomputable def fill {n m : ℕ} (e : Fin n ↪ Fin m) (y : Qubits m) :
    Qubits n ↪ Qubits m :=
  ⟨updateOn e y,fun x z h => by
    funext j
    simpa [updateOn_apply_emb] using congrFun h (e j)⟩

private theorem fill_range {n m : ℕ} (e : Fin n ↪ Fin m) (y z : Qubits m) :
    z ∈ Set.range (fill e y) ↔ ∀ i ∉ Set.range e, y i = z i := by
  constructor
  · rintro ⟨x,rfl⟩ i hi
    exact (updateOn_apply_not_mem _ _ _ hi).symm
  · intro h
    refine ⟨z ∘ e, ?_⟩
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      exact updateOn_apply_emb e y (z ∘ e) j
    · exact (updateOn_apply_not_mem _ _ _ hi).trans (h i hi)

private theorem fiber {n m : ℕ} (e : Fin n ↪ Fin m) (U : Matrix (Qubits n) (Qubits n) ℂ)
    (ψ : EuclideanSpace ℂ (Qubits m)) (y : Qubits m) :
    act (embedOp U e) ψ y = ∑ x : Qubits n, U (y ∘ e) x * ψ (updateOn e y x) := by
  classical
  change (∑ z, embedOp U e y z * ψ z) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (fill e y)))]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro x _
    have H := (fill_range e y (fill e y x)).mp (Set.mem_range_self x)
    change ∀ i ∉ Set.range e, y i = updateOn e y x i at H
    change embedOp U e y (updateOn e y x) * ψ (updateOn e y x) = _
    rw [embedOp,Matrix.of_apply,if_pos H,updateOn_comp]
  · intro z _ h
    have H : z ∉ Set.range (fill e y) := by simpa using h
    rw [embedOp,Matrix.of_apply,if_neg (mt (fill_range e y z).mpr H),zero_mul]

private theorem act_product {m : ℕ} (A B : Matrix (Qubits m) (Qubits m) ℂ)
    (v : EuclideanSpace ℂ (Qubits m)) : act (A*B) v = act A (act B v) := by
  simp [act, Matrix.mulVec_mulVec]

private theorem clean_fiber {n m : ℕ} (e : Fin n ↪ Fin m)
    (U : Matrix (Qubits n) (Qubits n) ℂ) (ψ : EuclideanSpace ℂ (Qubits m))
    (h : ∀ y, y ∘ e ≠ (fun _ => false) → ψ y = 0) (y : Qubits m) :
    act (embedOp U e) ψ y = U (y ∘ e) (fun _ => false) * ψ (updateOn e y (fun _ => false)) := by
  classical
  rw [fiber,Finset.sum_eq_single (fun _ => false)]
  · intro x _ hne
    rw [h _ (by rwa [updateOn_comp]),mul_zero]
  · simp

open QuantumLTF.Membership QuantumLTF.Membership.Supplement Thm49Primitives HKOT23

private theorem seed_normSq (k : ℕ) :
    Complex.normSq ((((Real.sqrt 2)⁻¹ ^ k : ℝ) : ℂ)) =
      (Fintype.card (Qubits k):ℝ)⁻¹ := by
  have H : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  rw [Complex.normSq_ofReal, ← pow_two, ← pow_mul, Nat.mul_comm, pow_mul, inv_pow, H]
  simp [Qubits,Fintype.card_fun, Fintype.card_bool, inv_pow]

theorem solution {b m : ℕ} (P : PureTomography b m) (hP : P.HasSelectionSemantics) :
    ∃ C : Circuit gates12 (P.seedBits+m*b+P.selectionAncillas),
      C.size = P.seedBits+P.selection.size ∧
      ∀ (u : EuclideanSpace ℂ (Qubits b)) (r : Qubits P.seedBits)
        (y : Fin m → Qubits b) (a : Qubits P.selectionAncillas),
        let emb : Fin P.seedBits ↪ Fin (P.seedBits+m*b+P.selectionAncillas) :=
          (Fin.castAddEmb (m*b)).trans (Fin.castAddEmb P.selectionAncillas)
        let ψ : EuclideanSpace ℂ (Qubits (P.seedBits+m*b+P.selectionAncillas)) :=
          WithLp.toLp 2 fun z =>
            if (∀ i : Fin P.seedBits, z (emb i) = false) ∧
              (∀ i : Fin P.selectionAncillas, z (Fin.natAdd (P.seedBits+m*b) i) = false) then
              ∏ j : Fin m, u (fun i : Fin b =>
                z ((Fin.natAdd P.seedBits (finProdFinEquiv (j,i))).castAdd P.selectionAncillas))
            else 0
        let c : ℂ := (((Real.sqrt 2)⁻¹ ^ P.seedBits : ℝ) : ℂ)
        Complex.normSq c = (Fintype.card (Qubits P.seedBits):ℝ)⁻¹ ∧
        act C.unitary ψ (Fin.append (Fin.append r (PureTomography.flatSamples y)) a) =
          if a = (fun _ => false) then c * ∏ j, act (P.basisCircuit r j).unitary u (y j) else 0 := by
  let emb : Fin P.seedBits ↪ Fin (P.seedBits+m*b+P.selectionAncillas) :=
    (Fin.castAddEmb (m*b)).trans (Fin.castAddEmb P.selectionAncillas)
  let H := (hadamardLayer P.seedBits).toCircuit
  let placed : Circuit gates12 (P.seedBits+m*b+P.selectionAncillas) := H.map (fun g => (⟨g.gate,g.mem,g.wires.trans emb⟩ :
    GateApp gates12 (P.seedBits+m*b+P.selectionAncillas)))
  have hp := circuit_place_on_wires emb H
  refine ⟨placed++P.selection,?_,?_⟩
  · rw [show Circuit.size (placed++P.selection) = placed.size+P.selection.size from List.length_append ..]
    rw [show placed.size = H.size from hp.1]
    exact congrArg (· + P.selection.size) (hadamardLayer_size _)
  intro u r y a e' ψ c
  refine ⟨seed_normSq _,?_⟩
  have hψ (z : Qubits (P.seedBits+m*b+P.selectionAncillas))
      (hz : z ∘ emb ≠ (fun _ => false)) : ψ z = 0 := by
    change (if (∀ i, z (emb i) = false) ∧ _ then _ else 0) = _
    rw [if_neg]
    exact fun h => hz (funext h.1)
  have he (j : Fin P.selectionAncillas) : Fin.natAdd (P.seedBits+m*b) j ∉ Set.range emb := by
    rintro ⟨i,h⟩
    have H := congrArg Fin.val h
    change i.val = P.seedBits+m*b+j.val at H
    omega
  have hs (j : Fin m) (i : Fin b) :
      (Fin.natAdd P.seedBits (finProdFinEquiv (j,i))).castAdd P.selectionAncillas ∉ Set.range emb := by
    rintro ⟨k,h⟩
    have H := congrArg Fin.val h
    change k.val = P.seedBits+(finProdFinEquiv (j,i)).val at H
    omega
  have coeff (z : Qubits P.seedBits) : hadamardN P.seedBits z (fun _ => false) = c := by
    have h : dotBits (fun _ => false) z = false := by
      unfold dotBits
      exact Finset.sum_eq_zero (fun i _ => Bool.false_and _)
    simp [hadamardN,h,c]
  have hAct : act placed.unitary ψ =
      (WithLp.toLp 2 fun z =>
        if ∀ i : Fin P.selectionAncillas, z (Fin.natAdd (P.seedBits+m*b) i) = false then
          c * ∏ j : Fin m, u (fun i : Fin b =>
            z ((Fin.natAdd P.seedBits (finProdFinEquiv (j,i))).castAdd P.selectionAncillas)) else 0) := by
    ext z
    rw [show placed.unitary = embedOp H.unitary emb from hp.2,
      show H.unitary = hadamardN P.seedBits from hadamardLayer_unitary _,clean_fiber _ _ _ hψ,coeff]
    have hc (i : Fin P.seedBits) : updateOn emb z (fun _ => false) (emb i) = false :=
      updateOn_apply_emb _ _ _ i
    change c * (if (∀ i, updateOn emb z (fun _ => false) (emb i) = false) ∧ _ then _ else 0) = _
    simp [hc,updateOn_apply_not_mem _ _ _ (he _),updateOn_apply_not_mem _ _ _ (hs _ _),mul_ite]
  change act (Circuit.unitary (placed++P.selection)) ψ _ = _
  rw [circuit_unitary_append,act_product,hAct]
  exact tomography_selection_action P hP u c r y a
