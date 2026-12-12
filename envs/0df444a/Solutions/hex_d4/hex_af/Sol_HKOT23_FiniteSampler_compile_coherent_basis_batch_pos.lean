-- Prove2me | solution 1 for HKOT23.FiniteSampler.compile_coherent_basis_batch_pos
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:27:17.925529+00:00
-- url     : https://prove2.me/submissions/ec2ae808-5203-40d7-87cd-8ab3db4ccc82

import Theorems.hex_f3.hex_aa.Thm_HKOT23_FiniteSampler_compose_seeded_physical_circuits
import Theorems.hex_d7.hex_7a.Thm_HKOT23_FiniteSampler_seeded_adjoint_local_step
import Theorems.hex_01.hex_71.Thm_HKOT23_FiniteSampler_flattened_batch_matrix
import Theorems.hex_ce.hex_e9.Thm_HKOT23_FiniteSampler_batch_seed_coordinates
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Mathlib
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix ContinuousLinearMap InnerProductSpace MeasureTheory HKOT23
open scoped Matrix.Norms.L2Operator ENNReal

set_option maxHeartbeats 2000000
set_option linter.all false
open Thm49Primitives HKOT23.FiniteSampler

private theorem finRange_as_list (n : ℕ) : List.finRange n = List.ofFn (fun j : Fin n => j) := rfl

private theorem circuit_flatten_size {S : Set Gate} {n : ℕ} (l : List (Circuit S n)) :
    (Circuit.size l.flatten) = (l.map Circuit.size).sum := by
  rw [Circuit.size,List.length_flatten]; rfl

private theorem circuit_flatten_unitary {S : Set Gate} {n : ℕ} (l : List (Circuit S n)) :
    Circuit.unitary l.flatten = (l.map Circuit.unitary).reverse.prod := by
  induction l with
  | nil => simp [Circuit.unitary]
  | cons C l ih =>
    have H : Circuit.unitary (C++l.flatten) = Circuit.unitary l.flatten*C.unitary := by
      simp [Circuit.unitary,List.map_append,List.reverse_append,List.prod_append]
    change Circuit.unitary (C++l.flatten) = _
    rw [H,ih]
    simp only [List.map_cons,List.reverse_cons,List.prod_append,List.prod_cons,List.prod_nil,mul_one]

private theorem uniform_sum_bound {I : Type*} (f : I → ℕ) (B : ℕ)
    (h : ∀ i, f i ≤ B) (l : List I) : (l.map f).sum ≤ l.length*B := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    exact add_le_add (h i) ih |>.trans_eq (Nat.add_comm _ _)

private theorem unique_word_factor {I R : Type*} [DecidableEq I] [Monoid R]
    (M : R) (i : I) (l : List I) (hl : l.Nodup) :
    (l.map (fun j => if i=j then M else 1)).prod = if i ∈ l then M else 1 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj,hl₀⟩ := List.nodup_cons.mp hl
    by_cases H : i=j
    · subst j
      simp [ih hl₀,hj]
    · simp [H,Ne.symm H,ih hl₀]

private theorem word_adjoint {I : Type*} [Fintype I] [DecidableEq I]
    (M : List (Matrix I I ℂ)) : (M.reverse.prod)ᴴ = (M.map Matrix.conjTranspose).prod := by
  induction M with
  | nil => simp
  | cons A M ih =>
    simp only [List.reverse_cons,List.prod_append,List.prod_cons,List.prod_nil,mul_one,
      Matrix.conjTranspose_mul,List.map_cons,ih]
open Classical in
theorem solution :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (b m L h₀ : ℕ), 1 ≤ b → ∀
      (g : Qubits h₀ → Matrix.unitaryGroup (Qubits b) ℂ),
      (∀ w, ∃ (q : ℕ) (e : Fin q ↪ Fin b) (A : Matrix.unitaryGroup (Qubits q) ℂ),
        q ≤ 2 ∧ (g w).val = embedOp A.val e ∧
          ∀ i j, ∃ re im : Fin 11, A.val i j = ((re.val:ℂ)-5+((im.val:ℂ)-5)*Complex.I)/5) →
      ∃ (P : PureTomography b m)
        (seed : Qubits P.seedBits ≃ (Fin m → Qubits (L*h₀)))
        (loc : Fin m → Fin L → Fin h₀ ↪ Fin P.seedBits),
        P.HasSelectionSemantics ∧
        P.seedBits = m*L*h₀ ∧
        (∀ r j, ((P.basisCircuit r j).size : ℝ) ≤ K*(L:ℝ)) ∧
        (P.selection.size : ℝ)+(P.seedBits : ℝ) ≤
          K*(m:ℝ)*(L:ℝ)*(2:ℝ)^h₀*(h₀+1:ℝ) ∧
        (∀ r j t i, seed r j (finProdFinEquiv (t,i)) = r (loc j t i)) ∧
        ∀ r j, (P.basisCircuit r j).unitary =
          ((List.ofFn (fun t : Fin L => (g (r ∘ loc j t)).val)).reverse.prod)ᴴ := by 
  classical
  obtain ⟨K,hLocalStep⟩ := seeded_adjoint_local_step
  let C₀ : ℝ := K+1
  have hC₀ : 1 ≤ C₀ := by dsimp [C₀]; linarith [Nat.cast_nonneg (α := ℝ) K]
  refine ⟨C₀,hC₀,?_⟩
  intro b m L h₀ hb g hLocal
  let s := m*L*h₀
  let a := h₀+1
  let B := m*b
  obtain ⟨seed,loc,hLoc,_⟩ := batch_seed_coordinates m L h₀
  obtain ⟨E,T,reg,hFlat,hWire,hTensor,hSingle⟩ := flattened_batch_matrix m b
  obtain ⟨hOne,hStep⟩ := hLocalStep hb g hLocal
  choose basisGate hBasisGate hBasisMat using hOne
  let W (r : Qubits s) (j : Fin m) :=
    (List.ofFn (fun t : Fin L => basisGate (r ∘ loc j t))).reverse
  let basis (r : Qubits s) (j : Fin m) : Circuit gates12 b := (W r j).flatten
  have hBasisSize (r : Qubits s) (j : Fin m) : (basis r j).size ≤ L := by
    rw [show basis r j = (W r j).flatten from rfl,circuit_flatten_size]
    have H := uniform_sum_bound (fun t : Fin L => (basisGate (r ∘ loc j t)).size) 1
      (fun t => hBasisGate _) (List.finRange L).reverse
    simpa [W,finRange_as_list,List.map_reverse,List.map_map,List.map_ofFn,Function.comp_def] using H
  have hbasis (r : Qubits s) (j : Fin m) :
      (basis r j).unitary = ((List.ofFn (fun t : Fin L => (g (r ∘ loc j t)).val)).reverse.prod)ᴴ := by
    rw [show basis r j = (W r j).flatten from rfl,circuit_flatten_unitary]
    simp only [W,List.map_reverse,List.reverse_reverse,List.map_ofFn,Function.comp_def,hBasisMat,word_adjoint]
  have rawStep (j : Fin m) (t : Fin L) :
      ∃ D : Circuit gates12 (s+B+a), D.size ≤ 2^h₀*K*(h₀+1) ∧
        ∀ (r r' : Qubits s) (x y : Qubits B) (z : Qubits a),
          D.unitary (Fin.append (Fin.append r' y) z) (Fin.append (Fin.append r x) (fun _ => false)) =
            if r'=r ∧ z=(fun _ => false)
              then (embedOp (g (r ∘ loc j t)).valᴴ (reg j)) y x else 0 :=
    hStep (loc j t) (reg j)
  choose D hD hDaction using rawStep
  let Z := 2^h₀*K*(h₀+1)
  have byCopy (j : Fin m) :
      ∃ D' : Circuit gates12 (s+B+a), D'.size ≤ L*Z ∧
        ∀ (r r' : Qubits s) (x y : Qubits B) (z : Qubits a),
          D'.unitary (Fin.append (Fin.append r' y) z) (Fin.append (Fin.append r x) (fun _ => false)) =
            if r'=r ∧ z=(fun _ => false) then (embedOp (basis r j).unitary (reg j)) y x else 0 := by
    let l := (List.ofFn (fun t : Fin L =>
      ((fun r : Qubits s => embedOp (g (r ∘ loc j t)).valᴴ (reg j)),D j t))).reverse
    have H : ∀ Q ∈ l, ∀ (r r' : Qubits s) (x y : Qubits B) (z : Qubits a),
        Q.2.unitary (Fin.append (Fin.append r' y) z) (Fin.append (Fin.append r x) (fun _ => false)) =
          if r'=r ∧ z=(fun _ => false) then Q.1 r y x else 0 := by
      intro Q hQ
      obtain ⟨t,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hQ)
      exact hDaction j t
    obtain ⟨D',hSize,hAct⟩ := compose_seeded_physical_circuits s B a l H
    refine ⟨D',?_,?_⟩
    · rw [hSize]
      have H := uniform_sum_bound (fun t : Fin L => (D j t).size) Z
        (fun t => hD j t) (List.finRange L).reverse
      simpa only [l,finRange_as_list,List.map_reverse,List.map_map,List.map_ofFn,Function.comp_def,
        List.length_reverse,List.length_ofFn] using H
    · intro r r' x y z
      have H := hAct r r' x y z
      let F : Matrix (Qubits b) (Qubits b) ℂ →* Matrix (Qubits B) (Qubits B) ℂ :=
        { toFun := fun M => embedOp M (reg j)
          map_one' := embedOp_one _
          map_mul' := fun A B => embedOp_mul A B (reg j) }
      have Hprod : (l.map (fun O => O.1 r)).reverse.prod = F (basis r j).unitary := by
        simp only [l,List.map_reverse,List.reverse_reverse,List.map_ofFn,Function.comp_def]
        rw [hbasis,word_adjoint,map_list_prod,List.map_ofFn,List.map_ofFn]
        rfl
      rw [Hprod] at H
      exact H
  choose D' hD' hD'act using byCopy
  let l := List.ofFn (fun j : Fin m =>
    ((fun r : Qubits s => embedOp (basis r j).unitary (reg j)),D' j))
  have hl : ∀ Q ∈ l, ∀ (r r' : Qubits s) (x y : Qubits B) (z : Qubits a),
      Q.2.unitary (Fin.append (Fin.append r' y) z) (Fin.append (Fin.append r x) (fun _ => false)) =
      if r'=r ∧ z=(fun _ => false) then Q.1 r y x else 0 := by
    intro Q hQ
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hQ
    exact hD'act j
  obtain ⟨selection,hSize,hAct⟩ := compose_seeded_physical_circuits s B a l hl
  have hSelectSize : selection.size ≤ m*(L*Z) := by
    rw [hSize]
    have H := uniform_sum_bound (fun j : Fin m => (D' j).size) (L*Z) hD' (List.finRange m)
    simpa only [l,finRange_as_list,List.map_ofFn,Function.comp_def,List.length_ofFn] using H
  have hTensorWord (r : Qubits s) : (l.map (fun O => O.1 r)).reverse.prod =
      T (fun j => (basis r j).unitary) := by
    let ins (j : Fin m) (k : Fin m) : Matrix (Qubits b) (Qubits b) ℂ :=
      if k=j then (basis r j).unitary else 1
    have et (j : Fin m) : T (ins j) = embedOp (basis r j).unitary (reg j) := by
      exact hSingle j _
    let copies := (List.finRange m).reverse
    have Eprod : (copies.map ins).prod = fun j => (basis r j).unitary := by
      funext j
      let ev : (Fin m → Matrix (Qubits b) (Qubits b) ℂ) →*
            Matrix (Qubits b) (Qubits b) ℂ :=
        { toFun := fun x => x j
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      change ev (copies.map ins).prod = _
      rw [map_list_prod,List.map_map]
      have H := unique_word_factor (basis r j).unitary j copies (List.nodup_reverse.mpr (List.nodup_finRange m))
      have hentry : (fun k : Fin m => ev (ins k)) =
          fun k => if j=k then (basis r j).unitary else 1 := by
        funext k
        by_cases H : j=k
        · subst k
          simp [ev,ins]
        · simp [ev,ins,H]
      simpa only [copies,hentry,Function.comp_def,List.mem_reverse,List.mem_finRange,if_true] using H
    rw [← Eprod,map_list_prod,List.map_map]
    simp only [l,List.map_ofFn,Function.comp_def,et,copies,finRange_as_list,List.map_reverse]
  let P : PureTomography b m :=
    { seedBits := s
      basisCircuit := basis
      selectionAncillas := a
      selection := selection
      workspace := 0
      post := []
      width := 0
      fractionalBits := 0
      realWires := fun _ => ⟨Fin.elim0,fun i => Fin.elim0 i⟩
      imagWires := fun _ => ⟨Fin.elim0,fun i => Fin.elim0 i⟩ }
  refine ⟨P,seed,loc,?_,rfl,?_,?_,hLoc,hbasis⟩
  · intro r r' x y z
    have H := hAct r r' (E x) (E y) z
    rw [hTensorWord,hTensor] at H
    simpa only [hFlat] using H
  · intro r j
    have H : ((basis r j).size:ℝ) ≤ L := by exact_mod_cast hBasisSize r j
    exact H.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hC₀)
  · change (selection.size:ℝ)+(s:ℝ) ≤ C₀*(m:ℝ)*(L:ℝ)*(2:ℝ)^h₀*(h₀+1:ℝ)
    have H : (selection.size:ℝ) ≤ (m:ℝ)*((L:ℝ)*((2:ℝ)^h₀*K*(h₀+1))) := by
      exact_mod_cast hSelectSize
    have hPow : 1 ≤ (2:ℝ)^h₀ := one_le_pow₀ (by norm_num)
    have hExtra : (h₀:ℝ) ≤ (2:ℝ)^h₀*(h₀+1) := by
      have HH := le_mul_of_one_le_left (show 0 ≤ (h₀:ℝ)+1 by positivity) hPow
      linarith
    have hh := mul_le_mul_of_nonneg_left hExtra (show 0 ≤ (m:ℝ)*(L:ℝ) by positivity)
    dsimp [C₀,s]
    push_cast
    nlinarith
