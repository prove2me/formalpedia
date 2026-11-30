-- Prove2me | solution 1 for SharpPauliEntanglement.Exact.tree_hamiltonian_gibbs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:46:58.763921+00:00
-- url     : https://prove2.me/submissions/650d352a-b4ba-41d8-8e68-fc1e32a5641c

import Definitions.hex_1a.hex_a1.Def_SharpPauliEntanglement_Exact_PauliLib2
import Definitions.hex_b3.hex_41.Def_SharpPauliEntanglement_Exact_TreeHamiltonian
set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators Matrix
namespace SPE_PL41
open SharpPauliEntanglement.Exact
def fac (a c : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if xor i j = a then (if c && j then -1 else 1) else 0
theorem fac_mul (a c a' c' : Bool) :
    fac a c * fac a' c' = (if c && a' then (-1 : ℂ) else 1) • fac (xor a a') (xor c c') := by
  ext i j
  cases a <;> cases c <;> cases a' <;> cases c' <;> cases i <;> cases j <;>
    simp [fac, Matrix.mul_apply, Fintype.sum_bool]
theorem fac_transpose (a c : Bool) :
    (fac a c)ᵀ = (if a && c then (-1 : ℂ) else 1) • fac a c := by
  ext i j
  cases a <;> cases c <;> cases i <;> cases j <;> simp [fac]
theorem fac_conjTranspose (a c : Bool) :
    (fac a c)ᴴ = (if a && c then (-1 : ℂ) else 1) • fac a c := by
  ext i j
  cases a <;> cases c <;> cases i <;> cases j <;> simp [fac]
theorem fac_trace (a c : Bool) : (fac a c).trace = if a || c then 0 else 2 := by
  cases a <;> cases c <;> simp [fac, Matrix.trace, Fintype.sum_bool] <;> norm_num
theorem fac_ff : fac false false = 1 := by
  ext i j; cases i <;> cases j <;> simp [fac]
theorem pauli1_one : pauli1 1 = fac true false := by
  ext i j; cases i <;> cases j <;> simp [pauli1, fac, QAlgorithms.pauliX]
theorem pauli1_three : pauli1 3 = fac false true := by
  ext i j; cases i <;> cases j <;> simp [pauli1, fac, QAlgorithms.pauliZ]
theorem pauli1_zero : pauli1 0 = fac false false := by
  rw [fac_ff]; simp [pauli1]
theorem tensorOp_smul' {Q : Type} [Fintype Q] (c : Q → ℂ) (M : Q → Matrix Bool Bool ℂ) :
    tensorOp (fun q => c q • M q) = (∏ q, c q) • tensorOp M := by
  ext a b
  simp [tensorOp, Finset.prod_mul_distrib]
section Generic
variable {V E Q : Type} [Fintype V] [Fintype E] [Fintype Q] [DecidableEq V] [DecidableEq Q]
variable (par chi : E → V) (eQ : Q ≃ E × Bool)
def QU (U : Finset V) : Op Q :=
  tensorOp (fun q => fac (decide (par (eQ q).1 ∈ U)) (decide (chi (eQ q).1 ∈ U)))
omit [Fintype V] in
theorem prod_pairs (g : E → ℂ) : ∏ q, g (eQ q).1 = ∏ e, g e ^ 2 := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  rw [Fintype.prod_equiv eQ (fun q => g (eQ q).1) (fun x => g x.1) (fun q => rfl),
    Fintype.prod_prod_type]
  simp [Fintype.prod_bool, pow_two]
omit [Fintype V] in
theorem xor_mem (x : V) (U W : Finset V) :
    xor (decide (x ∈ U)) (decide (x ∈ W)) = decide (x ∈ symmDiff U W) := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  by_cases h1 : x ∈ U <;> by_cases h2 : x ∈ W <;> simp [Finset.mem_symmDiff, h1, h2]
omit [Fintype V] in
theorem QU_mul (U W : Finset V) :
    QU par chi eQ U * QU par chi eQ W = QU par chi eQ (symmDiff U W) := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  unfold QU
  rw [tensorOp_mul]
  simp_rw [fac_mul]
  rw [tensorOp_smul']
  have h1 : (∏ q, (if (decide (chi (eQ q).1 ∈ U) && decide (par (eQ q).1 ∈ W)) = true
      then (-1 : ℂ) else 1)) = 1 := by
    rw [prod_pairs eQ (fun e => if (decide (chi e ∈ U) && decide (par e ∈ W)) = true
      then (-1 : ℂ) else 1)]
    apply Finset.prod_eq_one
    intro e _
    split_ifs <;> norm_num
  rw [h1, one_smul]
  simp_rw [xor_mem]
omit [Fintype V] in
theorem QU_empty : QU par chi eQ (∅ : Finset V) = 1 := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  unfold QU
  simp only [Finset.notMem_empty, decide_false, fac_ff]
  exact tensorOp_one
omit [Fintype V] in
theorem QU_comm (U W : Finset V) :
    Commute (QU par chi eQ U) (QU par chi eQ W) := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  unfold Commute SemiconjBy
  rw [QU_mul, QU_mul, symmDiff_comm]
omit [Fintype V] in
theorem QU_mul_self (U : Finset V) : QU par chi eQ U * QU par chi eQ U = 1 := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  rw [QU_mul, symmDiff_self, Finset.bot_eq_empty, QU_empty]
omit [Fintype V] in
theorem QU_insert (a : V) (U : Finset V) (ha : a ∉ U) :
    QU par chi eQ {a} * QU par chi eQ U = QU par chi eQ (insert a U) := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  rw [QU_mul]
  congr 1
  ext x
  by_cases hx : x = a
  · subst hx; simp [Finset.mem_symmDiff, ha]
  · simp [Finset.mem_symmDiff, hx]
def word (v : V) : PauliWord Q := fun q =>
  if v = par (eQ q).1 then 1 else if v = chi (eQ q).1 then 3 else 0
omit [Fintype V] in
theorem pauliOp_word (hpc : ∀ e, par e ≠ chi e) (v : V) :
    pauliOp (word par chi eQ v) = QU par chi eQ {v} := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  unfold pauliOp QU
  congr 1
  funext q
  simp only [word, Finset.mem_singleton]
  by_cases h1 : par (eQ q).1 = v
  · have h2 : chi (eQ q).1 ≠ v := fun h => hpc _ (h1.trans h.symm)
    simp [h1, h2, Ne.symm h2, pauli1_one]
  · by_cases h2 : chi (eQ q).1 = v
    · simp [h1, Ne.symm h1, h2, pauli1_three]
    · simp [h1, Ne.symm h1, h2, Ne.symm h2, pauli1_zero]
omit [Fintype V] in
theorem exp_expand (c : ℂ) (hc : Complex.cosh c ≠ 0) (s : Finset V) :
    NormedSpace.exp (c • ∑ v ∈ s, QU par chi eQ {v}) =
      Complex.cosh c ^ s.card • ∑ U ∈ s.powerset, Complex.tanh c ^ U.card • QU par chi eQ U := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  induction s using Finset.induction_on with
  | empty => simp [QU_empty]
  | insert a s ha ih =>
    have hcomm : Commute (c • QU par chi eQ {a}) (c • ∑ v ∈ s, QU par chi eQ {v}) :=
      ((Commute.sum_right _ _ _ (fun v _ => QU_comm par chi eQ {a} {v})).smul_left c).smul_right c
    rw [Finset.sum_insert ha, smul_add, Matrix.exp_add_of_commute _ _ hcomm, ih,
      exp_smul_involution _ (QU_mul_self par chi eQ {a}), Finset.sum_powerset_insert ha,
      Finset.card_insert_of_notMem ha]
    have hcard : ∀ U ∈ s.powerset, (insert a U).card = U.card + 1 := by
      intro U hU
      exact Finset.card_insert_of_notMem (fun h => ha (Finset.mem_powerset.1 hU h))
    have hins : ∀ U ∈ s.powerset, QU par chi eQ (insert a U) =
        QU par chi eQ {a} * QU par chi eQ U := by
      intro U hU
      exact (QU_insert par chi eQ a U (fun h => ha (Finset.mem_powerset.1 hU h))).symm
    have h2 : ∑ U ∈ s.powerset, Complex.tanh c ^ (insert a U).card • QU par chi eQ (insert a U) =
        ∑ U ∈ s.powerset, Complex.tanh c ^ (U.card + 1) • (QU par chi eQ {a} * QU par chi eQ U) :=
      Finset.sum_congr rfl (fun U hU => by rw [hcard U hU, hins U hU])
    have hs : Complex.sinh c = Complex.cosh c * Complex.tanh c := by
      rw [Complex.tanh_eq_sinh_div_cosh]; field_simp
    rw [h2, hs, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, mul_smul_comm, Finset.mul_sum,
      smul_add]
    congr 1
    · rw [smul_smul, pow_succ, mul_comm]
    · simp only [Finset.smul_sum, mul_smul_comm, smul_smul]
      refine Finset.sum_congr rfl (fun U _ => ?_)
      congr 1
      ring
omit [Fintype V] in
theorem trace_QU (hinc : ∀ v, ∃ e, par e = v ∨ chi e = v) (U : Finset V) :
    (QU par chi eQ U).trace = if U = ∅ then (2 : ℂ) ^ Fintype.card Q else 0 := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  unfold QU
  rw [trace_tensorOp]
  simp_rw [fac_trace]
  split_ifs with hU
  · subst hU
    simp
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hU
    obtain ⟨e, he⟩ := hinc v
    apply Finset.prod_eq_zero (Finset.mem_univ (eQ.symm (e, false)))
    rcases he with h | h <;> simp [h, hv]
end Generic
section Generic2
variable {V E Q : Type} [Fintype V] [Fintype E] [Fintype Q] [DecidableEq V] [DecidableEq Q]
variable (par chi : E → V) (eQ : Q ≃ E × Bool)
theorem listProd_QU (l : List V) (hl : l.Nodup) :
    (l.map (fun v => QU par chi eQ {v})).prod = QU par chi eQ l.toFinset := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  induction l with
  | nil => simp [QU_empty]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ih hl.2, List.toFinset_cons,
      QU_insert par chi eQ a _ (by simpa using hl.1)]
theorem listProd_affine (a b : ℂ) (l : List V) (hl : l.Nodup) :
    (l.map (fun v => a • (1 : Op Q) + b • QU par chi eQ {v})).prod =
      ∑ U ∈ l.toFinset.powerset, (a ^ (l.length - U.card) * b ^ U.card) • QU par chi eQ U := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  induction l with
  | nil => simp [QU_empty]
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    have hx : x ∉ l.toFinset := by simpa using hl.1
    rw [List.map_cons, List.prod_cons, ih hl.2, List.toFinset_cons, Finset.sum_powerset_insert hx,
      List.length_cons, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, Finset.mul_sum]
    congr 1
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun U hU => ?_)
      have hU' : U.card ≤ l.length :=
        (Finset.card_le_card (Finset.mem_powerset.1 hU)).trans (List.toFinset_card_le l)
      rw [smul_smul, show l.length + 1 - U.card = (l.length - U.card) + 1 by omega]
      congr 1
      ring
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun U hU => ?_)
      have hxU : x ∉ U := fun h => hx (Finset.mem_powerset.1 hU h)
      rw [Finset.card_insert_of_notMem hxU, mul_smul_comm, QU_insert par chi eQ x U hxU, smul_smul,
        show l.length + 1 - (U.card + 1) = l.length - U.card by omega]
      congr 1
      ring
theorem exp_list (c : ℂ) (l : List V) (hl : l.Nodup) :
    NormedSpace.exp (c • ∑ v ∈ l.toFinset, QU par chi eQ {v}) =
      (l.map (fun v => Complex.cosh c • (1 : Op Q) + Complex.sinh c • QU par chi eQ {v})).prod := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    have hx : x ∉ l.toFinset := by simpa using hl.1
    have hcomm : Commute (c • QU par chi eQ {x}) (c • ∑ v ∈ l.toFinset, QU par chi eQ {v}) :=
      ((Commute.sum_right _ _ _ (fun v _ => QU_comm par chi eQ {x} {v})).smul_left c).smul_right c
    rw [List.toFinset_cons, Finset.sum_insert hx, smul_add, Matrix.exp_add_of_commute _ _ hcomm,
      ih hl.2, exp_smul_involution _ (QU_mul_self par chi eQ {x}), List.map_cons, List.prod_cons]
theorem matrixProduct_QU (U : Finset V) :
    matrixProduct U (fun v => QU par chi eQ {v}) = QU par chi eQ U := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  unfold matrixProduct
  rw [listProd_QU par chi eQ _ (Finset.nodup_toList U), Finset.toList_toFinset]
theorem matrixProduct_affine (a b : ℂ) (s : Finset V) :
    matrixProduct s (fun v => a • (1 : Op Q) + b • QU par chi eQ {v}) =
      ∑ U ∈ s.powerset, (a ^ (s.card - U.card) * b ^ U.card) • QU par chi eQ U := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  unfold matrixProduct
  rw [listProd_affine par chi eQ _ _ _ (Finset.nodup_toList s), Finset.toList_toFinset,
    Finset.length_toList]
theorem exp_expand' (c : ℂ) (s : Finset V) :
    NormedSpace.exp (c • ∑ v ∈ s, QU par chi eQ {v}) =
      ∑ U ∈ s.powerset, (Complex.cosh c ^ (s.card - U.card) * Complex.sinh c ^ U.card) •
        QU par chi eQ U := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  have h := exp_list par chi eQ c s.toList (Finset.nodup_toList s)
  rw [Finset.toList_toFinset] at h
  rw [h, listProd_affine par chi eQ _ _ _ (Finset.nodup_toList s), Finset.toList_toFinset,
    Finset.length_toList]
theorem trace_expand (hinc : ∀ v, ∃ e, par e = v ∨ chi e = v) (a b : ℂ) (s : Finset V) :
    (∑ U ∈ s.powerset, (a ^ (s.card - U.card) * b ^ U.card) • QU par chi eQ U).trace =
      a ^ s.card * 2 ^ Fintype.card Q := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  rw [Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, trace_QU par chi eQ hinc]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro U _ hU; simp [hU]
  · intro h; exact absurd (Finset.empty_mem_powerset s) h
def sgnProj (lam : V → ℂ) : Op Q := ∑ W : Finset V, (∏ v ∈ W, lam v) • QU par chi eQ W
omit [Fintype E] [Fintype Q] in
theorem prod_eq_ite (lam : V → ℂ) (W : Finset V) :
    ∏ v ∈ W, lam v = ∏ v, if v ∈ W then lam v else 1 := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  rw [Finset.prod_ite_mem, Finset.univ_inter]
omit [Fintype E] [Fintype Q] in
theorem prod_symmDiff (lam : V → ℂ) (hlam : ∀ v, lam v * lam v = 1) (U W : Finset V) :
    ∏ v ∈ W, lam v = (∏ v ∈ U, lam v) * ∏ v ∈ symmDiff U W, lam v := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  rw [prod_eq_ite, prod_eq_ite lam U, prod_eq_ite lam (symmDiff U W), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun v _ => ?_)
  by_cases h1 : v ∈ U <;> by_cases h2 : v ∈ W <;> simp [Finset.mem_symmDiff, h1, h2, hlam]
theorem QU_mul_sgnProj (lam : V → ℂ) (hlam : ∀ v, lam v * lam v = 1) (U : Finset V) :
    QU par chi eQ U * sgnProj par chi eQ lam = (∏ v ∈ U, lam v) • sgnProj par chi eQ lam := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  unfold sgnProj
  rw [Finset.mul_sum, Finset.smul_sum]
  simp_rw [mul_smul_comm, QU_mul, smul_smul]
  let σ : Finset V ≃ Finset V :=
    ⟨symmDiff U, symmDiff U, fun W => symmDiff_symmDiff_cancel_left U W,
      fun W => symmDiff_symmDiff_cancel_left U W⟩
  refine Fintype.sum_equiv σ _ _ (fun W => ?_)
  show (∏ v ∈ W, lam v) • QU par chi eQ (symmDiff U W) =
    ((∏ v ∈ U, lam v) * ∏ v ∈ symmDiff U W, lam v) • QU par chi eQ (symmDiff U W)
  rw [← prod_symmDiff lam hlam U W]
theorem trace_sgnProj (hinc : ∀ v, ∃ e, par e = v ∨ chi e = v) (lam : V → ℂ) :
    (sgnProj par chi eQ lam).trace = 2 ^ Fintype.card Q := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  unfold sgnProj
  rw [Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, trace_QU par chi eQ hinc]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro U _ hU; simp [hU]
  · intro h; exact absurd (Finset.mem_univ _) h
theorem exists_eigvec (hinc : ∀ v, ∃ e, par e = v ∨ chi e = v) (lam : V → ℂ)
    (hlam : ∀ v, lam v * lam v = 1) :
    ∃ ψ : (Q → Bool) → ℂ, ψ ≠ 0 ∧ ∀ v, (QU par chi eQ {v}).mulVec ψ = lam v • ψ := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  have hne : sgnProj par chi eQ lam ≠ 0 := by
    intro h
    have := trace_sgnProj par chi eQ hinc lam
    rw [h, Matrix.trace_zero] at this
    exact (pow_ne_zero _ two_ne_zero) this.symm
  obtain ⟨i, j, hij⟩ : ∃ i j, sgnProj par chi eQ lam i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext fun i j => by simpa using h i j)
  refine ⟨fun k => sgnProj par chi eQ lam k j, fun h => hij (congrFun h i), fun v => ?_⟩
  funext k
  have h2 := congrArg (fun M => M k j) (QU_mul_sgnProj par chi eQ lam hlam {v})
  simp only [Finset.prod_singleton, Matrix.mul_apply, Matrix.smul_apply] at h2
  simpa [Matrix.mulVec, dotProduct] using h2
omit [Fintype V] [Fintype E] [Fintype Q] in
theorem word_ne_zero (v : V) (q : Q) :
    word par chi eQ v q ≠ 0 ↔ v = par (eQ q).1 ∨ v = chi (eQ q).1 := by
  try obtain rfl : ‹DecidableEq Q› = Classical.decEq _ := Subsingleton.elim _ _
  try obtain rfl : ‹DecidableEq V› = Classical.decEq _ := Subsingleton.elim _ _
  unfold word
  split_ifs <;> simp_all
end Generic2
section Tree
variable {m : ℕ} (T : SimpleGraph (Fin m)) (o : TreeEdge T → Bool)
def tpar (e : TreeEdge T) : Fin m := if o e then e.val.1 else e.val.2
def tchi (e : TreeEdge T) : Fin m := if o e then e.val.2 else e.val.1
theorem tpar_ne_tchi (e : TreeEdge T) : tpar T o e ≠ tchi T o e := by
  have h := e.2.2
  unfold tpar tchi
  split_ifs
  · exact ne_of_lt h
  · exact ne_of_gt h
theorem tpar_tchi_iff (e : TreeEdge T) (v : Fin m) :
    (v = tpar T o e ∨ v = tchi T o e) ↔ (v = e.val.1 ∨ v = e.val.2) := by
  unfold tpar tchi
  cases o e <;> simp [or_comm]
theorem treeWord_eq (v : Fin m) :
    treeWord T o v = word (tpar T o) (tchi T o) (Equiv.refl _) v := by
  funext q
  simp only [treeWord, word, tpar, tchi, Equiv.refl_apply]
  split_ifs <;> simp_all
theorem treeGenerator_eq (v : Fin m) :
    treeGenerator T o v = QU (tpar T o) (tchi T o) (Equiv.refl _) {v} := by
  unfold treeGenerator
  rw [treeWord_eq, pauliOp_word _ _ _ (tpar_ne_tchi T o)]
theorem mem_supp (v : Fin m) (q : TreeQubit T) :
    q ∈ pauliSupport (treeWord T o v) ↔ v = q.1.val.1 ∨ v = q.1.val.2 := by
  rw [PL_mem_pauliSupport, treeWord_eq, word_ne_zero]
  exact tpar_tchi_iff T o q.1 v
theorem tinc (hT : T.IsTree) (hm : 2 ≤ m) (v : Fin m) :
    ∃ e, tpar T o e = v ∨ tchi T o e = v := by
  obtain ⟨w, hvw⟩ : ∃ w : Fin m, v ≠ w := by
    by_cases h : v.val = 0
    · exact ⟨⟨1, lt_of_lt_of_le one_lt_two hm⟩, fun h' => by
        have h'' : v.val = 1 := congrArg Fin.val h'
        rw [h] at h''
        exact zero_ne_one h''⟩
    · exact ⟨⟨0, lt_of_lt_of_le two_pos hm⟩, fun h' => by
        have h'' : v.val = 0 := congrArg Fin.val h'
        exact h h''⟩
  obtain ⟨p⟩ := hT.connected.preconnected v w
  obtain ⟨u, hu⟩ : ∃ u, T.Adj v u := by
    cases p with
    | nil => exact absurd rfl hvw
    | cons h _ => exact ⟨_, h⟩
  rcases lt_or_gt_of_ne (T.ne_of_adj hu) with h | h
  · refine ⟨⟨(v, u), hu, h⟩, ?_⟩
    unfold tpar tchi
    cases o ⟨(v, u), hu, h⟩ <;> simp
  · refine ⟨⟨(u, v), hu.symm, h⟩, ?_⟩
    unfold tpar tchi
    cases o ⟨(u, v), hu.symm, h⟩ <;> simp
theorem adj_iff (v w : Fin m) :
    T.Adj v w ↔ v ≠ w ∧ ¬ Disjoint (pauliSupport (treeWord T o v))
      (pauliSupport (treeWord T o w)) := by
  constructor
  · intro h
    refine ⟨T.ne_of_adj h, fun hd => ?_⟩
    rcases lt_or_gt_of_ne (T.ne_of_adj h) with hl | hl
    · exact Finset.disjoint_left.1 hd
        ((mem_supp T o v ((⟨(v, w), h, hl⟩ : TreeEdge T), false)).2 (Or.inl rfl))
        ((mem_supp T o w _).2 (Or.inr rfl))
    · exact Finset.disjoint_left.1 hd
        ((mem_supp T o v ((⟨(w, v), h.symm, hl⟩ : TreeEdge T), false)).2 (Or.inr rfl))
        ((mem_supp T o w _).2 (Or.inl rfl))
  · rintro ⟨hne, hd⟩
    obtain ⟨q, hqv, hqw⟩ := Finset.not_disjoint_iff.1 hd
    rw [mem_supp] at hqv hqw
    have hadj := q.1.2.1
    rcases hqv with h1 | h1 <;> rcases hqw with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2]; exact hadj
    · rw [h1, h2]; exact hadj.symm
    · exact absurd (h1.trans h2.symm) hne
theorem matrixProduct_eq (U : Finset (Fin m)) :
    matrixProduct U (treeGenerator T o) = QU (tpar T o) (tchi T o) (Equiv.refl _) U := by
  have : treeGenerator T o = fun v => QU (tpar T o) (tchi T o) (Equiv.refl _) {v} :=
    funext (treeGenerator_eq T o)
  rw [this, matrixProduct_QU]
theorem not_scalar (hT : T.IsTree) (hm : 2 ≤ m) (U : Finset (Fin m)) (hU : U.Nonempty) (c : ℂ) :
    matrixProduct U (treeGenerator T o) ≠ c • 1 := by
  rw [matrixProduct_eq]
  intro h
  have htr := trace_QU (tpar T o) (tchi T o) (Equiv.refl _) (tinc T o hT hm) U
  rw [if_neg hU.ne_empty, h, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at htr
  have hc : c = 0 := by
    rcases mul_eq_zero.1 htr with h1 | h1
    · exact h1
    · exact absurd h1 (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have h2 := QU_mul_self (tpar T o) (tchi T o) (Equiv.refl _) U
  rw [h, hc, zero_smul] at h2
  have h3 := congrArg (fun M : Op (TreeQubit T) => M (fun _ => false) (fun _ => false)) h2
  simp at h3
theorem neg_smul_H (w : ℂ) :
    (-w) • treeHamiltonian T o =
      w • ∑ v ∈ Finset.univ, QU (tpar T o) (tchi T o) (Equiv.refl _) {v} := by
  unfold treeHamiltonian
  rw [neg_smul_neg]
  congr 1
  exact Finset.sum_congr rfl (fun v _ => treeGenerator_eq T o v)
theorem partition_eq (hT : T.IsTree) (hm : 2 ≤ m) (w : ℂ) :
    partitionFunction (treeHamiltonian T o) w =
      (2 : ℂ) ^ Fintype.card (TreeQubit T) * Complex.cosh w ^ m := by
  unfold partitionFunction
  rw [neg_smul_H, exp_expand', trace_expand _ _ _ (tinc T o hT hm), Finset.card_univ,
    Fintype.card_fin, mul_comm]
theorem gibbs_eq (hT : T.IsTree) (hm : 2 ≤ m) (β : ℝ) :
    gibbs (treeHamiltonian T o) β =
      (((2 : ℂ) ^ Fintype.card (TreeQubit T))⁻¹) •
        matrixProduct Finset.univ (fun v => 1 + (Real.tanh β : ℂ) • treeGenerator T o v) := by
  have hc : Complex.cosh (β : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]; exact_mod_cast (Real.cosh_pos β).ne'
  have hs : Complex.sinh (β : ℂ) = Complex.cosh β * Complex.tanh β := by
    rw [Complex.tanh_eq_sinh_div_cosh]; field_simp
  have htr : (NormedSpace.exp ((-β : ℂ) • treeHamiltonian T o)).trace =
      (2 : ℂ) ^ Fintype.card (TreeQubit T) * Complex.cosh β ^ m := partition_eq T o hT hm β
  unfold gibbs
  simp only []
  rw [htr, neg_smul_H, exp_expand', Finset.card_univ, Fintype.card_fin]
  have hf : (fun v => 1 + (Real.tanh β : ℂ) • treeGenerator T o v) =
      fun v => (1 : ℂ) • (1 : Op (TreeQubit T)) +
        (Real.tanh β : ℂ) • QU (tpar T o) (tchi T o) (Equiv.refl _) {v} := by
    funext v; rw [one_smul, treeGenerator_eq]
  rw [hf, matrixProduct_affine, Finset.card_univ, Fintype.card_fin, Finset.smul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl (fun U _ => ?_)
  have hk : U.card ≤ m := by simpa using Finset.card_le_univ U
  rw [smul_smul, smul_smul, hs, Complex.ofReal_tanh, mul_pow, ← mul_assoc (Complex.cosh _ ^ _),
    ← pow_add, Nat.sub_add_cancel hk, one_pow, one_mul]
  congr 1
  field_simp
theorem comm_aux (v w : Fin m) :
    Commute (treeGenerator T o v) (treeGenerator T o w) := by
  rw [treeGenerator_eq, treeGenerator_eq]
  exact QU_comm _ _ _ _ _
theorem eig_aux (hT : T.IsTree) (hm : 2 ≤ m) (signs : Fin m → Bool) :
    ∃ ψ : (TreeQubit T → Bool) → ℂ, ψ ≠ 0 ∧
      ∀ v, (treeGenerator T o v).mulVec ψ = (if signs v then (-1 : ℂ) else 1) • ψ := by
  obtain ⟨ψ, hψ, h⟩ := exists_eigvec (tpar T o) (tchi T o) (Equiv.refl _)
    (tinc T o hT hm) (fun v => if signs v then (-1 : ℂ) else 1)
    (fun v => by split_ifs <;> norm_num)
  exact ⟨ψ, hψ, fun v => by rw [treeGenerator_eq]; exact h v⟩
end Tree
end SPE_PL41
open SharpPauliEntanglement.Exact SPE_PL41 in
theorem solution {m : ℕ} (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hm : 2 ≤ m) (orientation : TreeEdge T → Bool) :
    (∀ v, (treeGenerator T orientation v).IsHermitian ∧
      treeGenerator T orientation v * treeGenerator T orientation v = 1) ∧
    (∀ v w, Commute (treeGenerator T orientation v) (treeGenerator T orientation w)) ∧
    (∀ U : Finset (Fin m), U.Nonempty → ∀ c : ℂ,
      matrixProduct U (treeGenerator T orientation) ≠ c • 1) ∧
    (∀ v w, T.Adj v w ↔ v ≠ w ∧
      ¬ Disjoint (pauliSupport (treeWord T orientation v))
        (pauliSupport (treeWord T orientation w))) ∧
    (∀ signs : Fin m → Bool,
      ∃ ψ : (TreeQubit T → Bool) → ℂ, ψ ≠ 0 ∧
        ∀ v, (treeGenerator T orientation v).mulVec ψ =
          (if signs v then (-1 : ℂ) else 1) • ψ) ∧
    (∀ w : ℂ, partitionFunction (treeHamiltonian T orientation) w =
      (2 : ℂ) ^ Fintype.card (TreeQubit T) * Complex.cosh w ^ m) ∧
    (∀ β : ℝ, 0 ≤ β → gibbs (treeHamiltonian T orientation) β =
      (((2 : ℂ) ^ Fintype.card (TreeQubit T))⁻¹) •
        matrixProduct Finset.univ (fun v =>
          1 + (Real.tanh β : ℂ) • treeGenerator T orientation v)) := by
  refine ⟨fun v => ⟨?_, ?_⟩, fun v w => ?_, fun U hU c => ?_, fun v w => ?_, fun signs => ?_,
    fun w => ?_, fun β _ => ?_⟩
  · convert pauliOp_isHermitian (treeWord T orientation v) <;> rfl
  · convert pauliOp_mul_self (treeWord T orientation v) <;> rfl
  · convert comm_aux T orientation v w
  · convert not_scalar T orientation hT hm U hU c
  · convert adj_iff T orientation v w
  · convert eig_aux T orientation hT hm signs
  · convert partition_eq T orientation hT hm w
  · convert gibbs_eq T orientation hT hm β
