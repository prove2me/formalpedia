-- Prove2me | solution 1 for QThermalClassical.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T03:10:24.83315+00:00
-- url     : https://prove2.me/submissions/1253776a-6343-47a1-9d70-6b520bd49cad

import Mathlib
import Definitions.hex_75.hex_04.Def_QThermalClassical_ham
import Definitions.hex_ed.hex_63.Def_QThermalClassical_gibbs
import Definitions.hex_7c.hex_eb.Def_QThermalClassical_IsSeparable
import Definitions.hex_56.hex_5c.Def_QThermalClassical_restrictTouching
import Definitions.hex_73.hex_1b.Def_QThermalClassical_propagator
import Definitions.hex_e1.hex_d2.Def_QThermalClassical_IsPauliProd
import Definitions.hex_9e.hex_e1.Def_QThermalClassical_Sampler
import Definitions.hex_4b.hex_e4.Def_QThermalClassical_Config
import Definitions.hex_ab.hex_1c.Def_QThermalClassical_PauliProductCone
import Definitions.hex_60.hex_82.Def_QThermalClassical_HasStepExpect
import Definitions.hex_a6.hex_0d.Def_QThermalClassical_pinStep
import Definitions.hex_7a.hex_98.Def_QThermalClassical_IsHermitianMonomial
import Theorems.hex_a8.hex_fa.Thm_QThermalClassical_lemma_7
import Theorems.hex_1f.hex_fb.Thm_QThermalClassical_lemma_10
import Theorems.hex_ce.hex_1b.Thm_QThermalClassical_lemma_11
import Theorems.hex_0c.hex_f3.Thm_QThermalClassical_lemma_12
import Theorems.hex_72.hex_ea.Thm_QThermalClassical_lemma_13

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open QThermalClassical
open scoped Matrix ComplexOrder MatrixOrder

namespace T35

section Generic

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma tensorOp_mul (M N : Q → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp (fun q => M q * N q) := by
  ext a b
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tensorOp_one : tensorOp (fun _ : Q => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext a b
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q, a q ≠ b q := by
      by_contra hc
      exact h (funext fun q => by_contra fun hq => hc ⟨q, hq⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by rw [if_neg hq])

lemma tensorOp_smul (c : Q → ℂ) (M : Q → Matrix Bool Bool ℂ) :
    tensorOp (fun q => c q • M q) = (∏ q, c q) • tensorOp M := by
  ext a b
  simp only [tensorOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma trace_tensorOp (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M).trace = ∏ q, (M q).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorOp, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma tensorOp_conjTranspose (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M)ᴴ = tensorOp (fun q => (M q)ᴴ) := by
  ext a b
  simp only [tensorOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [star_prod]

/-- The commutation sign of two single-qubit Paulis. -/
def sgn (a b : Fin 4) : ℂ := if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

lemma pauli1_comm (a b : Fin 4) : pauli1 a * pauli1 b = sgn a b • (pauli1 b * pauli1 a) := by
  ext i j
  fin_cases a <;> fin_cases b <;> cases i <;> cases j <;>
    simp [pauli1, sgn, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.mul_apply, Fintype.sum_bool]

lemma pauli1_sq (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  ext i j
  fin_cases a <;> cases i <;> cases j <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.mul_apply, Fintype.sum_bool]

lemma pauli1_herm (a : Fin 4) : (pauli1 a)ᴴ = pauli1 a := by
  ext i j
  fin_cases a <;> cases i <;> cases j <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ]

lemma pauliOp_mul_comm (P P' : PauliWord Q) :
    pauliOp P * pauliOp P' = (∏ q, sgn (P q) (P' q)) • (pauliOp P' * pauliOp P) := by
  unfold pauliOp
  rw [tensorOp_mul, tensorOp_mul, ← tensorOp_smul]
  congr 1
  funext q
  exact pauli1_comm _ _

lemma pauliOp_sq (P : PauliWord Q) : pauliOp P * pauliOp P = 1 := by
  unfold pauliOp
  rw [tensorOp_mul]
  simp only [pauli1_sq]
  exact tensorOp_one

lemma pauliOp_herm (P : PauliWord Q) : (pauliOp P)ᴴ = pauliOp P := by
  unfold pauliOp
  rw [tensorOp_conjTranspose]
  simp only [pauli1_herm]

lemma pauliOp_commute (P P' : PauliWord Q) (h : ∀ q, sgn (P q) (P' q) = 1) :
    Commute (pauliOp P) (pauliOp P') := by
  unfold Commute SemiconjBy
  rw [pauliOp_mul_comm]
  simp [h]

lemma pauliOp_anticomm (P P' : PauliWord Q) (q₀ : Q) (h0 : sgn (P q₀) (P' q₀) = -1)
    (h : ∀ q, q ≠ q₀ → sgn (P q) (P' q) = 1) :
    pauliOp P * pauliOp P' = -(pauliOp P' * pauliOp P) := by
  rw [pauliOp_mul_comm, Finset.prod_eq_single q₀ (fun q _ hq => h q hq) (by simp), h0, neg_one_smul]

lemma sgn_zero_left (b : Fin 4) : sgn 0 b = 1 := by simp [sgn]
lemma sgn_zero_right (a : Fin 4) : sgn a 0 = 1 := by simp [sgn]
lemma sgn_self (a : Fin 4) : sgn a a = 1 := by simp [sgn]

end Generic
end T35

namespace T35

section MoreGeneric

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma commute_exp {A X : Matrix ι ι ℂ} (h : Commute A X) : Commute A (NormedSpace.exp X) :=
  open scoped Matrix.Norms.Operator in h.exp_right

lemma exp_mul_exp_neg (X : Matrix ι ι ℂ) : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  rw [← Matrix.exp_add_of_commute X (-X) ((Commute.refl X).neg_right), add_neg_cancel,
    NormedSpace.exp_zero]

end MoreGeneric

end T35

namespace L14

section Span

variable {Q : Type} [Fintype Q] [DecidableEq Q]

open T35

/-- XOR-type product of single-qubit Pauli labels. -/
def mulLab (a b : Fin 4) : Fin 4 :=
  if a = 0 then b else if b = 0 then a else if a = b then 0
  else if a ≠ 1 ∧ b ≠ 1 then 1 else if a ≠ 2 ∧ b ≠ 2 then 2 else 3

def mulPh (a b : Fin 4) : ℂ :=
  if a = 0 ∨ b = 0 ∨ a = b then 1
  else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then Complex.I else -Complex.I

lemma pauli1_mul (a b : Fin 4) : pauli1 a * pauli1 b = mulPh a b • pauli1 (mulLab a b) := by
  ext i j
  fin_cases a <;> fin_cases b <;> cases i <;> cases j <;>
    simp [pauli1, mulPh, mulLab, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.mul_apply, Fintype.sum_bool]

lemma mulLab_ne_zero (a b : Fin 4) (h : mulLab a b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply h; simp [mulLab, hc.1, hc.2]

lemma trace_pauli1_mul (a b : Fin 4) : (pauli1 a * pauli1 b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.trace, Matrix.mul_apply, Fintype.sum_bool] <;> norm_num

/-- `X` lies in the span of the Pauli strings supported in `W`. -/
def SpanIn (W : Finset Q) (X : Op Q) : Prop :=
  ∃ a : PauliWord Q → ℂ, (∀ R, a R ≠ 0 → pauliSupport R ⊆ W) ∧ X = ∑ R, a R • pauliOp R

lemma spanIn_mono {W W' : Finset Q} (h : W ⊆ W') {X : Op Q} (hX : SpanIn W X) : SpanIn W' X := by
  obtain ⟨a, ha, rfl⟩ := hX
  exact ⟨a, fun R hR => (ha R hR).trans h, rfl⟩

lemma spanIn_pauli (W : Finset Q) (P : PauliWord Q) (hP : pauliSupport P ⊆ W) :
    SpanIn W (pauliOp P) := by
  refine ⟨fun R => if R = P then 1 else 0, fun R hR => ?_, ?_⟩
  · by_cases h : R = P
    · rw [h]; exact hP
    · simp [h] at hR
  · simp

lemma spanIn_one (W : Finset Q) : SpanIn W (1 : Op Q) := by
  have h := spanIn_pauli W (fun _ => 0) (by simp [pauliSupport])
  have e : pauliOp (fun _ : Q => (0 : Fin 4)) = 1 := by
    unfold pauliOp
    have : (fun q : Q => pauli1 ((fun _ : Q => (0 : Fin 4)) q)) = fun _ => (1 : Matrix Bool Bool ℂ) := by
      funext q; simp [pauli1]
    rw [this]; exact tensorOp_one
  rwa [e] at h

lemma spanIn_add {W : Finset Q} {X Y : Op Q} (hX : SpanIn W X) (hY : SpanIn W Y) :
    SpanIn W (X + Y) := by
  obtain ⟨a, ha, rfl⟩ := hX
  obtain ⟨b, hb, rfl⟩ := hY
  refine ⟨fun R => a R + b R, fun R hR => ?_, ?_⟩
  · simp only at hR
    by_cases h : a R = 0
    · rw [h, zero_add] at hR; exact hb R hR
    · exact ha R h
  · rw [← Finset.sum_add_distrib]; simp [add_smul]

lemma spanIn_smul {W : Finset Q} {X : Op Q} (r : ℂ) (hX : SpanIn W X) : SpanIn W (r • X) := by
  obtain ⟨a, ha, rfl⟩ := hX
  refine ⟨fun R => r * a R, fun R hR => ha R (right_ne_zero_of_mul hR), ?_⟩
  rw [Finset.smul_sum]; simp [smul_smul]

lemma spanIn_sum {W : Finset Q} {ι : Type} (s : Finset ι) (f : ι → Op Q)
    (h : ∀ i ∈ s, SpanIn W (f i)) : SpanIn W (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := spanIn_smul (0 : ℂ) (spanIn_one W)
    simpa using this
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact spanIn_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma pauliOp_mul_pauliOp (R R' : PauliWord Q) :
    pauliOp R * pauliOp R' = (∏ q, mulPh (R q) (R' q)) • pauliOp (fun q => mulLab (R q) (R' q)) := by
  unfold pauliOp
  rw [tensorOp_mul, ← tensorOp_smul]
  congr 1
  funext q
  exact pauli1_mul _ _

lemma spanIn_mul {W : Finset Q} {X Y : Op Q} (hX : SpanIn W X) (hY : SpanIn W Y) :
    SpanIn W (X * Y) := by
  obtain ⟨a, ha, rfl⟩ := hX
  obtain ⟨b, hb, rfl⟩ := hY
  rw [Finset.sum_mul]
  refine spanIn_sum _ _ fun R _ => ?_
  rw [Finset.mul_sum]
  refine spanIn_sum _ _ fun R' _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, pauliOp_mul_pauliOp, smul_smul, smul_smul]
  by_cases hab : a R * b R' = 0
  · rw [hab, zero_mul, zero_smul]
    simpa using spanIn_smul (0 : ℂ) (spanIn_one W)
  · refine spanIn_smul _ (spanIn_pauli W _ ?_)
    intro q hq
    simp only [pauliSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases mulLab_ne_zero _ _ hq with h | h
    · exact ha R (left_ne_zero_of_mul hab) (by simp [pauliSupport, h])
    · exact hb R' (right_ne_zero_of_mul hab) (by simp [pauliSupport, h])

lemma spanIn_conj {W : Finset Q} {X : Op Q} (hX : SpanIn W X) : SpanIn W Xᴴ := by
  obtain ⟨a, ha, rfl⟩ := hX
  rw [Matrix.conjTranspose_sum]
  refine spanIn_sum _ _ fun R _ => ?_
  rw [Matrix.conjTranspose_smul, pauliOp_herm]
  by_cases h : a R = 0
  · rw [h, star_zero, zero_smul]; simpa using spanIn_smul (0 : ℂ) (spanIn_one W)
  · exact spanIn_smul _ (spanIn_pauli W R (ha R h))

lemma wordsSupport_sub {L L' : List (PauliWord Q)} (h : ∀ w ∈ L, w ∈ L') :
    wordsSupport L ⊆ wordsSupport L' := by
  intro x hx
  simp only [wordsSupport, Finset.mem_biUnion, List.mem_toFinset] at hx ⊢
  obtain ⟨w, hw, hxw⟩ := hx
  exact ⟨w, h w hw, hxw⟩

lemma spanIn_listProd (L : List (PauliWord Q)) : SpanIn (wordsSupport L) (listProd L) := by
  induction L with
  | nil => exact spanIn_one _
  | cons w L ih =>
    show SpanIn _ (pauliOp w * listProd L)
    refine spanIn_mul (spanIn_pauli _ w ?_) (spanIn_mono ?_ ih)
    · intro x hx
      simp only [wordsSupport, Finset.mem_biUnion, List.mem_toFinset]
      exact ⟨w, List.mem_cons_self, hx⟩
    · exact wordsSupport_sub fun v hv => List.mem_cons_of_mem _ hv

lemma spanIn_pauliProd {C : List (PauliWord Q)} {E : Op Q} (h : IsPauliProd C E) :
    SpanIn (wordsSupport C) E := by
  obtain ⟨ω, L, _, hL, rfl⟩ := h
  exact spanIn_smul ω (spanIn_mono (wordsSupport_sub fun v hv => hL.subset hv) (spanIn_listProd L))

lemma spanIn_hermMono {X : Op Q} {C : List (PauliWord Q)} (h : IsHermitianMonomial X C) :
    SpanIn (wordsSupport C) X := by
  induction h with
  | base => exact spanIn_one _
  | step hX hE₁ hE₂ ih =>
    rename_i X' E₁ E₂ C' C₁ C₂
    have s0 : SpanIn (wordsSupport (C' ++ C₁ ++ C₂)) X' :=
      spanIn_mono (wordsSupport_sub fun v hv => by simp [hv]) ih
    have s1 : SpanIn (wordsSupport (C' ++ C₁ ++ C₂)) E₁ :=
      spanIn_mono (wordsSupport_sub fun v hv => by simp [hv]) (spanIn_pauliProd hE₁)
    have s2 : SpanIn (wordsSupport (C' ++ C₁ ++ C₂)) E₂ :=
      spanIn_mono (wordsSupport_sub fun v hv => by simp [hv]) (spanIn_pauliProd hE₂)
    exact spanIn_smul _ (spanIn_add (spanIn_mul (spanIn_mul s1 s0) (spanIn_conj s2))
      (spanIn_mul (spanIn_mul s2 s0) (spanIn_conj s1)))

lemma trace_pauliOp_mul (R P : PauliWord Q) :
    (pauliOp R * pauliOp P).trace = if R = P then (2 : ℂ) ^ Fintype.card Q else 0 := by
  unfold pauliOp
  rw [tensorOp_mul, trace_tensorOp]
  simp only [trace_pauli1_mul]
  by_cases h : R = P
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨q, hq⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

lemma supp_of_spanIn {W : Finset Q} {X : Op Q} (hX : SpanIn W X) (P : PauliWord Q)
    (hP : X = pauliOp P ∨ X = -pauliOp P) : pauliSupport P ⊆ W := by
  obtain ⟨a, ha, hXa⟩ := hX
  have htr : (X * pauliOp P).trace = a P * (2 : ℂ) ^ Fintype.card Q := by
    rw [hXa, Finset.sum_mul, Matrix.trace_sum]
    simp only [Matrix.smul_mul, Matrix.trace_smul, trace_pauliOp_mul, smul_eq_mul, mul_ite, mul_zero]
    simp
  have hne : (X * pauliOp P).trace ≠ 0 := by
    rcases hP with h | h <;> rw [h]
    · rw [trace_pauliOp_mul, if_pos rfl]; exact pow_ne_zero _ two_ne_zero
    · rw [neg_mul, Matrix.trace_neg, trace_pauliOp_mul, if_pos rfl, neg_ne_zero]
      exact pow_ne_zero _ two_ne_zero
  rw [htr] at hne
  exact ha P (left_ne_zero_of_mul hne)

end Span

end L14

namespace L14

section Cone

variable {Q : Type} [Fintype Q] [DecidableEq Q]

open T35

abbrev Gen (Q : Type) := (Q → Fin 3) × (Q → Bool)

noncomputable def gen (g : Gen Q) : Op Q := tensorOp (fun q => stabProj (g.1 q) (g.2 q))

lemma trace_stabProj (a : Fin 3) (s : Bool) : (stabProj a s).trace = 1 := by
  fin_cases a <;> cases s <;>
    simp [stabProj, pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.trace, Fintype.sum_bool] <;> norm_num

lemma stabProj_herm (a : Fin 3) (s : Bool) : (stabProj a s)ᴴ = stabProj a s := by
  ext i j
  fin_cases a <;> cases s <;> cases i <;> cases j <;>
    simp [stabProj, pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.conjTranspose_apply] <;> norm_num

lemma stabProj_sq (a : Fin 3) (s : Bool) : stabProj a s * stabProj a s = stabProj a s := by
  ext i j
  fin_cases a <;> cases s <;> cases i <;> cases j <;>
    simp [stabProj, pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.mul_apply, Fintype.sum_bool] <;> ring_nf <;> simp [Complex.ext_iff] <;> norm_num

lemma stabProj_psd (a : Fin 3) (s : Bool) : (stabProj a s).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (stabProj a s)
  rwa [stabProj_herm, stabProj_sq] at h

lemma trace_gen (g : Gen Q) : (gen g).trace = 1 := by
  unfold gen
  rw [trace_tensorOp]
  simp [trace_stabProj]

lemma cone_iff (ρ : Op Q) : PauliProductCone ρ ↔
    ∃ W : Gen Q → ℝ, (∀ g, 0 ≤ W g) ∧ ρ = ∑ g, ((W g : ℝ) : ℂ) • gen g := by
  classical
  constructor
  · rintro ⟨N, w, ax, sg, hw, rfl⟩
    refine ⟨fun g => ∑ i ∈ Finset.univ.filter (fun i => (ax i, sg i) = g), w i,
      fun g => Finset.sum_nonneg fun i _ => hw i, ?_⟩
    rw [← Finset.sum_fiberwise Finset.univ (fun i => (ax i, sg i))
      (fun i => ((w i : ℝ) : ℂ) • tensorOp (fun q => stabProj (ax i q) (sg i q)))]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hg := (Finset.mem_filter.mp hi).2
    rw [← hg]
    rfl
  · rintro ⟨W, hW, rfl⟩
    let e := Fintype.equivFin (Gen Q)
    refine ⟨Fintype.card (Gen Q), fun i => W (e.symm i), fun i => (e.symm i).1,
      fun i => (e.symm i).2, fun i => hW _, ?_⟩
    exact (Equiv.sum_comp e.symm (fun g => ((W g : ℝ) : ℂ) • gen g)).symm

lemma cone_zero : PauliProductCone (0 : Op Q) :=
  (cone_iff _).mpr ⟨fun _ => 0, fun _ => le_refl _, by simp⟩

lemma cone_add {x y : Op Q} (hx : PauliProductCone x) (hy : PauliProductCone y) :
    PauliProductCone (x + y) := by
  obtain ⟨W, hW, rfl⟩ := (cone_iff x).mp hx
  obtain ⟨W', hW', rfl⟩ := (cone_iff y).mp hy
  refine (cone_iff _).mpr ⟨fun g => W g + W' g, fun g => add_nonneg (hW g) (hW' g), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  push_cast; rw [add_smul]

lemma cone_smul {x : Op Q} (r : ℝ) (hr : 0 ≤ r) (hx : PauliProductCone x) :
    PauliProductCone (r • x) := by
  obtain ⟨W, hW, rfl⟩ := (cone_iff x).mp hx
  refine (cone_iff _).mpr ⟨fun g => r * W g, fun g => mul_nonneg hr (hW g), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Complex.coe_smul, smul_smul]; push_cast; rfl

lemma cone_sum {ι : Type} (s : Finset ι) (f : ι → Op Q) (h : ∀ i ∈ s, PauliProductCone (f i)) :
    PauliProductCone (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (cone_zero : PauliProductCone (0 : Op Q))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact cone_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma hasSum_trace {ι : Type} {x : ι → Op Q} {V : Op Q} (h : HasSum x V) :
    HasSum (fun t => (x t).trace) V.trace := by
  unfold Matrix.trace
  have hd : ∀ i, HasSum (fun t => x t i i) (V i i) := fun i =>
    Pi.hasSum.mp (Pi.hasSum.mp h i) i
  exact hasSum_sum fun i _ => hd i

lemma cone_hasSum {x : ℕ × ℕ → Op Q} {V : Op Q} (hx : ∀ t, PauliProductCone (x t))
    (h : HasSum x V) : PauliProductCone V := by
  choose W hW hxW using fun t => (cone_iff (x t)).mp (hx t)
  have htr : ∀ t, (x t).trace = ((∑ g, W t g : ℝ) : ℂ) := by
    intro t
    rw [hxW t, Matrix.trace_sum]
    push_cast
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.trace_smul, trace_gen, smul_eq_mul, mul_one]
  have hT := hasSum_trace h
  simp only [htr] at hT
  have hTr : HasSum (fun t => ∑ g, W t g) (V.trace.re) := by
    have := (Complex.hasSum_re hT)
    simpa using this
  have hsumm : ∀ g, Summable (fun t => W t g) := fun g =>
    Summable.of_nonneg_of_le (fun t => hW t g)
      (fun t => Finset.single_le_sum (f := fun g' => W t g') (fun g' _ => hW t g') (Finset.mem_univ g))
      hTr.summable
  refine (cone_iff V).mpr ⟨fun g => ∑' t, W t g, fun g => tsum_nonneg fun t => hW t g, ?_⟩
  have hS : HasSum (fun t => ∑ g, ((W t g : ℝ) : ℂ) • gen g) (∑ g, (((∑' t, W t g) : ℝ) : ℂ) • gen g) := by
    refine hasSum_sum fun g _ => ?_
    exact (Complex.hasSum_ofReal.mpr (hsumm g).hasSum).smul_const (gen g)
  have hx' : HasSum (fun t => ∑ g, ((W t g : ℝ) : ℂ) • gen g) V := by
    have : (fun t => ∑ g, ((W t g : ℝ) : ℂ) • gen g) = x := funext fun t => (hxW t).symm
    rw [this]; exact h
  exact hx'.unique hS

end Cone

end L14

namespace L14

section Main

variable {Q : Type} [Fintype Q] [DecidableEq Q]

open T35

lemma upd_terms (q : ℝ) (J : Fin 7) (o₁ o₂ : Outcome Q) (e : Monomial Q) :
    ∀ w ∈ (resetIfZero (pinUpdate q J o₁ o₂ e)).terms, w ∈ e.terms ∨ w ∈ o₁.C ∨ w ∈ o₂.C := by
  intro w hw
  unfold resetIfZero at hw
  split_ifs at hw
  · simp at hw
  · unfold pinUpdate at hw
    split_ifs at hw <;> simp only [List.mem_append] at hw <;> tauto

lemma terms_step (c : PauliWord Q → ℝ) (q : ℝ) (S : Finset Q) (χ : Config Q) (a : PauliWord Q)
    (o₁ o₂ : Outcome Q) (J : Fin 7)
    (hχ : ∀ e ∈ χ, ∀ w ∈ e.terms, c w ≠ 0) (h₁ : ∀ w ∈ o₁.C, c w ≠ 0)
    (h₂ : ∀ w ∈ o₂.C, c w ≠ 0) :
    ∀ e ∈ (pinStep q S χ a o₁ o₂ J).2, ∀ w ∈ e.terms, c w ≠ 0 := by
  obtain ⟨χ', hχ'def⟩ : ∃ χ' : Config Q, χ' = (match χ.getLast? with
      | some e => if (uSet S e.terms).Nonempty then χ else χ ++ [⟨0, 1, []⟩]
      | none => χ ++ [⟨0, 1, []⟩]) := ⟨_, rfl⟩
  have hstep : (pinStep q S χ a o₁ o₂ J).2 =
      χ'.dropLast ++ [resetIfZero (pinUpdate q J o₁ o₂ (χ'.getLast?.getD ⟨0, 1, []⟩))] := by
    rw [hχ'def]; rfl
  have hχ' : ∀ e ∈ χ', ∀ w ∈ e.terms, c w ≠ 0 := by
    intro e he w hw
    rw [hχ'def] at he
    rcases hl : χ.getLast? with _ | e₀
    · rw [hl] at he; simp only at he
      rcases List.mem_append.mp he with he | he
      · exact hχ e he w hw
      · rw [List.mem_singleton.mp he] at hw; simp at hw
    · rw [hl] at he; simp only at he
      split_ifs at he
      · exact hχ e he w hw
      · rcases List.mem_append.mp he with he | he
        · exact hχ e he w hw
        · rw [List.mem_singleton.mp he] at hw; simp at hw
  have hlast : ∀ w ∈ (χ'.getLast?.getD ⟨0, 1, []⟩).terms, c w ≠ 0 := by
    intro w hw
    rcases hl : χ'.getLast? with _ | e₀
    · rw [hl] at hw; simp at hw
    · rw [hl] at hw
      exact hχ' e₀ (List.mem_of_getLast? hl) w hw
  rw [hstep]
  intro e he w hw
  rcases List.mem_append.mp he with he | he
  · exact hχ' e ((List.dropLast_sublist _).subset he) w hw
  · rw [List.mem_singleton.mp he] at hw
    rcases upd_terms q J o₁ o₂ _ w hw with h | h | h
    · exact hlast w h
    · exact h₁ w h
    · exact h₂ w h

lemma ham_zero (c : PauliWord Q → ℝ) (S : Finset Q) (h : ¬ (termsIn c S).Nonempty) :
    ham (restrictIn c S) = 0 := by
  unfold ham
  refine Finset.sum_eq_zero fun P _ => ?_
  unfold restrictIn
  split_ifs with hP
  · by_cases hc : c P = 0
    · simp [hc]
    · exact absurd ⟨P, hc, hP⟩ h
  · simp

noncomputable def toFac (e : Monomial Q) : ℝ × PauliWord Q :=
  if h : ∃ P : PauliWord Q, e.op = pauliOp P ∨ e.op = -pauliOp P then
    (if e.op = pauliOp h.choose then e.coeff else -e.coeff, h.choose)
  else (0, fun _ => 0)

lemma pauliOp_ne_zero (P : PauliWord Q) : pauliOp P ≠ 0 := by
  intro h
  have h2 := pauliOp_sq P
  rw [h, zero_mul] at h2
  have := congrFun (congrFun h2 (fun _ => false)) (fun _ => false)
  simp at this

lemma toFac_pos (e : Monomial Q) (h : ∃ P : PauliWord Q, e.op = pauliOp P ∨ e.op = -pauliOp P) :
    toFac e = (if e.op = pauliOp h.choose then e.coeff else -e.coeff, h.choose) := by
  unfold toFac; rw [dif_pos h]

lemma toFac_neg (e : Monomial Q) (h : ¬ ∃ P : PauliWord Q, e.op = pauliOp P ∨ e.op = -pauliOp P) :
    toFac e = (0, fun _ => 0) := by
  unfold toFac; rw [dif_neg h]

lemma toFac_eq (e : Monomial Q) (hX : IsHermitianMonomial e.op e.terms) :
    (1 : Op Q) + ((e.coeff : ℝ) : ℂ) • e.op = 1 + (((toFac e).1 : ℝ) : ℂ) • pauliOp (toFac e).2 := by
  by_cases h : ∃ P : PauliWord Q, e.op = pauliOp P ∨ e.op = -pauliOp P
  · rw [toFac_pos e h]
    have hs := h.choose_spec
    obtain ⟨P, hP⟩ : ∃ P, h.choose = P := ⟨_, rfl⟩
    rw [hP] at hs ⊢
    simp only
    by_cases h1 : e.op = pauliOp P
    · rw [if_pos h1, h1]
    · rw [if_neg h1, hs.resolve_left h1]
      push_cast; rw [smul_neg, neg_smul]
  · rw [toFac_neg e h]
    rcases QThermalClassical.lemma_10 e.op e.terms hX with h0 | ⟨P, hP⟩
    · simp [h0]
    · exact absurd ⟨P, hP⟩ h

lemma toFac_abs (e : Monomial Q) : |(toFac e).1| ≤ |e.coeff| := by
  by_cases h : ∃ P : PauliWord Q, e.op = pauliOp P ∨ e.op = -pauliOp P
  · rw [toFac_pos e h]; simp only; split_ifs <;> simp
  · rw [toFac_neg e h]; simp

lemma toFac_supp (e : Monomial Q) (hX : IsHermitianMonomial e.op e.terms) :
    pauliSupport (toFac e).2 ⊆ wordsSupport e.terms := by
  by_cases h : ∃ P : PauliWord Q, e.op = pauliOp P ∨ e.op = -pauliOp P
  · rw [toFac_pos e h]
    exact supp_of_spanIn (spanIn_hermMono hX) _ h.choose_spec
  · rw [toFac_neg e h]
    intro x hx; simp [pauliSupport] at hx

lemma base_cone (c : PauliWord Q → ℝ) (S : Finset Q) (χ : Config Q) (hval : IsValidConfig χ)
    (hcoef : ∀ e ∈ χ, |e.coeff| ≤ 1) (hempty : ¬ (termsIn c S).Nonempty) (η : ℝ) :
    PauliProductCone (boltz (ham (restrictIn c S)) η * sigma χ * boltz (ham (restrictIn c S)) η) := by
  have hb : boltz (ham (restrictIn c S)) η = 1 := by
    unfold boltz; rw [ham_zero c S hempty, smul_zero, NormedSpace.exp_zero]
  rw [hb, Matrix.one_mul, Matrix.mul_one]
  have hsig : sigma χ = ((χ.map toFac).map fun f => (1 : Op Q) + ((f.1 : ℝ) : ℂ) • pauliOp f.2).prod := by
    unfold sigma
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun e he => ?_
    exact toFac_eq e (hval.1 e he)
  refine QThermalClassical.lemma_7 (ι := Unit) (fun _ => 1) (fun _ => χ.map toFac) (sigma χ)
    (fun _ => zero_le_one) ?_ ?_ ?_
  · intro _ f hf
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    exact (toFac_abs e).trans (hcoef e he)
  · intro _
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hval.2
    intro e e' he he' hd
    exact Finset.disjoint_of_subset_left (toFac_supp e (hval.1 e he))
      (Finset.disjoint_of_subset_right (toFac_supp e' (hval.1 e' he')) hd)
  · have := hasSum_fintype (fun _ : Unit => (((1 : ℝ) : ℝ) : ℂ) • ((χ.map toFac).map
      fun f => (1 : Op Q) + ((f.1 : ℝ) : ℂ) • pauliOp f.2).prod)
    simpa [hsig] using this

end Main

end L14

namespace L14

section Induct

variable {Q : Type} [Fintype Q] [DecidableEq Q]

open T35

lemma main_cone (c : PauliWord Q → ℝ) (hc0 : c (fun _ => 0) = 0) (v β : ℝ) (hv : 0 < v)
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (12 * v))
    (hsamp : ∀ S : Finset Q, (termsIn c S).Nonempty → ∀ a : PauliWord Q, c a ≠ 0 →
      (pauliSupport a ∩ S).Nonempty →
      ∃ σ : Sampler Q,
        (∀ t j, IsPauliProd (σ.o t j).C (σ.o t j).E ∧ (∀ b ∈ (σ.o t j).C, b ∈ termsIn c S) ∧
          1 ≤ (σ.o t j).C.length ∧ |(σ.o t j).b| ≤ (β * v / 2) ^ (σ.o t j).C.length) ∧
        σ.HasExpect (fun o => 1 + ((o.b : ℝ) : ℂ) • o.E)
          (propagator (ham (restrictIn c S)) (ham (restrictTouching c S (pauliSupport a)))
            (β / 2))) :
    ∀ n : ℕ, ∀ S : Finset Q, S.card ≤ n → ∀ χ : Config Q, IsValidConfig χ → PinInvariant S χ →
      (∀ e ∈ χ, |e.coeff| ≤ (1 / 2 : ℝ) ^ (uSet S e.terms).card) →
      (∀ e ∈ χ, ∀ w ∈ e.terms, c w ≠ 0) →
      PauliProductCone (boltz (ham (restrictIn c S)) (β / 2) * sigma χ *
        boltz (ham (restrictIn c S)) (β / 2)) := by
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hL : 6 * (1 / 12 : ℝ) / (1 - 1 / 2) ≤ 1 := by norm_num
  have h13 := QThermalClassical.lemma_13 c (1 / 2) (1 / 12) hq0 hq1 hL
  have hbv : β * v ≤ 1 / 12 := by
    have h1 := mul_le_mul_of_nonneg_right hβ hv.le
    have h2 : 1 / (12 * v) * v = 1 / 12 := by field_simp
    linarith
  have hbv0 : 0 ≤ β * v := mul_nonneg hβ0 hv.le
  have hbnd : ∀ (o : Outcome Q), 1 ≤ o.C.length → |o.b| ≤ (β * v / 2) ^ o.C.length →
      |o.b| ≤ (1 / 12) * (1 / 2) ^ o.C.length := by
    intro o hl hb
    refine hb.trans ?_
    rw [div_eq_mul_one_div (β * v) 2, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc (β * v) ^ o.C.length ≤ (β * v) ^ 1 :=
          pow_le_pow_of_le_one hbv0 (by linarith) hl
      _ ≤ 1 / 12 := by rw [pow_one]; exact hbv
  intro n
  induction n with
  | zero =>
    intro S hS χ hval hinv hcoef hterms
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    have hempty : ¬ (termsIn c S).Nonempty := by
      rintro ⟨P, hP, hPS⟩
      rw [hS0, Finset.subset_empty] at hPS
      have : P = fun _ => 0 := by
        funext x
        by_contra hx
        have : x ∈ pauliSupport P := by simp [pauliSupport, hx]
        rw [hPS] at this; simp at this
      exact hP (this ▸ hc0)
    exact base_cone c S χ hval ((h13.2 S χ hcoef)) hempty _
  | succ n ih =>
    intro S hS χ hval hinv hcoef hterms
    by_cases hne : (termsIn c S).Nonempty
    · obtain ⟨a, ha⟩ := (QThermalClassical.lemma_11 c hc0 (1 / 2) S χ).1 hne
      have hca : c a ≠ 0 ∧ (pauliSupport a ∩ S).Nonempty := by
        have hterm_ok : a ∈ termsIn c S → c a ≠ 0 ∧ (pauliSupport a ∩ S).Nonempty := by
          rintro ⟨hc, hsub⟩
          refine ⟨hc, ?_⟩
          have : ∃ x, a x ≠ 0 := by
            by_contra hall
            push_neg at hall
            have : a = fun _ => 0 := funext hall
            exact hc (this ▸ hc0)
          obtain ⟨x, hx⟩ := this
          have hxs : x ∈ pauliSupport a := by simp [pauliSupport, hx]
          exact ⟨x, Finset.mem_inter.mpr ⟨hxs, hsub hxs⟩⟩
        unfold IsAdmissible at ha
        rcases hl : χ.getLast? with _ | e₀
        · rw [hl] at ha; exact hterm_ok ha
        · rw [hl] at ha
          simp only at ha
          split_ifs at ha with hu
          · simp only [uSet, Finset.mem_filter, List.mem_toFinset] at ha
            exact ⟨hterms e₀ (List.mem_of_getLast? hl) a ha.1, ha.2⟩
          · exact hterm_ok ha
      obtain ⟨σ, hσ, hσexp⟩ := hsamp S hne a hca.1 hca.2
      have h12 := QThermalClassical.lemma_12 c hc0 β (1 / 2) hq0 hq1 S χ hval hinv a ha σ σ hσexp hσexp
      unfold HasStepExpect at h12
      refine cone_hasSum (fun t => ?_) h12
      refine cone_smul _ (mul_nonneg (σ.w_nonneg _) (σ.w_nonneg _)) (cone_sum _ _ fun j₁ _ =>
        cone_sum _ _ fun j₂ _ => cone_smul _ (mul_nonneg (σ.q_nonneg _ _) (σ.q_nonneg _ _))
          (cone_sum _ _ fun J _ => cone_smul _ ?_ ?_))
      · unfold pJ; split_ifs <;> linarith
      · set o₁ := σ.o t.1 j₁
        set o₂ := σ.o t.2 j₂
        have h11 := (QThermalClassical.lemma_11 c hc0 (1 / 2) S χ).2 a ha o₁ o₂ J
        have hp₁ := hσ t.1 j₁
        have hp₂ := hσ t.2 j₂
        refine ih _ ?_ _ ?_ (h11.2.1 hinv) ?_ ?_
        · have := Finset.card_lt_card h11.1
          omega
        · exact h11.2.2 hval hinv hp₁.1 hp₁.2.1 hp₂.1 hp₂.2.1
        · exact h13.1 S χ a ha o₁ o₂ (hbnd o₁ hp₁.2.2.1 hp₁.2.2.2) (hbnd o₂ hp₂.2.2.1 hp₂.2.2.2) J hcoef
        · exact terms_step c (1 / 2) S χ a o₁ o₂ J hterms (fun w hw => (hp₁.2.1 w hw).1)
            (fun w hw => (hp₂.2.1 w hw).1)
    · exact base_cone c S χ hval ((h13.2 S χ hcoef)) hne _

end Induct

end L14

open QThermalClassical L14 T35 in
theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] (c : PauliWord Q → ℝ)
    (hc0 : c (fun _ => 0) = 0) (v β : ℝ) (hv : 0 < v) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (12 * v))
    (hsamp : ∀ S : Finset Q, (termsIn c S).Nonempty → ∀ a : PauliWord Q, c a ≠ 0 →
      (pauliSupport a ∩ S).Nonempty →
      ∃ σ : Sampler Q,
        (∀ t j, IsPauliProd (σ.o t j).C (σ.o t j).E ∧ (∀ b ∈ (σ.o t j).C, b ∈ termsIn c S) ∧
          1 ≤ (σ.o t j).C.length ∧ |(σ.o t j).b| ≤ (β * v / 2) ^ (σ.o t j).C.length) ∧
        σ.HasExpect (fun o => 1 + ((o.b : ℝ) : ℂ) • o.E)
          (propagator (ham (restrictIn c S)) (ham (restrictTouching c S (pauliSupport a)))
            (β / 2))) :
    IsSeparable (gibbs (ham c) β) := by
  have hmain := main_cone c hc0 v β hv hβ0 hβ hsamp (Fintype.card Q) Finset.univ
    (Finset.card_le_univ _) [] ⟨by simp, by simp⟩ (by simp [PinInvariant]) (by simp) (by simp)
  have hres : restrictIn c Finset.univ = c := by
    funext P; simp [restrictIn]
  rw [hres] at hmain
  set E := NormedSpace.exp (((-β : ℝ) : ℂ) • ham c) with hE
  have hEeq : boltz (ham c) (β / 2) * sigma [] * boltz (ham c) (β / 2) = E := by
    unfold boltz
    simp only [sigma, List.map_nil, List.prod_nil, Matrix.mul_one]
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    congr 2
    push_cast; ring
  rw [hEeq] at hmain
  obtain ⟨W, hW, hEW⟩ := (cone_iff E).mp hmain
  set T := ∑ g : Gen Q, W g with hT
  have htrE : E.trace = (T : ℂ) := by
    rw [hEW, Matrix.trace_sum, hT, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [Matrix.trace_smul, trace_gen, smul_eq_mul, mul_one]
  have hTpos : 0 < T := by
    rcases (Finset.sum_nonneg fun g _ => hW g).lt_or_eq with h | h
    · exact h
    · exfalso
      have hall : ∀ g, W g = 0 := fun g =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => hW g)).mp h.symm g (Finset.mem_univ g)
      have hE0 : E = 0 := by rw [hEW]; simp [hall]
      have hinv := exp_mul_exp_neg (((-β : ℝ) : ℂ) • ham c)
      rw [← hE, hE0, zero_mul] at hinv
      have := congrFun (congrFun hinv (fun _ => false)) (fun _ => false)
      simp at this
  unfold QThermalClassical.IsSeparable gibbs
  simp only []
  rw [← hE, htrE]
  have hgib : ((T : ℂ))⁻¹ • E = ∑ g, (W g / T) • gen g := by
    rw [hEW, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [smul_smul, ← Complex.coe_smul]
    congr 1
    push_cast
    field_simp
  rw [hgib]
  refine (convex_convexHull ℝ _).sum_mem (fun g _ => div_nonneg (hW g) hTpos.le) ?_ ?_
  · rw [← Finset.sum_div, ← hT, div_self hTpos.ne']
  · intro g _
    apply subset_convexHull
    exact ⟨fun q => stabProj (g.1 q) (g.2 q), fun q => ⟨stabProj_psd _ _, trace_stabProj _ _⟩, rfl⟩
