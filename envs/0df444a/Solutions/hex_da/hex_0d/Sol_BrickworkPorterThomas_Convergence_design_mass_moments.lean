-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.design_mass_moments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:25:42.989159+00:00
-- url     : https://prove2.me/submissions/af8bbbec-3357-4734-b658-ab6bf8061ab4

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
open MeasureTheory BrickworkPorterThomas.Convergence
open scoped ComplexConjugate ComplexOrder Matrix
namespace BPT_F4
instance secondCountable_Mat (ι : Type) [Fintype ι] : SecondCountableTopology (Matrix ι ι ℂ) :=
  inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))
instance secondCountable_SU (ι : Type) [Fintype ι] [DecidableEq ι] : SecondCountableTopology (SU ι) :=
  TopologicalSpace.Subtype.secondCountableTopology _
theorem liftGate_mul {N : ℕ} (e : Fin 2 ↪ Fin N) (A B : QMat 2) :
    liftGate e A * liftGate e B = liftGate e (A * B) := by
  classical
  ext x y
  simp only [Matrix.mul_apply, liftGate]
  by_cases hxy : ∀ q, q ∉ Set.range e → x q = y q
  · rw [if_pos hxy]
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun z : Bits N => z ∘ e)]
    refine Finset.sum_congr rfl fun w _ => ?_
    let zw : Bits N := fun q => if q = e 0 then w 0 else if q = e 1 then w 1 else x q
    have hzw : zw ∘ e = w := by
      funext i; fin_cases i
      · simp [zw]
      · simp [zw, e.injective.ne (show (1 : Fin 2) ≠ 0 by decide)]
    have hagree : ∀ q, q ∉ Set.range e → x q = zw q := by
      intro q hq
      have h0 : q ≠ e 0 := fun h => hq ⟨0, h.symm⟩
      have h1 : q ≠ e 1 := fun h => hq ⟨1, h.symm⟩
      simp [zw, h0, h1]
    rw [Finset.sum_eq_single_of_mem zw (by simp [hzw])]
    · rw [if_pos hagree, if_pos (fun q hq => (hagree q hq).symm.trans (hxy q hq)), hzw]
    · intro z hz hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      by_cases hz1 : ∀ q, q ∉ Set.range e → x q = z q
      · exfalso; apply hne
        funext q
        by_cases hq : q ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hq
          have := congrFun hz i; have h2 := congrFun hzw i
          simp only [Function.comp_apply] at this h2
          rw [this, h2]
        · rw [← hz1 q hq, hagree q hq]
      · rw [if_neg hz1, zero_mul]
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz1 : ∀ q, q ∉ Set.range e → x q = z q
    · by_cases hz2 : ∀ q, q ∉ Set.range e → z q = y q
      · exact absurd (fun q hq => (hz1 q hq).trans (hz2 q hq)) hxy
      · rw [if_neg hz2, mul_zero]
    · rw [if_neg hz1, zero_mul]
theorem liftGate_one {N : ℕ} (e : Fin 2 ↪ Fin N) : liftGate e (1 : QMat 2) = 1 := by
  classical
  ext x y
  simp only [liftGate, Matrix.one_apply]
  by_cases hxy : ∀ q, q ∉ Set.range e → x q = y q
  · rw [if_pos hxy]
    by_cases h : x = y
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h2; apply h; funext q
      by_cases hq : q ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hq; exact congrFun h2 i
      · exact hxy q hq
  · rw [if_neg hxy, if_neg]
    rintro rfl; exact hxy (fun _ _ => rfl)
theorem liftGate_star {N : ℕ} (e : Fin 2 ↪ Fin N) (A : QMat 2) :
    star (liftGate e A) = liftGate e (star A) := by
  classical
  ext x y
  simp only [Matrix.star_apply, liftGate]
  by_cases hxy : ∀ q, q ∉ Set.range e → x q = y q
  · rw [if_pos hxy, if_pos (fun q hq => (hxy q hq).symm)]
  · rw [if_neg hxy, if_neg (fun h => hxy (fun q hq => (h q hq).symm)), star_zero]
theorem liftGate_mem {N : ℕ} (e : Fin 2 ↪ Fin N) (G : SU4) :
    liftGate e G.val ∈ Matrix.unitaryGroup (Bits N) ℂ := by
  have hG := (Matrix.mem_specialUnitaryGroup_iff.mp G.2).1
  rw [Matrix.mem_unitaryGroup_iff] at hG ⊢
  rw [liftGate_star, liftGate_mul, hG, liftGate_one]
theorem layerMat_mem (M j : ℕ) (g : Fin M → SU4) :
    layerMat M j g ∈ Matrix.unitaryGroup (Bits (2 * M)) ℂ := by
  unfold layerMat
  apply Submonoid.list_prod_mem
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨p, _, rfl⟩ := hx
  exact liftGate_mem _ _
theorem circuitMat_mem (M l : ℕ) (g : Gates M l) :
    circuitMat M l g ∈ Matrix.unitaryGroup (Bits (2 * M)) ℂ := by
  unfold circuitMat
  suffices ∀ (L : List (Fin l)) (U : QMat (2 * M)), U ∈ Matrix.unitaryGroup (Bits (2 * M)) ℂ →
      L.foldl (fun U (j : Fin l) => layerMat M j.val (g j) * U) U ∈
        Matrix.unitaryGroup (Bits (2 * M)) ℂ from this _ _ (Submonoid.one_mem _)
  intro L
  induction L with
  | nil => intro U hU; exact hU
  | cons a L ih => intro U hU; exact ih _ (Submonoid.mul_mem _ (layerMat_mem _ _ _) hU)
theorem continuous_liftGate {N : ℕ} (e : Fin 2 ↪ Fin N) :
    Continuous (fun G : QMat 2 => liftGate e G) := by
  classical
  refine continuous_pi fun x => continuous_pi fun y => ?_
  simp only [liftGate]
  split_ifs
  · exact (continuous_apply _).comp (continuous_apply _)
  · exact continuous_const
theorem continuous_layerMat (M j : ℕ) : Continuous (fun g : Fin M → SU4 => layerMat M j g) := by
  unfold layerMat
  apply continuous_list_prod
  intro p _
  exact (continuous_liftGate _).comp (continuous_subtype_val.comp (continuous_apply p))
theorem continuous_circuitMat (M l : ℕ) : Continuous (circuitMat M l) := by
  unfold circuitMat
  suffices ∀ (L : List (Fin l)) (U : Gates M l → QMat (2 * M)), Continuous U →
      Continuous (fun g => L.foldl (fun U (j : Fin l) => layerMat M j.val (g j) * U) (U g)) from
    this _ _ continuous_const
  intro L
  induction L with
  | nil => intro U hU; exact hU
  | cons a L ih =>
    intro U hU
    exact ih (fun g => layerMat M a.val (g a) * U g)
      (((continuous_layerMat M a.val).comp (continuous_apply a)).mul hU)
instance haarSU_prob (ι : Type) [Fintype ι] [DecidableEq ι] :
    IsProbabilityMeasure (haarSU ι) := ⟨Measure.haarMeasure_self⟩
instance gateLaw_prob (M l : ℕ) : IsProbabilityMeasure (gateLaw M l) := by
  unfold gateLaw; infer_instance
theorem measurable_circuitMat (M l : ℕ) : Measurable (circuitMat M l) :=
  (continuous_circuitMat M l).measurable
theorem col_norm {N : ℕ} {U : QMat N} (hU : U ∈ Matrix.unitaryGroup (Bits N) ℂ) (z : Bits N) :
    ∑ y, ‖U y z‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) z) z
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h2 : ∑ y, (star (U y z) * U y z) = ((∑ y, ‖U y z‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [RCLike.star_def, Complex.conj_mul']
  rw [h2] at h
  exact_mod_cast h
theorem entry_sq_le {N : ℕ} {U : QMat N} (hU : U ∈ Matrix.unitaryGroup (Bits N) ℂ) (b z : Bits N) :
    ‖U b z‖ ^ 2 ≤ 1 := by
  rw [← col_norm hU z]
  exact Finset.single_le_sum (f := fun y => ‖U y z‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)
theorem haar_mem {N : ℕ} (U : SU (Bits N)) : U.val ∈ Matrix.unitaryGroup (Bits N) ℂ :=
  (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
theorem continuous_outProb {N : ℕ} (b : Bits N) : Continuous (fun U : QMat N => outProb b U) := by
  unfold outProb
  exact ((continuous_apply _).comp (continuous_apply _)).norm.pow 2
open QAlgorithms QAlgorithms.IntrinsicLearning
theorem trace_cfc {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) : (cfc f A).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  rfl
theorem traceNorm_eq_sum {n : Type} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) :
    traceNorm Z = ∑ i, √((Matrix.isHermitian_conjTranspose_mul_self Z).eigenvalues i) := by
  unfold traceNorm
  rw [trace_cfc (Matrix.isHermitian_conjTranspose_mul_self Z)]
  simp
theorem frob_eq {n : Type} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) :
    ∑ i, ∑ j, ‖Z i j‖ ^ 2 = ∑ i, (Matrix.isHermitian_conjTranspose_mul_self Z).eigenvalues i := by
  have h := (Matrix.isHermitian_conjTranspose_mul_self Z).trace_eq_sum_eigenvalues
  have h2 : (Zᴴ * Z).trace = ((∑ i, ∑ j, ‖Z i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    push_cast
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.star_def, Complex.conj_mul']
  rw [h2] at h
  exact Complex.ofReal_injective (by rw [h]; push_cast; rfl)
theorem eig_nonneg {n : Type} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) (i : n) :
    0 ≤ (Matrix.isHermitian_conjTranspose_mul_self Z).eigenvalues i :=
  (Matrix.posSemidef_conjTranspose_mul_self Z).eigenvalues_nonneg i
theorem traceNorm_le_frob {n : Type} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) :
    traceNorm Z ≤ √(Fintype.card n : ℝ) * √(∑ i, ∑ j, ‖Z i j‖ ^ 2) := by
  rw [traceNorm_eq_sum, frob_eq, ← Real.sqrt_mul (by positivity)]
  set ev := (Matrix.isHermitian_conjTranspose_mul_self Z).eigenvalues
  have hs : 0 ≤ ∑ i, √(ev i) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  rw [← Real.sqrt_sq hs]
  apply Real.sqrt_le_sqrt
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => √(ev i)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  calc (∑ i, √(ev i)) ^ 2 ≤ (∑ i, √(ev i) ^ 2) * Fintype.card n := this
    _ = Fintype.card n * ∑ i, ev i := by
      rw [mul_comm]; congr 1
      exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (eig_nonneg Z i)
theorem frob_le_traceNorm {n : Type} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) :
    √(∑ i, ∑ j, ‖Z i j‖ ^ 2) ≤ traceNorm Z := by
  rw [traceNorm_eq_sum, frob_eq]
  set ev := (Matrix.isHermitian_conjTranspose_mul_self Z).eigenvalues
  have hs : 0 ≤ ∑ i, √(ev i) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  rw [← Real.sqrt_sq hs]
  apply Real.sqrt_le_sqrt
  calc ∑ i, ev i = ∑ i, √(ev i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => (Real.sq_sqrt (eig_nonneg Z i)).symm
    _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Real.sqrt_nonneg _
theorem mulVec_sq_le {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (w : ι → ℂ) :
    ∑ i, ‖(A.mulVec w) i‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ ^ 2 * ∑ i, ‖w i‖ ^ 2 := by
  have h := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm (WithLp.toLp 2 w)
  rw [Matrix.toEuclideanCLM_toLp] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2
open scoped MatrixOrder in
theorem cfc_sqrt_sq {n : Type} [Fintype n] [DecidableEq n] {Y : Matrix n n ℂ} (hY : Y.IsHermitian) :
    cfc Real.sqrt (Yᴴ * Y) = cfc (fun x : ℝ => |x|) Y := by
  have hs : IsSelfAdjoint Y := hY
  have h1 : Yᴴ * Y = cfc (fun x : ℝ => x ^ 2) Y := by
    rw [cfc_pow (fun x : ℝ => x) 2 Y, cfc_id' ℝ Y, hY.eq, sq]
  rw [h1, ← cfc_comp Real.sqrt (fun x : ℝ => x ^ 2) Y]
  exact cfc_congr fun x _ => by simp [Function.comp, Real.sqrt_sq_eq_abs]
open scoped MatrixOrder in
theorem traceNorm_herm {n : Type} [Fintype n] [DecidableEq n] {Y : Matrix n n ℂ} (hY : Y.IsHermitian) :
    traceNorm Y = (cfc (fun x : ℝ => |x|) Y).trace.re := by
  unfold traceNorm; rw [cfc_sqrt_sq hY]
open scoped MatrixOrder in
theorem traceNorm_psd {n : Type} [Fintype n] [DecidableEq n] {Y : Matrix n n ℂ} (hY : Y.PosSemidef) :
    traceNorm Y = Y.trace.re := by
  rw [traceNorm_herm hY.1]
  have h0 : 0 ≤ Y := hY.nonneg
  congr 2
  rw [cfc_congr (g := fun x : ℝ => x) fun x hx => abs_of_nonneg (spectrum_nonneg_of_nonneg h0 hx)]
  exact cfc_id' ℝ Y
open scoped MatrixOrder in
theorem re_diag_nonneg {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (h : 0 ≤ A) (i : n) :
    0 ≤ (A i i).re :=
  (Complex.nonneg_iff.mp ((Matrix.nonneg_iff_posSemidef.mp h).diag_nonneg (i := i))).1
open scoped MatrixOrder in
theorem abs_sum_diag_le {n : Type} [Fintype n] [DecidableEq n] {Y : Matrix n n ℂ} (hY : Y.IsHermitian)
    (S : Finset n) : |∑ P ∈ S, (Y P P).re| ≤ traceNorm Y := by
  have hs : IsSelfAdjoint Y := hY
  set A := cfc (fun x : ℝ => |x|) Y
  have hA : 0 ≤ A := cfc_nonneg fun x _ => abs_nonneg x
  have h1 : 0 ≤ A - Y := by
    have : A - Y = cfc (fun x : ℝ => |x| - x) Y := by rw [cfc_sub (a := Y) (f := fun x : ℝ => |x|) (g := fun x => x), cfc_id' ℝ Y]
    rw [this]; exact cfc_nonneg fun x _ => by linarith [le_abs_self x]
  have h2 : 0 ≤ A + Y := by
    have : A + Y = cfc (fun x : ℝ => |x| + x) Y := by rw [cfc_add (a := Y) (fun x : ℝ => |x|) (fun x => x), cfc_id' ℝ Y]
    rw [this]; exact cfc_nonneg fun x _ => by linarith [neg_abs_le x]
  have hle : ∑ P ∈ S, (A P P).re ≤ traceNorm Y := by
    rw [traceNorm_herm hY]
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => re_diag_nonneg hA i
  rw [abs_le]
  constructor
  · have : ∀ P, -(A P P).re ≤ (Y P P).re := fun P => by
      have := re_diag_nonneg h2 P; simp only [Matrix.add_apply, Complex.add_re] at this; linarith
    have := Finset.sum_le_sum fun P (_ : P ∈ S) => this P
    rw [Finset.sum_neg_distrib] at this; linarith
  · have : ∀ P, (Y P P).re ≤ (A P P).re := fun P => by
      have := re_diag_nonneg h1 P; simp only [Matrix.sub_apply, Complex.sub_re] at this; linarith
    exact (Finset.sum_le_sum fun P (_ : P ∈ S) => this P).trans hle
theorem block_bound (N k : ℕ) (ν : Measure (QMat N))
    (B : Matrix (Fin (Fintype.card (Fin k → Bits N))) (Fin (Fintype.card (Fin k → Bits N))) ℂ) :
    ∑ i, ∑ i', ‖((Matrix.reindexLinearEquiv ℂ ℂ (kfoldEquiv N k) (kfoldEquiv N k)).toLinearMap ∘ₗ
      (twirl ν k - twirl (haarLaw N) k) ∘ₗ
      (Matrix.reindexLinearEquiv ℂ ℂ (kfoldEquiv N k).symm (kfoldEquiv N k).symm).toLinearMap) B i i'‖ ^ 2
      ≤ ‖Matrix.toEuclideanCLM (n := (Fin k → Bits N) × (Fin k → Bits N)) (𝕜 := ℂ)
        (Matrix.of fun xy ab => twirlCoeff ν k xy.1 xy.2 ab.1 ab.2 -
          twirlCoeff (haarLaw N) k xy.1 xy.2 ab.1 ab.2)‖ ^ 2 * ∑ i, ∑ i', ‖B i i'‖ ^ 2 := by
  set e := kfoldEquiv N k
  set Tm : Matrix ((Fin k → Bits N) × (Fin k → Bits N)) ((Fin k → Bits N) × (Fin k → Bits N)) ℂ :=
    Matrix.of fun xy ab => twirlCoeff ν k xy.1 xy.2 ab.1 ab.2 -
          twirlCoeff (haarLaw N) k xy.1 xy.2 ab.1 ab.2
  set w : (Fin k → Bits N) × (Fin k → Bits N) → ℂ := fun ab => B (e ab.1) (e ab.2)
  have hentry : ∀ i i', ((Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap ∘ₗ
      (twirl ν k - twirl (haarLaw N) k) ∘ₗ
      (Matrix.reindexLinearEquiv ℂ ℂ e.symm e.symm).toLinearMap) B i i' =
      (Tm.mulVec w) (e.symm i, e.symm i') := by
    intro i i'
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      LinearMap.sub_apply, Matrix.sub_apply, Equiv.symm_symm, twirl, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.of_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Tm, w,
      ← Finset.sum_sub_distrib, sub_mul]
  simp_rw [hentry]
  have hL : ∑ i, ∑ i', ‖(Tm.mulVec w) (e.symm i, e.symm i')‖ ^ 2 =
      ∑ xy, ‖(Tm.mulVec w) xy‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    rw [Equiv.sum_comp e.symm (fun x => ∑ i', ‖(Tm.mulVec w) (x, e.symm i')‖ ^ 2)]
    exact Finset.sum_congr rfl fun x _ => Equiv.sum_comp e.symm (fun y => ‖(Tm.mulVec w) (x, y)‖ ^ 2)
  have hR : ∑ i, ∑ i', ‖B i i'‖ ^ 2 = ∑ ab, ‖w ab‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    rw [← Equiv.sum_comp e (fun i => ∑ i', ‖B i i'‖ ^ 2)]
    exact Finset.sum_congr rfl fun x _ => (Equiv.sum_comp e (fun y => ‖B (e x) y‖ ^ 2)).symm
  rw [hL, hR]
  exact mulVec_sq_le Tm w
theorem elem_bound (N k : ℕ) (ν : Measure (QMat N))
    (X : Matrix (Fin (Fintype.card (Fin k → Bits N)) × Fin (Fintype.card (Fin k → Bits N)))
      (Fin (Fintype.card (Fin k → Bits N)) × Fin (Fintype.card (Fin k → Bits N))) ℂ)
    (hX : traceNorm X ≤ 1) :
    traceNorm (idTensorSuperop (R := Fin (Fintype.card (Fin k → Bits N)))
      ((Matrix.reindexLinearEquiv ℂ ℂ (kfoldEquiv N k) (kfoldEquiv N k)).toLinearMap ∘ₗ
      (twirl ν k - twirl (haarLaw N) k) ∘ₗ
      (Matrix.reindexLinearEquiv ℂ ℂ (kfoldEquiv N k).symm (kfoldEquiv N k).symm).toLinearMap) X) ≤ (2 : ℝ) ^ (N * k) *
      ‖Matrix.toEuclideanCLM (n := (Fin k → Bits N) × (Fin k → Bits N)) (𝕜 := ℂ)
        (Matrix.of fun xy ab => twirlCoeff ν k xy.1 xy.2 ab.1 ab.2 -
          twirlCoeff (haarLaw N) k xy.1 xy.2 ab.1 ab.2)‖ := by
  set T := ‖Matrix.toEuclideanCLM (n := (Fin k → Bits N) × (Fin k → Bits N)) (𝕜 := ℂ)
        (Matrix.of fun xy ab => twirlCoeff ν k xy.1 xy.2 ab.1 ab.2 -
          twirlCoeff (haarLaw N) k xy.1 xy.2 ab.1 ab.2)‖ with hT
  have hT0 : 0 ≤ T := norm_nonneg _
  have hD : (Fintype.card (Fin k → Bits N) : ℝ) = (2 : ℝ) ^ (N * k) := by
    simp [Fintype.card_fun, pow_mul]
  set Δ := ((Matrix.reindexLinearEquiv ℂ ℂ (kfoldEquiv N k) (kfoldEquiv N k)).toLinearMap ∘ₗ
      (twirl ν k - twirl (haarLaw N) k) ∘ₗ
      (Matrix.reindexLinearEquiv ℂ ℂ (kfoldEquiv N k).symm (kfoldEquiv N k).symm).toLinearMap)
  set Y := idTensorSuperop (R := Fin (Fintype.card (Fin k → Bits N))) Δ X
  have hfrob : ∑ P, ∑ Q, ‖Y P Q‖ ^ 2 ≤ T ^ 2 * ∑ P, ∑ Q, ‖X P Q‖ ^ 2 := by
    have hY : ∀ P Q, Y P Q = Δ (Matrix.of fun i i' => X (P.1, i) (Q.1, i')) P.2 Q.2 := fun _ _ => rfl
    simp only [hY, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.sum_comm]
    calc _ ≤ ∑ q, T ^ 2 * ∑ i, ∑ i', ‖X (p, i) (q, i')‖ ^ 2 :=
          Finset.sum_le_sum fun q _ => (block_bound N k ν (Matrix.of fun i i' => X (p, i) (q, i'))).trans_eq
            (by simp only [Matrix.of_apply, hT])
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
  have hXf := frob_le_traceNorm X
  have hc : √(Fintype.card (Fin (Fintype.card (Fin k → Bits N)) × Fin (Fintype.card (Fin k → Bits N))) : ℝ)
      = (2 : ℝ) ^ (N * k) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, hD, Real.sqrt_mul_self (by positivity)]
  calc traceNorm Y ≤ _ := traceNorm_le_frob Y
    _ ≤ (2 : ℝ) ^ (N * k) * (T * traceNorm X) := by
      rw [hc]
      gcongr
      calc √(∑ P, ∑ Q, ‖Y P Q‖ ^ 2) ≤ √(T ^ 2 * ∑ P, ∑ Q, ‖X P Q‖ ^ 2) := Real.sqrt_le_sqrt hfrob
        _ = T * √(∑ P, ∑ Q, ‖X P Q‖ ^ 2) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hT0]
        _ ≤ T * traceNorm X := by gcongr
    _ ≤ (2 : ℝ) ^ (N * k) * T := by
      gcongr
      calc T * traceNorm X ≤ T * 1 := by gcongr
        _ = T := mul_one T
theorem designError_le (N k : ℕ) (ν : Measure (QMat N)) :
    designError ν k ≤ (2 : ℝ) ^ (N * k) *
      ‖Matrix.toEuclideanCLM (n := (Fin k → Bits N) × (Fin k → Bits N)) (𝕜 := ℂ)
        (Matrix.of fun xy ab => twirlCoeff ν k xy.1 xy.2 ab.1 ab.2 -
          twirlCoeff (haarLaw N) k xy.1 xy.2 ab.1 ab.2)‖ := by
  unfold designError diamondNorm
  refine csSup_le ?_ ?_
  · exact ⟨_, 0, by simp [traceNorm], rfl⟩
  rintro v ⟨X, hX, rfl⟩
  exact elem_bound N k ν X hX
theorem designError_bdd (N k : ℕ) (ν : Measure (QMat N)) :
    BddAbove {v | ∃ X : Matrix (Fin (Fintype.card (Fin k → Bits N)) × Fin (Fintype.card (Fin k → Bits N)))
      (Fin (Fintype.card (Fin k → Bits N)) × Fin (Fintype.card (Fin k → Bits N))) ℂ,
      traceNorm X ≤ 1 ∧ v = traceNorm (idTensorSuperop (R := Fin (Fintype.card (Fin k → Bits N)))
      ((Matrix.reindexLinearEquiv ℂ ℂ (kfoldEquiv N k) (kfoldEquiv N k)).toLinearMap ∘ₗ
      (twirl ν k - twirl (haarLaw N) k) ∘ₗ
      (Matrix.reindexLinearEquiv ℂ ℂ (kfoldEquiv N k).symm (kfoldEquiv N k).symm).toLinearMap) X)} := by
  refine ⟨(2 : ℝ) ^ (N * k) *
      ‖Matrix.toEuclideanCLM (n := (Fin k → Bits N) × (Fin k → Bits N)) (𝕜 := ℂ)
        (Matrix.of fun xy ab => twirlCoeff ν k xy.1 xy.2 ab.1 ab.2 -
          twirlCoeff (haarLaw N) k xy.1 xy.2 ab.1 ab.2)‖, ?_⟩
  rintro v ⟨X, hX, rfl⟩
  exact elem_bound N k ν X hX
theorem delta_apply (N k : ℕ) (ν : Measure (QMat N))
    (B : Matrix (Fin (Fintype.card (Fin k → Bits N))) (Fin (Fintype.card (Fin k → Bits N))) ℂ)
    (i i' : Fin (Fintype.card (Fin k → Bits N))) :
    ((Matrix.reindexLinearEquiv ℂ ℂ (kfoldEquiv N k) (kfoldEquiv N k)).toLinearMap ∘ₗ
      (twirl ν k - twirl (haarLaw N) k) ∘ₗ
      (Matrix.reindexLinearEquiv ℂ ℂ (kfoldEquiv N k).symm (kfoldEquiv N k).symm).toLinearMap) B i i' =
      ((Matrix.of fun xy ab => twirlCoeff ν k xy.1 xy.2 ab.1 ab.2 -
          twirlCoeff (haarLaw N) k xy.1 xy.2 ab.1 ab.2 :
          Matrix ((Fin k → Bits N) × (Fin k → Bits N)) ((Fin k → Bits N) × (Fin k → Bits N)) ℂ).mulVec
        (fun ab => B (kfoldEquiv N k ab.1) (kfoldEquiv N k ab.2)))
        ((kfoldEquiv N k).symm i, (kfoldEquiv N k).symm i') := by
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      LinearMap.sub_apply, Matrix.sub_apply, Equiv.symm_symm, twirl, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.of_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      ← Finset.sum_sub_distrib, sub_mul]
theorem coeff_star {N : ℕ} (ν : Measure (QMat N)) (k : ℕ) (x y a b : Fin k → Bits N) :
    star (twirlCoeff ν k y x a b) = twirlCoeff ν k x y b a := by
  unfold twirlCoeff
  rw [RCLike.star_def, ← integral_conj]
  congr 1; funext U
  simp [mul_comm]
theorem coeff_diag {N : ℕ} (ν : Measure (QMat N)) (k : ℕ) (x : Fin k → Bits N) :
    twirlCoeff ν k x x (fun _ => zeroBits N) (fun _ => zeroBits N) =
      ((∫ U, ∏ m, ‖U (x m) (zeroBits N)‖ ^ 2 ∂ν : ℝ) : ℂ) := by
  unfold twirlCoeff BrickworkPorterThomas.Convergence.tensorPow
  refine (integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)).trans integral_ofReal
  show (∏ m, U (x m) (zeroBits N)) * conj (∏ m, U (x m) (zeroBits N)) = _
  rw [Complex.mul_conj', Complex.norm_prod]
  push_cast
  exact (Finset.prod_pow _ 2 _).symm
theorem pointwise_mass {N : ℕ} {U : QMat N} (hU : U ∈ Matrix.unitaryGroup (Bits N) ℂ) (k j : ℕ)
    (hj : j ≤ k) (T : Finset (Bits N)) :
    ∑ x ∈ Fintype.piFinset (fun m : Fin k => if (m : ℕ) < j then T else Finset.univ),
      ∏ m, ‖U (x m) (zeroBits N)‖ ^ 2 = (∑ y ∈ T, ‖U y (zeroBits N)‖ ^ 2) ^ j := by
  rw [← Finset.prod_univ_sum (fun m : Fin k => if (m : ℕ) < j then T else Finset.univ)
    (fun _ y => ‖U y (zeroBits N)‖ ^ 2)]
  have : ∀ m : Fin k, (∑ y ∈ (if (m : ℕ) < j then T else Finset.univ), ‖U y (zeroBits N)‖ ^ 2) =
      if (m : ℕ) < j then ∑ y ∈ T, ‖U y (zeroBits N)‖ ^ 2 else 1 := by
    intro m; split_ifs
    · rfl
    · exact col_norm hU _
  simp_rw [this]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Fin.card_filter_val_lt,
    min_eq_right hj]
theorem mass_sum {α : Type} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {N : ℕ} (φ : α → QMat N)
    (hφ : Continuous φ) (hu : ∀ a, φ a ∈ Matrix.unitaryGroup (Bits N) ℂ) (k j : ℕ) (hj : j ≤ k)
    (T : Finset (Bits N)) :
    ∑ x ∈ Fintype.piFinset (fun m : Fin k => if (m : ℕ) < j then T else Finset.univ),
      ∫ U, ∏ m, ‖U (x m) (zeroBits N)‖ ^ 2 ∂(μ.map φ) =
      ∫ U, (∑ y ∈ T, ‖U y (zeroBits N)‖ ^ 2) ^ j ∂(μ.map φ) := by
  have hc : ∀ x : Fin k → Bits N, Continuous fun U : QMat N => ∏ m, ‖U (x m) (zeroBits N)‖ ^ 2 :=
    fun x => continuous_finset_prod _ fun m _ =>
      ((continuous_apply _).comp (continuous_apply _)).norm.pow 2
  have hs : Continuous fun U : QMat N =>
      ∑ x ∈ Fintype.piFinset (fun m : Fin k => if (m : ℕ) < j then T else Finset.univ),
        ∏ m, ‖U (x m) (zeroBits N)‖ ^ 2 := continuous_finset_sum _ fun x _ => hc x
  have hR : Continuous fun U : QMat N => (∑ y ∈ T, ‖U y (zeroBits N)‖ ^ 2) ^ j :=
    (continuous_finset_sum _ fun y _ =>
      ((continuous_apply (zeroBits N)).comp (continuous_apply y)).norm.pow 2).pow j
  rw [← integral_finset_sum]
  · rw [integral_map hφ.aemeasurable hs.aestronglyMeasurable,
      integral_map hφ.aemeasurable hR.aestronglyMeasurable]
    congr 1; funext a
    exact pointwise_mass (hu a) k j hj T
  · intro x _
    rw [integrable_map_measure (hc x).aestronglyMeasurable hφ.aemeasurable]
    exact ((hc x).comp hφ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
noncomputable def Dl (N k : ℕ) (ν : Measure (QMat N)) :
    Matrix (Fin (Fintype.card (Fin k → Bits N))) (Fin (Fintype.card (Fin k → Bits N))) ℂ →ₗ[ℂ]
      Matrix (Fin (Fintype.card (Fin k → Bits N))) (Fin (Fintype.card (Fin k → Bits N))) ℂ :=
  (Matrix.reindexLinearEquiv ℂ ℂ (kfoldEquiv N k) (kfoldEquiv N k)).toLinearMap ∘ₗ
      (twirl ν k - twirl (haarLaw N) k) ∘ₗ
      (Matrix.reindexLinearEquiv ℂ ℂ (kfoldEquiv N k).symm (kfoldEquiv N k).symm).toLinearMap
theorem gen_mass (α : Type) [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {N : ℕ} (φ : α → QMat N)
    (hφ : Continuous φ) (hu : ∀ a, φ a ∈ Matrix.unitaryGroup (Bits N) ℂ) (k j : ℕ) (hj : j ≤ k)
    (T : Finset (Bits N)) :
    |∫ U, (∑ y ∈ T, ‖U y (zeroBits N)‖ ^ 2) ^ j ∂(μ.map φ) -
      ∫ U, (∑ y ∈ T, ‖U y (zeroBits N)‖ ^ 2) ^ j ∂haarLaw N| ≤ designError (μ.map φ) k := by
  set ν := μ.map φ with hν
  set e := kfoldEquiv N k
  set z0 : Fin k → Bits N := fun _ => zeroBits N
  set a0 := e z0
  set Tm : Matrix ((Fin k → Bits N) × (Fin k → Bits N)) ((Fin k → Bits N) × (Fin k → Bits N)) ℂ :=
    Matrix.of fun xy ab => twirlCoeff ν k xy.1 xy.2 ab.1 ab.2 -
      twirlCoeff (haarLaw N) k xy.1 xy.2 ab.1 ab.2 with hTm
  let X : Matrix (Fin (Fintype.card (Fin k → Bits N)) × Fin (Fintype.card (Fin k → Bits N)))
      (Fin (Fintype.card (Fin k → Bits N)) × Fin (Fintype.card (Fin k → Bits N))) ℂ :=
    Matrix.of fun P Q => if P = (a0, a0) ∧ Q = (a0, a0) then 1 else 0
  have hXd : X = Matrix.diagonal fun P => if P = (a0, a0) then 1 else 0 := by
    ext P Q
    simp only [X, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases h : P = Q
    · subst h; simp
    · rw [if_neg h, if_neg]; rintro ⟨h1, h2⟩; exact h (h1.trans h2.symm)
  have hXpsd : X.PosSemidef := by
    rw [hXd]; exact Matrix.PosSemidef.diagonal fun P => by
      simp only [Pi.zero_apply]; split_ifs <;> simp
  have hX1 : traceNorm X ≤ 1 := by
    rw [traceNorm_psd hXpsd, hXd, Matrix.trace_diagonal]; simp
  set Y := idTensorSuperop (R := Fin (Fintype.card (Fin k → Bits N))) (Dl N k ν) X with hYdef
  have hY : ∀ P Q, Y P Q = if P.1 = a0 ∧ Q.1 = a0 then Tm (e.symm P.2, e.symm Q.2) (z0, z0) else 0 := by
    intro P Q
    show Dl N k ν (Matrix.of fun i i' => X (P.1, i) (Q.1, i')) P.2 Q.2 = _
    unfold Dl
    rw [delta_apply]
    split_ifs with h
    · have hw : (fun ab : (Fin k → Bits N) × (Fin k → Bits N) =>
          (Matrix.of fun i i' => X (P.1, i) (Q.1, i')) (e ab.1) (e ab.2)) = Pi.single (z0, z0) 1 := by
        funext ab
        simp only [Matrix.of_apply, X, h.1, h.2, Prod.mk.injEq, true_and, a0,
          e.apply_eq_iff_eq, Pi.single_apply, Prod.ext_iff]
      rw [hw, Matrix.mulVec_single_one]; rfl
    · have hw : (fun ab : (Fin k → Bits N) × (Fin k → Bits N) =>
          (Matrix.of fun i i' => X (P.1, i) (Q.1, i')) (e ab.1) (e ab.2)) = 0 := by
        funext ab
        simp only [Matrix.of_apply, X, Pi.zero_apply]
        rw [if_neg]; rintro ⟨h1, h2⟩
        exact h ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
      rw [hw, Matrix.mulVec_zero]; rfl
  have hherm : Y.IsHermitian := by
    ext P Q
    rw [Matrix.conjTranspose_apply, hY, hY]
    by_cases h : P.1 = a0 ∧ Q.1 = a0
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
      simp only [Tm, Matrix.of_apply, star_sub, coeff_star]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩), star_zero]
  have hle : traceNorm Y ≤ designError ν k :=
    le_csSup (designError_bdd N k ν) ⟨X, hX1, rfl⟩
  set S := Fintype.piFinset (fun m : Fin k => if (m : ℕ) < j then T else Finset.univ)
  let emb : (Fin k → Bits N) ↪ Fin (Fintype.card (Fin k → Bits N)) × Fin (Fintype.card (Fin k → Bits N)) :=
    ⟨fun x => (a0, e x), fun x y hxy => e.injective (congrArg Prod.snd hxy)⟩
  have habs := abs_sum_diag_le hherm (S.map emb)
  have hkey : ∑ P ∈ S.map emb, (Y P P).re =
      ∫ U, (∑ y ∈ T, ‖U y (zeroBits N)‖ ^ 2) ^ j ∂ν -
        ∫ U, (∑ y ∈ T, ‖U y (zeroBits N)‖ ^ 2) ^ j ∂haarLaw N := by
    rw [Finset.sum_map]
    have : ∀ x ∈ S, (Y (a0, e x) (a0, e x)).re =
        ∫ U, ∏ m, ‖U (x m) (zeroBits N)‖ ^ 2 ∂ν - ∫ U, ∏ m, ‖U (x m) (zeroBits N)‖ ^ 2 ∂haarLaw N := by
      intro x _
      rw [hY, if_pos ⟨rfl, rfl⟩]
      simp only [Equiv.symm_apply_apply, Tm, Matrix.of_apply]
      rw [coeff_diag, coeff_diag, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
    rw [show ∑ x ∈ S, (Y (emb x) (emb x)).re = ∑ x ∈ S, (Y (a0, e x) (a0, e x)).re from rfl]
    rw [Finset.sum_congr rfl (fun x hx => this x hx), Finset.sum_sub_distrib, hν, mass_sum μ φ hφ hu k j hj T]
    unfold haarLaw
    rw [mass_sum _ Subtype.val continuous_subtype_val (fun U => haar_mem U) k j hj T]
  rw [← hkey]
  exact habs.trans hle
end BPT_F4
open BrickworkPorterThomas.Convergence in
theorem solution (M l k j : ℕ) (T : Finset (Bits (2 * M))) (hj : j ≤ k) :
    |∫ U, (∑ y ∈ T, ‖U y (zeroBits (2 * M))‖ ^ 2) ^ j ∂circuitLaw M l -
      ∫ U, (∑ y ∈ T, ‖U y (zeroBits (2 * M))‖ ^ 2) ^ j ∂haarLaw (2 * M)| ≤
      designError (circuitLaw M l) k :=
  BPT_F4.gen_mass (Gates M l) (gateLaw M l) (circuitMat M l) (BPT_F4.continuous_circuitMat M l)
    (BPT_F4.circuitMat_mem M l) k j hj T
