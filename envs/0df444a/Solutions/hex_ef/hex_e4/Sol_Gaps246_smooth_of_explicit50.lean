-- Prove2me | solution 1 for Gaps246.smooth_of_explicit50
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:37:41.627206+00:00
-- url     : https://prove2.me/submissions/0046e584-ce5e-4089-877e-6fa84e7fb3e3

import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
import Definitions.hex_55.hex_64.Def_PG246_RationalCertificate
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Order.CompletePartialOrder

/- PrimeGapsTheory.Analysis.Simplex -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Scaled standard simplex

The scaled standard simplex `𝓡(k, s)` of nonnegative vectors in `EuclideanSpace ℝ (Fin k)` whose
coordinates sum to at most `s`, together with its closedness and compactness.

## Main definitions

* `EuclideanSpace.scaledStdSimplex`: the simplex, with scoped notation `𝓡(k, s)` and `𝓡 k`.
-/


open EuclideanSpace Finset Metric

local notation "ES(" 𝕜:65 ", " k:65 ")" => EuclideanSpace 𝕜 (Fin k)

namespace EuclideanSpace
open scoped PrimeGaps
theorem scaledStdSimplex_subset_closedBall {k : ℕ} {s : ℝ} :
    𝓡(k, s) ⊆ closedBall 0 s := fun x hx ↦ by
  simp_rw [mem_closedBall_zero_iff, norm_eq, Real.norm_eq_abs, abs_of_nonneg (hx.1 _)]
  grw [sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hx.1 i]
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (sum_nonneg fun i _ ↦ hx.1 i)] using hx.2

theorem isClosed_scaledStdSimplex {k : ℕ} {s : ℝ} : IsClosed (𝓡(k, s)) := by
  rw [scaledStdSimplex, Set.ofPred_and, Set.ofPred_forall]
  refine .inter (isClosed_iInter fun _ ↦ isClosed_le ?_ ?_) <| isClosed_le ?_ ?_ <;> fun_prop

theorem isCompact_scaledStdSimplex {k : ℕ} {s : ℝ} : IsCompact (𝓡(k, s)) :=
  isCompact_of_isClosed_isBounded isClosed_scaledStdSimplex <|
    isBounded_closedBall.subset scaledStdSimplex_subset_closedBall

end EuclideanSpace
end

/- PrimeGapsTheory.Analysis.Tonelli.EuclideanLemmas -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Measure-preserving maps between Euclidean spaces

Equivalences of Euclidean spaces that isolate or split off coordinates, and the fact that they
preserve Lebesgue measure. These are the change-of-variables maps used to apply Tonelli's theorem
in Euclidean coordinates.
-/


open Fin MeasureTheory EuclideanSpace

local notation "ES(" 𝕜:65 ", " k:65 ")" => EuclideanSpace 𝕜 (Fin k)

namespace Fin

/-- Isolate a chosen `k : Fin n`. -/
def finIsolateEquivSum {n : ℕ} (k : Fin n) : Fin n ≃ Fin (n - 1) ⊕ Fin 1 where
  toFun i := if h : i = k then .inr 0 else .inl ⟨if i < k then i else i - 1, by grind⟩
  invFun i := i.elim (fun j : Fin (n - 1) ↦ ⟨if (j : ℕ) < k then j else j + 1, by grind⟩) ![k]
  left_inv i := by
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, isValue]
    split_ifs <;> simp <;> grind
  right_inv i := by
    cases i
    · simp [Fin.ext_iff]
      grind
    · simp [Subsingleton.elim (α := Fin 1) _ 0]

end Fin

namespace EuclideanSpace

/-- Isolate a chosen `k : Fin n`. -/
noncomputable def finIsolateEquivProd (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (k : Fin n) :
    ES(𝕜, n) ≃L[𝕜] ES(𝕜, n - 1) × ES(𝕜, 1) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (finIsolateEquivSum k)).toContinuousLinearEquiv.trans
    sumEquivProd

theorem measurePreserving_sumEquivProd {ι κ : Type*} [Fintype ι] [Fintype κ] :
    MeasurePreserving (sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)) volume volume :=
  have h₁ : MeasurePreserving
      (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ι → ℝ)) (WithLp 2 (κ → ℝ)))
      volume volume :=
    WithLp.volume_preserving_ofLp (WithLp 2 (ι → ℝ)) (WithLp 2 (κ → ℝ))
  have h₂ : MeasurePreserving (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : ι ⊕ κ ↦ ℝ)) volume volume :=
    LinearIsometryEquiv.measurePreserving _
  h₁.comp h₂

theorem measurePreserving_finAddEquivProd {n m : ℕ} :
    MeasurePreserving (finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)) volume volume :=
  measurePreserving_sumEquivProd.comp (LinearIsometryEquiv.measurePreserving _)

theorem measurePreserving_finIsolateEquivProd {n : ℕ} (k : Fin n) :
    MeasurePreserving (finIsolateEquivProd ℝ k) volume volume :=
  measurePreserving_sumEquivProd.comp
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finIsolateEquivSum k)).measurePreserving

theorem measurePreserving_symm_finIsolateEquivProd {n : ℕ} (k : Fin n) :
    MeasurePreserving (finIsolateEquivProd ℝ k).symm volume volume :=
  (measurePreserving_finIsolateEquivProd k).symm
    (finIsolateEquivProd ℝ k).toHomeomorph.toMeasurableEquiv

end EuclideanSpace
end

/- PrimeGapsTheory.Analysis.Tonelli.LpGeneral -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-!
# Tonelli operators on Lᵖ

For `S ⊆ α × β` that is "essentially finite" along `β`, we define a continuous linear operator
`Lp.integralLeftCLM : Lᵖ(S) → Lᵖ(α)` given by `f ↦ (x ↦ ∫ y in S, f(x, y) ∂ν)`.
-/


open ENNReal MeasureTheory Measure

namespace MeasureTheory

variable {p : ℝ≥0∞} {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  (S : Set (α × β)) (μ : Measure α) (ν : Measure β) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The essential supremum (along the first variable) of the `ν`-measure of the second-variable
fibres `{y | (x, y) ∈ S}` of a set `S`. -/
noncomputable def essSupSnd : ℝ≥0∞ := essSup (fun x ↦ ν {y | (x, y) ∈ S}) μ

/-- `S` has essentially bounded second-variable fibres: `essSupSnd S μ ν` is finite. -/
def EssFiniteSnd : Prop := essSupSnd S μ ν ≠ ⊤

variable {S μ ν}

/-- The essential supremum of the second-variable fibre measure is itself an essential upper
bound for that measure. -/
theorem ae_measure_le_essSupSnd : ∀ᵐ x ∂μ, ν {y | (x, y) ∈ S} ≤ essSupSnd S μ ν := ae_le_essSup

/-- Hölder bound on a single fibre: for `g` vanishing off a measurable set `T` and `1 ≤ r`, the
`r`-th power of `∫ g` is at most `ν T ^ (r - 1)` times `∫⁻ ‖g‖ₑ ^ r`. -/
private theorem enorm_integral_rpow_le_of_eqOn_zero {r : ℝ} (hr0 : 0 < r) (hr1 : 1 ≤ r)
    {T : Set β} (hT : MeasurableSet T) {g : β → E} (hg : AEStronglyMeasurable g ν)
    (hgT : ∀ y ∉ T, g y = 0) :
    ‖∫ y, g y ∂ν‖ₑ ^ r ≤ ν T ^ (r - 1) * ∫⁻ y, ‖g y‖ₑ ^ r ∂ν := by
  have hLHS (y : β) : (‖g y‖ₑ ^ r) ^ (1 / r) *
      (T.indicator (1 : β → ℝ≥0∞) y) ^ (1 - 1 / r) = ‖g y‖ₑ := by
    by_cases hy : y ∈ T
    · rw [Set.indicator_of_mem hy, Pi.one_apply, ENNReal.one_rpow, mul_one, ← ENNReal.rpow_mul,
        one_div, mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one]
    · rw [hgT y hy, enorm_zero, ENNReal.zero_rpow_of_pos hr0,
        ENNReal.zero_rpow_of_pos (div_pos one_pos hr0), zero_mul]
  have h2 : ∫⁻ y, ‖g y‖ₑ ∂ν ≤ (∫⁻ y, ‖g y‖ₑ ^ r ∂ν) ^ (1 / r) * ν T ^ (1 - 1 / r) :=
    calc ∫⁻ y, ‖g y‖ₑ ∂ν
        = ∫⁻ y, (‖g y‖ₑ ^ r) ^ (1 / r) *
            (T.indicator (1 : β → ℝ≥0∞) y) ^ (1 - 1 / r) ∂ν := (lintegral_congr hLHS).symm
      _ ≤ (∫⁻ y, ‖g y‖ₑ ^ r ∂ν) ^ (1 / r) * (∫⁻ y, T.indicator (1 : β → ℝ≥0∞) y ∂ν) ^ (1 - 1 / r) :=
          lintegral_mul_norm_pow_le (hg.enorm.pow_const r)
            (measurable_const.indicator hT).aemeasurable (div_pos one_pos hr0).le
            (sub_nonneg.mpr ((div_le_one hr0).mpr hr1)) (by norm_num)
      _ = (∫⁻ y, ‖g y‖ₑ ^ r ∂ν) ^ (1 / r) * ν T ^ (1 - 1 / r) := by
          rw [lintegral_indicator_one hT]
  have hexp2 : 1 / r * r = 1 := by rw [one_div, inv_mul_cancel₀ hr0.ne']
  have hexp : (1 - 1 / r) * r = r - 1 := by rw [sub_mul, one_mul, one_div, inv_mul_cancel₀ hr0.ne']
  calc ‖∫ y, g y ∂ν‖ₑ ^ r
      ≤ ((∫⁻ y, ‖g y‖ₑ ^ r ∂ν) ^ (1 / r) * ν T ^ (1 - 1 / r)) ^ r :=
        ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm _).trans h2) hr0.le
    _ = (∫⁻ y, ‖g y‖ₑ ^ r ∂ν) * ν T ^ (r - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          hexp2, hexp, ENNReal.rpow_one]
    _ = ν T ^ (r - 1) * ∫⁻ y, ‖g y‖ₑ ^ r ∂ν := mul_comm _ _

/-- Quantitative bound underlying `memLp_integral_left`: partial integration along the second
variable maps `Lᵖ` into `Lᵖ` with operator norm at most `(essSupSnd S) ^ q`. -/
theorem eLpNorm_integral_left_le [SFinite ν] (q : ℝ≥0∞) [p.HolderConjugate q]
    (hMS : MeasurableSet S) (hS : EssFiniteSnd S μ ν)
    {f : α × β → E} (hf : MemLp (S.indicator f) p (μ.prod ν)) :
    eLpNorm (fun x ↦ ∫ y, S.indicator f (x, y) ∂ν) p μ ≤
      essSupSnd S μ ν ^ q⁻¹.toReal * eLpNorm (S.indicator f) p (μ.prod ν) := by
  set F := S.indicator f with hFdef
  have hub := ae_measure_le_essSupSnd (μ := μ) (ν := ν) (S := S)
  have hp : 1 ≤ p := HolderConjugate.one_le p q
  cases p with
  | top =>
    obtain rfl : q = 1 := (HolderConjugate.eq_top_iff_eq_one _ q).mp rfl
    rw [inv_one, toReal_one, rpow_one]
    simp only [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm]
    have haeC : ∀ᵐ z ∂(μ.prod ν), ‖F z‖ₑ ≤ essSup (fun z ↦ ‖F z‖ₑ) (μ.prod ν) :=
      ENNReal.ae_le_essSup _
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hub, ae_ae_of_ae_prod haeC] with x hxub hxae
    have hSx : MeasurableSet {y | (x, y) ∈ S} := hMS.preimage measurable_prodMk_left
    calc ‖∫ y, F (x, y) ∂ν‖ₑ
        ≤ ∫⁻ y, ‖F (x, y)‖ₑ ∂ν := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y, {y | (x, y) ∈ S}.indicator
              (fun _ ↦ essSup (fun z ↦ ‖F z‖ₑ) (μ.prod ν)) y ∂ν := by
            apply lintegral_mono_ae
            filter_upwards [hxae] with y hy
            by_cases hymem : (x, y) ∈ S <;> aesop
      _ = essSup (fun z ↦ ‖F z‖ₑ) (μ.prod ν) * ν {y | (x, y) ∈ S} := by
            rw [lintegral_indicator hSx, setLIntegral_const]
      _ ≤ essSupSnd S μ ν * essSup (fun z ↦ ‖F z‖ₑ) (μ.prod ν) :=
            (mul_le_mul_right hxub _).trans (le_of_eq (mul_comm _ _))
  | coe p =>
    have hp0 : (p : ℝ≥0∞) ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    have hptop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    have hr1 : 1 ≤ (p : ℝ≥0∞).toReal := by simpa using ENNReal.toReal_mono hptop hp
    have hr0 : 0 < (p : ℝ≥0∞).toReal := by positivity
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop]
    set r := (p : ℝ≥0∞).toReal with hrdef
    rw [show (q : ℝ≥0∞)⁻¹.toReal = 1 - 1 / r by
      rw [hrdef, ← HolderConjugate.one_sub_inv (p : ℝ≥0∞) q,
        ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr hp) one_ne_top,
        ENNReal.toReal_inv, ENNReal.toReal_one, one_div]]
    have hpt : ∀ᵐ x ∂μ, ‖∫ y, F (x, y) ∂ν‖ₑ ^ r ≤
        essSupSnd S μ ν ^ (r - 1) * ∫⁻ y, ‖F (x, y)‖ₑ ^ r ∂ν := by
      filter_upwards [hub, hf.1.prodMk_left] with x hxub hxmeas
      refine (enorm_integral_rpow_le_of_eqOn_zero (T := {y | (x, y) ∈ S}) hr0 hr1
        (hMS.preimage measurable_prodMk_left) hxmeas
        fun y hy ↦ Set.indicator_of_notMem (s := S) (a := (x, y)) hy f).trans ?_
      gcongr
    have hbound : ∫⁻ x, ‖∫ y, F (x, y) ∂ν‖ₑ ^ r ∂μ ≤
        essSupSnd S μ ν ^ (r - 1) * ∫⁻ z, ‖F z‖ₑ ^ r ∂(μ.prod ν) :=
      calc ∫⁻ x, ‖∫ y, F (x, y) ∂ν‖ₑ ^ r ∂μ
          ≤ ∫⁻ x, essSupSnd S μ ν ^ (r - 1) * ∫⁻ y, ‖F (x, y)‖ₑ ^ r ∂ν ∂μ := lintegral_mono_ae hpt
        _ = essSupSnd S μ ν ^ (r - 1) * ∫⁻ x, ∫⁻ y, ‖F (x, y)‖ₑ ^ r ∂ν ∂μ :=
            lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg (by positivity) hS).ne
        _ = essSupSnd S μ ν ^ (r - 1) * ∫⁻ z, ‖F z‖ₑ ^ r ∂(μ.prod ν) := by
            rw [← lintegral_prod _ (hf.1.enorm.pow_const r)]
    calc (∫⁻ x, ‖∫ y, F (x, y) ∂ν‖ₑ ^ r ∂μ) ^ (1 / r)
        ≤ (essSupSnd S μ ν ^ (r - 1) * ∫⁻ z, ‖F z‖ₑ ^ r ∂(μ.prod ν)) ^ (1 / r) :=
          ENNReal.rpow_le_rpow hbound (le_of_lt (div_pos one_pos hr0))
      _ = essSupSnd S μ ν ^ (1 - 1 / r) * (∫⁻ z, ‖F z‖ₑ ^ r ∂(μ.prod ν)) ^ (1 / r) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (div_pos one_pos hr0).le, ← ENNReal.rpow_mul,
            mul_one_div, sub_div, div_self hr0.ne']

theorem memLp_integral_left [SFinite ν]
    (hMS : MeasurableSet S) (hS : EssFiniteSnd S μ ν) (hp : 1 ≤ p)
    {f : α × β → E} (hf : MemLp f p ((μ.prod ν).restrict S)) :
    MemLp (fun x ↦ ∫ y, S.indicator f (x, y) ∂ν) p μ := by
  have := Fact.mk hp
  rw [← MeasureTheory.memLp_indicator_iff_restrict hMS] at hf
  refine ⟨hf.1.integral_prod_right',
    (eLpNorm_integral_left_le p.conjExponent hMS hS hf).trans_lt ?_⟩
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hS) hf.2

omit [NormedSpace ℝ E] in
/-- Almost every second-variable fibre of an `Lᵖ` (`1 ≤ p`) function on a product measure is
itself `Lᵖ`. -/
theorem memLp_prodMk_left [SFinite ν] (hp : 1 ≤ p) {F : α × β → E}
    (hF : MemLp F p (μ.prod ν)) : ∀ᵐ x ∂μ, MemLp (fun y ↦ F (x, y)) p ν := by
  cases p with
  | top =>
    have haeC : ∀ᵐ z ∂(μ.prod ν), ‖F z‖ₑ ≤ essSup (fun z ↦ ‖F z‖ₑ) (μ.prod ν) :=
      ENNReal.ae_le_essSup _
    have hC : essSup (fun z ↦ ‖F z‖ₑ) (μ.prod ν) < ⊤ := by exact_mod_cast hF.2
    filter_upwards [hF.1.prodMk_left, ae_ae_of_ae_prod haeC] with x hxm hxae
    refine ⟨hxm, ?_⟩
    rw [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm]
    exact (essSup_le_of_ae_le _ hxae).trans_lt hC
  | coe p =>
    have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hptop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    have hfin : ∫⁻ x, ∫⁻ y, ‖F (x, y)‖ₑ ^ (p : ℝ≥0∞).toReal ∂ν ∂μ < ⊤ := by
      rw [← lintegral_prod _ (hF.1.enorm.pow_const _)]
      exact lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hptop hF.2
    filter_upwards [hF.1.prodMk_left,
      ae_lt_top' (hF.1.enorm.pow_const _).lintegral_prod_right' hfin.ne] with x hxm hxfin
    exact ⟨hxm, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hptop).mpr hxfin⟩

omit [NormedSpace ℝ E] in
/-- For a set with essentially bounded fibres, the fibres of an `Lᵖ` (`1 ≤ p`) function are
integrable along the second variable. -/
theorem integrable_indicator_prodMk_left [SFinite ν] (hS : EssFiniteSnd S μ ν) (hp : 1 ≤ p)
    {f : α × β → E} (hf : MemLp (S.indicator f) p (μ.prod ν)) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ S.indicator f (x, y)) ν := by
  filter_upwards [memLp_prodMk_left hp hf, ae_measure_le_essSupSnd (μ := μ) (ν := ν) (S := S)]
    with x hxfib hxub
  rw [← memLp_one_iff_integrable]
  refine hxfib.mono_exponent_of_measure_support_ne_top (s := {y | (x, y) ∈ S})
    (fun y hy ↦ ?_) (hxub.trans_lt (lt_top_iff_ne_top.mpr hS)).ne hp
  aesop

/-- Partial integration along the second variable, as a linear map on `Lᵖ` for a set with
essentially bounded fibres (`1 ≤ p`). -/
noncomputable def Lp.integralLeftₗ [SFinite ν] [Fact (1 ≤ p)]
    (hMS : MeasurableSet S) (hS : EssFiniteSnd S μ ν) :
    Lp E p ((μ.prod ν).restrict S) →ₗ[ℝ] Lp E p μ where
  toFun f := MemLp.toLp _ (memLp_integral_left hMS hS Fact.out (Lp.memLp f))
  map_add' f g := Lp.ext <| by
    have hp : 1 ≤ p := Fact.out
    have hfg : ∀ᵐ z ∂(μ.prod ν),
        S.indicator (⇑(f + g)) z = S.indicator (⇑f) z + S.indicator (⇑g) z := by
      filter_upwards [(ae_eq_restrict_iff_indicator_ae_eq hMS).mp (Lp.coeFn_add f g)] with z hz
      rw [hz]
      by_cases hzS : z ∈ S
      · simp [Set.indicator_of_mem hzS]
      · simp [Set.indicator_of_notMem hzS]
    filter_upwards [MemLp.coeFn_toLp (memLp_integral_left hMS hS hp (Lp.memLp (f + g))),
      Lp.coeFn_add (MemLp.toLp _ (memLp_integral_left hMS hS hp (Lp.memLp f)))
        (MemLp.toLp _ (memLp_integral_left hMS hS hp (Lp.memLp g))),
      MemLp.coeFn_toLp (memLp_integral_left hMS hS hp (Lp.memLp f)),
      MemLp.coeFn_toLp (memLp_integral_left hMS hS hp (Lp.memLp g)),
      ae_ae_of_ae_prod hfg,
      integrable_indicator_prodMk_left hS hp ((memLp_indicator_iff_restrict hMS).mpr (Lp.memLp f)),
      integrable_indicator_prodMk_left hS hp ((memLp_indicator_iff_restrict hMS).mpr (Lp.memLp g))]
      with x h1 h2 h3 h4 hz hIf hIg
    rw [h1, h2, Pi.add_apply, h3, h4, integral_congr_ae hz, integral_add hIf hIg]
  map_smul' c f := Lp.ext <| by
    have hp : 1 ≤ p := Fact.out
    have hcf : ∀ᵐ z ∂(μ.prod ν), S.indicator (⇑(c • f)) z = c • S.indicator (⇑f) z := by
      filter_upwards [(ae_eq_restrict_iff_indicator_ae_eq hMS).mp (Lp.coeFn_smul c f)] with z hz
      rw [hz]
      by_cases hzS : z ∈ S
      · simp [Set.indicator_of_mem hzS]
      · simp [Set.indicator_of_notMem hzS]
    filter_upwards [MemLp.coeFn_toLp (memLp_integral_left hMS hS hp (Lp.memLp (c • f))),
      Lp.coeFn_smul c (MemLp.toLp _ (memLp_integral_left hMS hS hp (Lp.memLp f))),
      MemLp.coeFn_toLp (memLp_integral_left hMS hS hp (Lp.memLp f)),
      ae_ae_of_ae_prod hcf]
      with x h1 h2 h3 hz
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, integral_congr_ae hz, integral_smul]

theorem Lp.norm_integralLeftₗ_le [SFinite ν] [Fact (1 ≤ p)] (q : ℝ≥0∞) [p.HolderConjugate q]
    {hMS : MeasurableSet S} {hS : EssFiniteSnd S μ ν} {f : Lp E p ((μ.prod ν).restrict S)} :
    ‖Lp.integralLeftₗ hMS hS f‖ ≤ (essSupSnd S μ ν ^ q⁻¹.toReal).toReal * ‖f‖ := by
  have hp : 1 ≤ p := Fact.out
  have hFmem := (memLp_indicator_iff_restrict hMS).mpr (Lp.memLp f)
  have hRHS : essSupSnd S μ ν ^ q⁻¹.toReal * eLpNorm (S.indicator f) p (μ.prod ν) ≠ ⊤ :=
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hS) hFmem.2).ne
  change ‖MemLp.toLp _ (memLp_integral_left hMS hS hp (Lp.memLp f))‖ ≤
    (essSupSnd S μ ν ^ q⁻¹.toReal).toReal * ‖f‖
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_integral_left hMS hS hp (Lp.memLp f))),
    ← eLpNorm_indicator_eq_eLpNorm_restrict hMS, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hRHS (eLpNorm_integral_left_le q hMS hS hFmem)

/-- Partial integration along the second variable, as a continuous linear map on `Lᵖ` for a set
with essentially bounded fibres (`1 ≤ p`); its operator norm is at most
`(essSupSnd S) ^ (1 - 1/p)`. -/
noncomputable def Lp.integralLeftCLM [SFinite ν] [Fact (1 ≤ p)]
    (hMS : MeasurableSet S) (hS : EssFiniteSnd S μ ν) :
    Lp E p ((μ.prod ν).restrict S) →L[ℝ] Lp E p μ :=
  (Lp.integralLeftₗ hMS hS).mkContinuous (essSupSnd S μ ν ^ p.conjExponent⁻¹.toReal).toReal fun _ ↦
    norm_integralLeftₗ_le _

theorem Lp.norm_integralLeftCLM_le [SFinite ν] [Fact (1 ≤ p)] (q : ℝ≥0∞) [p.HolderConjugate q]
    {hMS : MeasurableSet S} {hS : EssFiniteSnd S μ ν} {f : Lp E p ((μ.prod ν).restrict S)} :
    ‖Lp.integralLeftCLM hMS hS f‖ ≤ (essSupSnd S μ ν ^ q⁻¹.toReal).toReal * ‖f‖ :=
  norm_integralLeftₗ_le (hMS := hMS) (hS := hS) q

end MeasureTheory
end

/- PrimeGapsTheory.Analysis.Tonelli.LpEuclidean -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/







/-!
# Tonelli operators on Lᵖ(ℝⁿ)

For an index `m : Fin k` and a set `S ⊆ ℝ^(n-1) × ℝ` with essentially finite fibres, we define
`Lᵖ(ℝ^n restricted to the S-region) → Lᵖ(ℝ^(n-1))` given by `f ↦ (x ↦ ∫ f dxₘ)`.
This is a continuous linear operator, called `MeasureTheory.Lp.integralVarCLM`.
-/


open Fin
open ENNReal MeasureTheory Measure EuclideanSpace

local notation "ES(" 𝕜:65 ", " k:65 ")" => EuclideanSpace 𝕜 (Fin k)

-- belongs to mathlib
theorem EuclideanSpace.volume_ball_fin_one (x : ES(ℝ, 1)) (r : ℝ) :
    volume (Metric.ball x r) = 2 * .ofReal r := by
  rw [mul_comm]
  norm_num [InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp) x]

-- belongs to mathlib
theorem EuclideanSpace.volume_closedBall_fin_one (x : ES(ℝ, 1)) (r : ℝ) :
    volume (Metric.closedBall x r) = 2 * .ofReal r := by
  rw [addHaar_closedBall_eq_addHaar_ball, volume_ball_fin_one x r]

namespace MeasureTheory

variable {p : ℝ≥0∞} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinate isomorphism carries the restriction to the image of `S` back to the
restriction to `S`. -/
theorem measurePreserving_symm_finIsolateEquivProd_restrict {k : ℕ} (m : Fin k)
    {S : Set ES(ℝ, k)} (hMS : MeasurableSet S) :
    MeasurePreserving (finIsolateEquivProd ℝ m).symm
      (volume.restrict (finIsolateEquivProd ℝ m '' S)) (volume.restrict S) := by
  rw [(finIsolateEquivProd ℝ m).image_eq_preimage_symm]
  exact (measurePreserving_symm_finIsolateEquivProd m).restrict_preimage hMS

/-- The image of a measurable set under the coordinate isomorphism is measurable. -/
theorem measurableSet_image_finIsolateEquivProd {k : ℕ} (m : Fin k) {S : Set ES(ℝ, k)}
    (hMS : MeasurableSet S) : MeasurableSet (finIsolateEquivProd ℝ m '' S) :=
  (finIsolateEquivProd ℝ m).toHomeomorph.measurableEmbedding.measurableSet_image.mpr hMS

/-- Integration along the chosen variable `m`, as a continuous linear map on the part of
`Lᵖ(ℝ^k)` supported on a set `S` whose image under the coordinate isomorphism has essentially
finite fibres. -/
noncomputable def Lp.integralVarCLM [Fact (1 ≤ p)] {k : ℕ} (m : Fin k)
    {S : Set ES(ℝ, k)} (hMS : MeasurableSet S)
    (hS : EssFiniteSnd (finIsolateEquivProd ℝ m '' S) volume volume) :
    Lp E p (volume.restrict S) →L[ℝ] Lp E p (volume (α := ES(ℝ, k - 1))) :=
  integralLeftCLM (measurableSet_image_finIsolateEquivProd m hMS) hS ∘L
    (compMeasurePreservingₗᵢ _ _
      (measurePreserving_symm_finIsolateEquivProd_restrict m hMS)).toContinuousLinearMap

theorem Lp.norm_integralVarCLM_le [Fact (1 ≤ p)] (q : ℝ≥0∞) [p.HolderConjugate q]
    {k : ℕ} {m : Fin k} {S : Set ES(ℝ, k)} {hMS : MeasurableSet S}
    {hS : EssFiniteSnd (finIsolateEquivProd ℝ m '' S) volume volume}
    {f : Lp E p (volume.restrict S)} :
    ‖Lp.integralVarCLM m hMS hS f‖ ≤
      (essSupSnd (finIsolateEquivProd ℝ m '' S) volume volume ^ q⁻¹.toReal).toReal * ‖f‖ := by
  have h := Lp.norm_integralLeftCLM_le (E := E) q
    (hMS := measurableSet_image_finIsolateEquivProd m hMS) (hS := hS)
    (f := (compMeasurePreservingₗᵢ ℝ _
      (measurePreserving_symm_finIsolateEquivProd_restrict m hMS)).toContinuousLinearMap f)
  aesop

theorem essSupSnd_le_of_subset_closedBall
    {k : ℕ} {S : Set ES(ℝ, k)} {r : ℝ} (hr : S ⊆ Metric.closedBall 0 r)
    {m : Fin k} : essSupSnd (finIsolateEquivProd ℝ m '' S) volume volume ≤ 2 * .ofReal r := by
  refine essSup_le_of_ae_le _ <| ae_of_all _ fun x ↦ ?_
  dsimp only
  rw [← volume_closedBall_fin_one 0]
  refine measure_mono fun y hy ↦ ?_
  obtain ⟨z, hzS, hz⟩ := hy
  have hzball := hr hzS
  rw [Metric.mem_closedBall, dist_zero_right] at hzball ⊢
  have hyz : y 0 = z m := by
    simpa [finIsolateEquivProd, sumEquivProd, finIsolateEquivSum] using
      (congrArg (fun q : ES(ℝ, k - 1) × ES(ℝ, 1) ↦ q.2 0) hz).symm
  calc ‖y‖
      = ‖y 0‖ := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
        exact Real.sqrt_sq_eq_abs _
    _ = ‖z m‖ := by rw [hyz]
    _ ≤ ‖z‖ := PiLp.norm_apply_le z m
    _ ≤ r := hzball

theorem EssFiniteSnd.of_isBounded
    {k : ℕ} {S : Set ES(ℝ, k)} (hS : Bornology.IsBounded S)
    {m : Fin k} : EssFiniteSnd (finIsolateEquivProd ℝ m '' S) volume volume := by
  obtain ⟨_, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hS
  exact ((essSupSnd_le_of_subset_closedBall hr).trans_lt (mul_lt_top ofNat_lt_top ofReal_lt_top)).ne

theorem EssFiniteSnd.of_bounded
    {k : ℕ} {S : Set ES(ℝ, k)} {M : ℝ} (hS : ∀ x ∈ S, ‖x‖ ≤ M)
    {m : Fin k} : EssFiniteSnd (finIsolateEquivProd ℝ m '' S) volume volume :=
  .of_isBounded <| isBounded_iff_forall_norm_le.mpr ⟨_, hS⟩

theorem EssFiniteSnd.of_isCompact
    {k : ℕ} {S : Set ES(ℝ, k)} (hS : IsCompact S)
    {m : Fin k} : EssFiniteSnd (finIsolateEquivProd ℝ m '' S) volume volume :=
  .of_isBounded hS.isBounded

end MeasureTheory
end

/- PrimeGapsTheory.Analysis.IntegralOperators -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/







/-!
# The variational constants `M_k` and `M_{k, ε}`

This file builds the continuous bilinear and quadratic forms obtained by integrating an `L²`
function on a simplex along one coordinate and pairing the resulting marginals, and defines the
variational constants `M_k` and `M_{k, ε}` as suprema of their normalized sums.

## Main definitions

* `EuclideanSpace.tonelliBilinCLM`: the bilinear form `(f, g) ↦ ⟪∫ f dxₘ, ∫ g dxₘ⟫` on `L²(S)`.
* `PrimeGaps.J` and `PrimeGaps.JEps`: the quadratic marginals on the standard simplex `𝓡 k` and
  on the enlarged simplex `𝓡(k, 1 + ε)`.
* `PrimeGaps.M` and `PrimeGaps.MEps`: the associated variational constants.
* `PrimeGaps.r`: the lower bound `r_k = ⌈θ * M_k / 2⌉` on the number of primes targeted.

## Implementation notes

`def_M_k` takes its supremum over `L²(𝓡 k)` directly; `PrimeGaps.M` below realizes it.
-/




open ENNReal MeasureTheory Measure EuclideanSpace Finset

local notation "ES(" 𝕜:65 ", " k:65 ")" => EuclideanSpace 𝕜 (Fin k)

-- belongs to mathlib
theorem MeasureTheory.norm_LpToLpRestrictCLM_le
    {X F : Type*} [MeasurableSpace X] {𝕜 : Type} [NormedRing 𝕜] [NormedAddCommGroup F] [Module 𝕜 F]
    [IsBoundedSMul 𝕜 F] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : Set X} {f : Lp F p μ} :
    ‖LpToLpRestrictCLM X F 𝕜 μ p s f‖ ≤ ‖f‖ := norm_Lp_toLp_restrict_le _ _

/-- The continuous bilinear form `(f, g) ↦ ⟪∫ f dxₘ, ∫ g dxₘ⟫` on `L²(S)`, obtained by
integrating along variable `m` and pairing via the inner product. -/
noncomputable def EuclideanSpace.tonelliBilinCLM {k : ℕ} (m : Fin k) {S : Set ES(ℝ, k)}
    (hMS : MeasurableSet S) (hS : EssFiniteSnd (finIsolateEquivProd ℝ m '' S) volume volume) :
    Lp ℝ 2 (volume.restrict S) →L[ℝ] Lp ℝ 2 (volume.restrict S) →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (Lp.integralVarCLM m hMS hS) (Lp.integralVarCLM m hMS hS)

namespace PrimeGaps

open scoped Pointwise

/-- The continuous bilinear form obtained by pairing the `m`-coordinate marginals on
`𝓡(k - 1, 1 - ε)` of two functions on `𝓡(k, 1 + ε)`. -/

noncomputable def JEpsBilinCLM {k : ℕ} (ε : ℝ) (m : Fin k) :
    Lp ℝ 2 (volume.restrict (𝓡(k, 1 + ε))) →L[ℝ] Lp ℝ 2 (volume.restrict (𝓡(k, 1 + ε))) →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp
    ((LpToLpRestrictCLM _ _ _ _ _ 𝓡(k - 1, 1 - ε)).comp (Lp.integralVarCLM m
      isClosed_scaledStdSimplex.measurableSet (.of_isCompact isCompact_scaledStdSimplex)))
    ((LpToLpRestrictCLM _ _ _ _ _ 𝓡(k - 1, 1 - ε)).comp (Lp.integralVarCLM m
      isClosed_scaledStdSimplex.measurableSet (.of_isCompact isCompact_scaledStdSimplex)))

/-- The quadratic form associated to `JEpsBilinCLM ε m`. -/

noncomputable def JEps {k : ℕ} (ε : ℝ) (m : Fin k) :
    QuadraticForm ℝ (Lp ℝ 2 (volume.restrict (𝓡(k, 1 + ε)))) :=
  (JEpsBilinCLM ε m).toBilinForm.toQuadraticMap

theorem JEps_coe {k : ℕ} {ε : ℝ} (m : Fin k) : ⇑(JEps ε m) = (fun f ↦ JEpsBilinCLM ε m f f) := rfl

theorem JEps_apply {k : ℕ} {ε : ℝ} (m : Fin k) (f : Lp ℝ 2 (volume.restrict (𝓡(k, 1 + ε)))) :
    JEps ε m f = JEpsBilinCLM ε m f f := rfl

@[fun_prop]
theorem continuous_JEps {k : ℕ} {ε : ℝ} (m : Fin k) : Continuous (JEps ε m) := by
  rw [JEps_coe]
  fun_prop

/-- The continuous bilinear form obtained by pairing the `m`-coordinate marginals of two
functions on the standard simplex. -/

noncomputable def JBilinCLM {k : ℕ} (m : Fin k) :
    Lp ℝ 2 (volume.restrict (𝓡 k)) →L[ℝ] Lp ℝ 2 (volume.restrict (𝓡 k)) →L[ℝ] ℝ :=
  tonelliBilinCLM m isClosed_scaledStdSimplex.measurableSet <|
    .of_isCompact isCompact_scaledStdSimplex

/-- The quadratic form associated to `JBilinCLM m`. -/

noncomputable def J {k : ℕ} (m : Fin k) : QuadraticForm ℝ (Lp ℝ 2 (volume.restrict (𝓡 k))) :=
  (JBilinCLM m).toBilinForm.toQuadraticMap

theorem J_coe {k : ℕ} (m : Fin k) : ⇑(J m) = (fun f ↦ JBilinCLM m f f) := rfl

theorem J_apply {k : ℕ} (m : Fin k) (f : Lp ℝ 2 (volume.restrict (𝓡 k))) :
    J m f = JBilinCLM m f f := rfl

@[fun_prop]
theorem continuous_J {k : ℕ} (m : Fin k) : Continuous (J m) := by
  rw [J_coe]
  fun_prop

/-- The supremum of the sum of the quadratic marginals `J m f`, normalized by `‖f‖ ^ 2`. -/

noncomputable def M (k : ℕ) : ℝ := ⨆ f, (∑ m : Fin k, J m f) / ‖f‖ ^ 2

/-- The enlarged-simplex variational constant `M_{k,ε}`: the supremum of the sum of the
quadratic marginals restricted to `𝓡(k - 1, 1 - ε)`, divided by the squared `L²` norm on
the enlarged simplex `𝓡(k, 1 + ε)`. -/
noncomputable def MEps (k : ℕ) (ε : ℝ) : ℝ := ⨆ f, (∑ m : Fin k, JEps ε m f) / ‖f‖ ^ 2

/-- The lower bound `r_k := ⌈θ M_k / 2⌉`: the number of primes targeted among `n + h_i`,
given a level of distribution `θ` and the functional `M_k` of `Definition def_M_k`. -/

noncomputable def r (θ : ℝ) (k : ℕ) : ℕ := ⌈θ * M k / 2⌉₊

theorem JEps_nonneg {k : ℕ} {ε : ℝ} {m : Fin k} {f : Lp ℝ 2 (volume.restrict (𝓡(k, 1 + ε)))} :
    0 ≤ JEps ε m f := by simp [JEps_apply, JEpsBilinCLM]

theorem JEps_le {k : ℕ} {ε : ℝ} {m : Fin k} {f : Lp ℝ 2 (volume.restrict (𝓡(k, 1 + ε)))} :
    JEps ε m f ≤ 2 * max 0 (1 + ε) * ‖f‖ ^ 2 := by
  simp only [JEps_apply, JEpsBilinCLM, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, coe_innerSL_apply, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_real_eq_id, id_eq]
  grw [norm_LpToLpRestrictCLM_le, Lp.norm_integralVarCLM_le 2, ← ENNReal.toReal_rpow,
    essSupSnd_le_of_subset_closedBall scaledStdSimplex_subset_closedBall]
  · rw [mul_pow]
    simp [← Real.rpow_mul_natCast, toReal_ofReal', max_comm]
  · exact (mul_lt_top ofNat_lt_top ofReal_lt_top).ne

theorem J_nonneg {k : ℕ} {m : Fin k} {f : Lp ℝ 2 (volume.restrict (𝓡 k))} :
    0 ≤ J m f := by simp [J_apply, JBilinCLM, tonelliBilinCLM]

theorem J_le {k : ℕ} {m : Fin k} {f : Lp ℝ 2 (volume.restrict (𝓡 k))} : J m f ≤ 2 * ‖f‖ ^ 2 := by
  simp only [J_apply, JBilinCLM, tonelliBilinCLM, ContinuousLinearMap.bilinearComp_apply,
    coe_innerSL_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_real_eq_id, id_eq]
  grw [Lp.norm_integralVarCLM_le 2,
    essSupSnd_le_of_subset_closedBall scaledStdSimplex_subset_closedBall]
  · rw [mul_pow, ← toReal_rpow, ← Real.rpow_mul_natCast (by positivity)]
    simp
  · simp

theorem M_bounded_two_mul {k : ℕ} {f : Lp ℝ 2 (volume.restrict (𝓡 k))} :
    (∑ m : Fin k, J m f) / ‖f‖ ^ 2 ≤ 2 * k := by
  grw [J_le]
  by_cases! hf : ‖f‖ = 0
  · simp [hf]
  simp [← mul_assoc, hf, mul_comm]

theorem M_bounded {k : ℕ} : BddAbove (Set.range fun f ↦ (∑ m : Fin k, J m f) / ‖f‖ ^ 2) :=
  ⟨2 * k, Set.forall_mem_range.2 fun _ ↦ M_bounded_two_mul⟩

theorem M_ge {k : ℕ} {f : Lp ℝ 2 (volume.restrict (𝓡 k))} : (∑ m, J m f) / ‖f‖ ^ 2 ≤ M k :=
  le_ciSup M_bounded f

theorem M_nonneg {k : ℕ} : 0 ≤ M k := by simpa using M_ge (f := 0)

/-- The real asymptotic is `M k = log k + O(1)` as `k → ∞`. -/
theorem M_le_two_mul {k : ℕ} : M k ≤ 2 * k := ciSup_le fun _ ↦ M_bounded_two_mul

theorem MEps_bounded_explicit {k : ℕ} {ε : ℝ} {f : Lp ℝ 2 (volume.restrict (𝓡(k, 1 + ε)))} :
    (∑ m : Fin k, JEps ε m f) / ‖f‖ ^ 2 ≤ 2 * max 0 (1 + ε) * k := by
  grw [JEps_le]
  by_cases! hf : ‖f‖ = 0
  · simpa [hf] using by positivity
  simp [← mul_assoc, hf, mul_comm]

theorem MEps_bounded {k : ℕ} {ε : ℝ} :
    BddAbove (Set.range fun f ↦ (∑ m : Fin k, JEps ε m f) / ‖f‖ ^ 2) :=
  ⟨2 * max 0 (1 + ε) * k, Set.forall_mem_range.2 fun _ ↦ MEps_bounded_explicit⟩

theorem MEps_ge {k : ℕ} {ε : ℝ} {f : Lp ℝ 2 (volume.restrict (𝓡(k, 1 + ε)))} :
    (∑ m : Fin k, JEps ε m f) / ‖f‖ ^ 2 ≤ MEps k ε :=
  le_ciSup MEps_bounded f

theorem MEps_nonneg {k : ℕ} {ε : ℝ} : 0 ≤ MEps k ε := by simpa using MEps_ge (f := 0)

theorem MEps_le {k : ℕ} {ε : ℝ} : MEps k ε ≤ 2 * max 0 (1 + ε) * k :=
  ciSup_le fun _ ↦ MEps_bounded_explicit

end PrimeGaps
end

/- PrimeGapsTheory.Gap246.Sieve.Certificate.Abstract -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Epsilon-enlarged certificates

A certificate for `4 < M_{k, ε}` in the form of an `L²` function on the enlarged simplex
`𝓡(k, 1 + ε)` whose Rayleigh quotient exceeds `4`.

## Main definitions

* `PrimeGaps.EpsCertificate`: a non-explicit witness for `4 < M_{k, ε}`.

## Main results

* `PrimeGaps.EpsCertificate.four_lt_MEps`: a certificate gives `4 < M_{k, ε}`.
-/


open MeasureTheory

namespace PrimeGaps

/-- A non-explicit certificate for `4 < M_{k, ε}`. -/
structure EpsCertificate (k : ℕ) (ε : ℝ) where
  /-- The `L^2` function. -/
  F : Lp ℝ 2 (volume.restrict 𝓡(k, 1 + ε))
  /-- The certificate: `4 * ‖F‖ ^ 2 < ∑ m, JEps ε m F`. -/
  cert : 4 * ‖F‖ ^ 2 < ∑ m, JEps ε m F

theorem EpsCertificate.four_lt_MEps {k : ℕ} {ε : ℝ} (ct : EpsCertificate k ε) : 4 < MEps k ε := by
  grw [← MEps_ge (f := ct.F)]
  have hf : ‖ct.F‖ ≠ 0 := fun hf ↦ by
    simpa [norm_eq_zero.mp hf] using ct.cert
  exact (lt_div_iff₀ (by positivity)).mpr ct.cert

end PrimeGaps
end

/- PrimeGapsTheory.Gap246.Variational.EnlargedSimplex -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/



/-!
# The ε-enlarged and ε-shrunken simplices

This file introduces the geometric objects of the ε-enlarged-simplex variational
problem built over the Maynard-600 development.  Everything is stated
parametric in `(k, ε)`; setting `ε = 0` recovers the 600 objects, which is both
the specification and a consistency check (`enlargedSimplex_zero`,
`shrunkenSlice_zero`).

* `enlargedSimplex k ε` — the enlarged region `𝒯_ε` (`def_enl`).
* `shrunkenSlice k ε` — the shrunken `(k-1)`-slice `𝒮_ε` (`def_shr`).
-/


open EuclideanSpace
open scoped PrimeGaps

namespace Gaps246

/-- **Recovery.** At `ε = 0` the enlarged simplex is `𝓡 k`. -/
theorem enlargedSimplex_zero (k : ℕ) : enlargedSimplex k 0 = 𝓡 k := by
  ext x
  simp [enlargedSimplex, EuclideanSpace.scaledStdSimplex]

/-- **Recovery.** At `ε = 0` the shrunken slice is `𝓡 (k-1)`. -/
theorem shrunkenSlice_zero (k : ℕ) : shrunkenSlice k 0 = 𝓡 (k - 1) := by
  ext x
  simp [shrunkenSlice, EuclideanSpace.scaledStdSimplex]

open scoped Pointwise

/-- For a positive scale, the corner region of that total mass is the homothetic image of the
standard simplex. -/
theorem smul_stdSimplex (n : ℕ) {c : ℝ} (hc : 0 < c) : c • 𝓡 n = 𝓡(n, c) := by
  ext y
  simp only [Set.mem_smul_set, EuclideanSpace.scaledStdSimplex, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg hc.le (hx0 i)
    · have hsum : ∑ i, (c • x) i = c * ∑ i, x i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.smul_apply, smul_eq_mul]
      rw [hsum]
      calc c * ∑ i, x i ≤ c * 1 := mul_le_mul_of_nonneg_left hx1 hc.le
        _ = c := mul_one _
  · rintro ⟨hy0, hy1⟩
    refine ⟨c⁻¹ • y, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · rw [PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_pos.mpr hc).le (hy0 i)
    · have hsum : ∑ i, (c⁻¹ • y) i = c⁻¹ * ∑ i, y i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.smul_apply, smul_eq_mul]
      rw [hsum]
      have hbound := mul_le_mul_of_nonneg_left hy1 (inv_pos.mpr hc).le
      rwa [inv_mul_cancel₀ (ne_of_gt hc)] at hbound
    · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hc), one_smul]

/-- A positive shrunken simplex is the scalar image of the standard simplex. -/
theorem shrunkenSlice_eq_smul (k : ℕ) (ε : ℝ) (hε1 : 0 < 1 - ε) :
    (1 - ε) • 𝓡 (k - 1) = shrunkenSlice k ε :=
  smul_stdSimplex (k - 1) hε1

/-- A shrunken simplex with positive scale is compact. -/
theorem isCompact_shrunkenSlice (k : ℕ) (ε : ℝ) (hε1 : 0 < 1 - ε) :
    IsCompact (shrunkenSlice k ε) := by
  rw [← shrunkenSlice_eq_smul k ε hε1]
  exact isCompact_scaledStdSimplex.smul (1 - ε)

/-- The enlarged simplex is the homothetic image `(1+ε) • 𝓡 k`. -/
theorem enlargedSimplex_eq_smul (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (1 + ε) • 𝓡 k = enlargedSimplex k ε :=
  smul_stdSimplex k (by linarith)

/-- The enlarged simplex is compact. -/
theorem isCompact_enlargedSimplex (k : ℕ) (ε : ℝ) : IsCompact (enlargedSimplex k ε) :=
  isCompact_scaledStdSimplex

/-- The enlarged simplex is closed. -/
theorem isClosed_enlargedSimplex (k : ℕ) (ε : ℝ) : IsClosed (enlargedSimplex k ε) :=
  isClosed_scaledStdSimplex

end Gaps246
end

/- PrimeGapsTheory.ForMathlib.Analysis.SpecialFunctions.Gamma.Beta -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Beta function -/


namespace Real

/-- The real Beta function. Notation is `Β(a, b)`, where note that `Β` is Greek capital beta,
input as `\GB`. -/

noncomputable def betaIntegral (a b : ℝ) : ℝ := ∫ t in 0..1, t ^ (a - 1) * (1 - t) ^ (b - 1)

@[inherit_doc] scoped[Real.beta] notation "Β(" a:max ", " b:max ")" => betaIntegral a b

open beta

@[simp] theorem ofReal_betaIntegral {a b : ℝ} : (Β(a, b) : ℂ) = (a : ℂ).betaIntegral b := by
  rw [betaIntegral, Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr_uIoo fun x hx ↦ ?_
  rw [Set.uIoo_of_lt one_pos] at hx
  simp [Complex.ofReal_cpow, show 0 ≤ x by grind, show 0 ≤ 1 - x by grind]

theorem betaIntegral_eq_Gamma_mul_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Β(a, b) = a.Gamma * b.Gamma / (a + b).Gamma := Complex.ofReal_injective <| by
  simp [Complex.betaIntegral_eq_Gamma_mul_div, ha, hb, ← Complex.Gamma_ofReal]

end Real

namespace Nat


theorem betaIntegral_eq_factorial_mul_div (a b : ℕ) :
    ∫ t in 0..1, t ^ a * (1 - t) ^ b = a ! * b ! / (a + b + 1)! := by
  convert Real.betaIntegral_eq_Gamma_mul_div (a := a + 1) (b := b + 1) (by positivity)
    (by positivity) <;>
  simp [Real.betaIntegral, ← Real.Gamma_nat_eq_factorial]
  grind

end Nat


end

/- PrimeGapsTheory.Variational.Integration.Beta -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/





/-!
# Beta integrals

Factorial formulas and a recurrence for interval integrals of products of powers.

## Main results

* `beta_step`: The integration-by-parts recurrence for the beta integral on `(0, L)`.
* `integral_complement_pow_mul_pow_all`: The factorial formula for every real endpoint `L`.
* `integral_complement_pow_mul_pow`: The factorial formula for a nonnegative endpoint.
* `lem_beta_eval`: The beta integral on `(0, 1)` as a quotient of factorials.
-/


open scoped Nat


namespace PrimeGaps
open MeasureTheory

/-- For every real `L`, the beta integral satisfies the recurrence
`∫₀ᴸ (L-t)^(b+1) · t^k = ((b+1)/(k+1)) · ∫₀ᴸ (L-t)^b · t^(k+1)`. -/
lemma beta_step (b k : ℕ) (L : ℝ) : ∫ t in (0 : ℝ)..L, (L - t) ^ (b + 1) * t ^ k =
      ((b + 1 : ℝ) / (k + 1)) * ∫ t in (0 : ℝ)..L, (L - t) ^ b * t ^ (k + 1) := by
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t ↦ (L - t) ^ (b + 1)) (v := fun t ↦ t ^ (k + 1) / (k + 1))
    (u' := fun t ↦ -((b + 1 : ℝ)) * (L - t) ^ b) (v' := fun t ↦ t ^ k)
    (a := 0) (b := L)
    (by intro x _
        have h1 : HasDerivAt (fun t : ℝ ↦ L - t) (-1) x := (hasDerivAt_id x).const_sub L
        have h2 := h1.pow (b + 1)
        simp only [Nat.add_sub_cancel] at h2
        refine h2.congr_deriv ?_
        push_cast; ring)
    (by intro x _
        have h1raw := hasDerivAt_pow (k + 1) x
        simp only [Nat.add_sub_cancel] at h1raw
        have h2 := (h1raw.congr_deriv (by push_cast; ring :
          (↑(k + 1) * x ^ (k + 1 - 1) : ℝ) = (k + 1 : ℝ) * x ^ k)).div_const (k + 1 : ℝ)
        convert h2 using 1
        field_simp)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [key]
  have hint : (∫ x in (0 : ℝ)..L, -((b + 1 : ℝ)) * (L - x) ^ b * (x ^ (k + 1) / (k + 1))) =
      -((b + 1 : ℝ) / (k + 1)) * ∫ t in (0 : ℝ)..L, (L - t) ^ b * t ^ (k + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by field_simp
  rw [hint, sub_self, zero_pow (by simp), zero_pow (by simp)]
  ring

/-- For every real `L`,
`∫₀ᴸ (L - t)^b · t^k = L^(b+k+1) · (b!·k!)/((b+k+1)!)`. -/
lemma integral_complement_pow_mul_pow_all (b k : ℕ) (L : ℝ) : ∫ t in (0 : ℝ)..L, (L - t) ^ b * t ^
  k =
      L ^ (b + k + 1) * ((b ! * k ! : ℝ) / ((b + k + 1)! : ℝ)) := by
  induction b generalizing k with
  | zero =>
    simp only [pow_zero, one_mul, zero_add, Nat.factorial_zero, Nat.cast_one]
    rw [integral_pow, Nat.factorial_succ, zero_pow (by simp)]
    push_cast
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  | succ b ih =>
    rw [beta_step, ih (k + 1), show b + (k + 1) + 1 = b + 1 + k + 1 from by ring,
      Nat.factorial_succ k, Nat.factorial_succ b]
    push_cast
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : ((b + 1 + k + 1)! : ℝ) ≠ 0 := by
      exact_mod_cast (b + 1 + k + 1).factorial_ne_zero
    field_simp

/-- For `0 ≤ L`,
`∫₀ᴸ (L - t)^b · t^k = L^(b+k+1) · (b!·k!)/((b+k+1)!)`. -/
lemma integral_complement_pow_mul_pow (b k : ℕ) (L : ℝ) :
    ∫ t in (0 : ℝ)..L, (L - t) ^ b * t ^ k ∂volume = L ^ (b + k + 1) *
          ((b ! * k ! : ℝ) / ((b + k + 1)! : ℝ)) :=
  integral_complement_pow_mul_pow_all b k L

end PrimeGaps


open scoped Nat

namespace Real

/-- For `a, b ≥ 1`,
`∫₀¹ tᵃ⁻¹(1-t)ᵇ⁻¹ dt = (a-1)! · (b-1)! / (a+b-1)!`. -/

theorem lem_beta_eval (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1)) =
      ((a - 1)! * (b - 1)! : ℝ) / ((a + b - 1)! : ℝ) := by
  rw [Nat.betaIntegral_eq_factorial_mul_div (a - 1) (b - 1),
    show (a - 1) + (b - 1) + 1 = a + b - 1 from by omega]

end Real
end

/- PrimeGapsTheory.Sieve.MaynardG -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/







/-!
# The function `G_{b,j}(x)`

We define `maynardG b j x` as `b! ∑[d1+...+dx=b], ∏[i], (j*di)!/di!`.

The first optimization, which Maynard did, was to eliminate the zero entries. A reduced vector with
`r` non-zero entries appears `x.choose r` times. This takes `x` out of the complexity. This then
allows us to write it as `b! ∑[r, d1+...+dr=b, di>0], x.choose r * ∏[i], (j*di)!/di!`.

The second optimization is to make `di` ascending. The multiplicity of each partition is then
calculated from its runs of the same entry. It is now
`b! ∑[r, d1+...+dr=b, 0<d1, di ascending], x.choose r * d.countPerms * ∏[i], (j*di)!/di!`
These partitions are actually modeled as `Multiset ℕ`.

## Main definitions

* `PrimeGaps.maynardG`: Maynard's polynomial `G_{b, j}(x)`, with notation `G[b, j]`.
* `PrimeGaps.maynardGFast`: the second optimization, summing over the partitions of `b`.
* `Nat.partitionMultisetGE`: the partitions of `n` into parts at least `r`, as a `List`.
* `Nat.partitionMultiset`: the partitions of `n`, as a `Finset (Multiset ℕ)`.
* `List.countPerms` and `Multiset.countPermsTR`: computable permutation counts.

## Main results

* `PrimeGaps.maynardG_eq_sum_range_choose`: the first optimization, summing over the support size.
* `PrimeGaps.maynardG_eq_maynardGFast`: `maynardG` agrees with `maynardGFast`.
-/


open Finset Nat
open scoped Finset Polynomial

namespace List

/-- The number of permutations of a given list. -/
def countPerms {α : Type*} [DecidableEq α] (l : List α) : ℕ := match l with
  | [] => 1
  | a :: t =>
    have : (t.attach.filter (.not <| a = ·.1)).length ≤ t.length := by grind
    (t.length + 1).choose (t.count a + 1) * (t.filter (a ≠ ·)).countPerms
termination_by length l

/-- `List.countPerms` agrees with `Multiset.countPerms` on the underlying multiset. -/
theorem countPerms_eq_multiset_countPerms {α : Type*} [DecidableEq α] {l : List α} :
    l.countPerms = Multiset.countPerms (.ofList l) := by
  induction hl : l.length using Nat.strong_induction_on generalizing l with | h n ih =>
  obtain _ | ⟨x, t⟩ := l
  · simp [countPerms]
  · rw [countPerms, Multiset.countPerms_filter_ne x, ih _ (by grind) rfl]
    simp

end List

namespace Multiset

/-- The number of permutations of a given multiset, as a computable analogue of `countPerms`. -/
def countPermsTR {α : Type*} [DecidableEq α] (m : Multiset α) : ℕ :=
  Quot.recOn m List.countPerms fun a b h ↦ by
    grind [List.countPerms_eq_multiset_countPerms, show ofList a = ofList b from Quot.sound h]

/-- `Multiset.countPerms` agrees with its computable analogue `countPermsTR`. -/
theorem countPerms_eq_countPermsTR : @countPerms = @countPermsTR := funext₃ fun _ _ m ↦
  Quot.induction_on m fun _ ↦ List.countPerms_eq_multiset_countPerms.symm

end Multiset

namespace Nat

/-- The list of partitions of `n` into parts of size at least `r`, represented as multisets
summing to `n`. -/
def partitionMultisetGE (n r : ℕ) : List (Multiset ℕ) :=
  if hn : n = 0 then [{}]
  else if hnr : n < r ∨ r = 0 then []
  else (List.range' r (n - r + 1)).attach.flatMap fun x ↦
    have : n - Subtype.val x < n := by grind
    (partitionMultisetGE (n - x.val) x).map (x ::ₘ ·)

/-- A multiset lies in `partitionMultisetGE n r` iff its parts are at least `r` and sum to `n`. -/
theorem mem_partitionMultisetGE {n r : ℕ} (hr : 1 ≤ r) {v : Multiset ℕ} :
    v ∈ partitionMultisetGE n r ↔ (∀ a ∈ v, r ≤ a) ∧ v.sum = n := by
  induction n using Nat.strong_induction_on generalizing r v with | h n ih =>
  rw [partitionMultisetGE]
  split_ifs with hn hnr
  · exact List.mem_singleton.trans ⟨fun h ↦ by simp [h, hn], fun ⟨h1, h2⟩ ↦
      Multiset.eq_zero_of_forall_notMem fun a ha ↦ by grind [Multiset.le_sum_of_mem ha]⟩
  · refine iff_of_false (by simp) fun ⟨h1, h2⟩ ↦ ?_
    obtain ⟨a, ha⟩ : ∃ a, a ∈ v := Multiset.exists_mem_of_ne_zero (by grind)
    grind [Multiset.le_sum_of_mem ha]
  · simp only [List.mem_flatMap, List.mem_attach, List.mem_map, true_and]
    constructor
    · rintro ⟨a, w, hw, rfl⟩
      grind [a.property, List.mem_range', Multiset.sum_cons]
    · rintro ⟨h1, h2⟩
      obtain ⟨x, hxv, hxle⟩ := Multiset.exists_min_image (id : ℕ → ℕ) (s := v) (by grind)
      exact ⟨⟨x, by grind [List.mem_range', Multiset.le_sum_of_mem hxv]⟩, v.erase x,
        (ih (n - x) (by grind) (hr.trans (h1 x hxv))).mpr
          ⟨fun a ha ↦ hxle a (Multiset.mem_of_mem_erase ha), by grind [Multiset.sum_erase hxv]⟩,
        Multiset.cons_erase hxv⟩

/-- The list `partitionMultisetGE n r` has no duplicate entries. -/
theorem nodup_partitionMultisetGE {n r : ℕ} : (partitionMultisetGE n r).Nodup := by
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    rw [partitionMultisetGE]
    split_ifs with hn hnr
    · simp
    · simp
    · exact List.nodup_flatMap.2 ⟨fun a _ ↦ (ih (n - a) (by grind)).map fun _ _ ↦
        (Multiset.cons_inj_right _).mp, (List.nodup_range').attach.pairwise_of_forall_ne
          fun a _ b _ hne w hwa hwb ↦ by grind [mem_partitionMultisetGE, Multiset.mem_cons_self]⟩

/-- The finite set of partitions of `n`, represented as multisets of positive integers summing to
`n`. It agrees with Mathlib's `Finset.univ : Finset n.Partition` under `Nat.Partition.parts`, but
is computed by direct recursion rather than by enumerating all compositions of `n`. -/
def partitionMultiset (n : ℕ) : Finset (Multiset ℕ) where
  val := partitionMultisetGE n 1
  nodup := nodup_partitionMultisetGE

/-- A multiset is a partition of `n` iff it sums to `n` and has no zero parts. -/
@[simp] theorem mem_partitionMultiset {n : ℕ} {v : Multiset ℕ} :
    v ∈ partitionMultiset n ↔ v.sum = n ∧ 0 ∉ v := by
  grind [partitionMultiset, Multiset.mem_coe, mem_partitionMultisetGE]

end Nat

namespace PrimeGaps

/-- Maynard's polynomial `G_{b, j}(x)`. -/

def maynardG (b j x : ℕ) : ℕ := b ! * ∑ d ∈ antidiagonalTuple x b, ∏ i, (j * d i)! / (d i)!

end PrimeGaps

/-- The notation `G[b, j]` denotes Maynard's polynomial `maynardG b j`. -/

scoped[PrimeGaps] notation "G[" b ", " j "]" => maynardG b j

namespace PrimeGaps

/-- Second optimization of `maynardG`. See `maynardG_eq_maynardGFast` for the equivalence. -/
def maynardGFast (b j x : ℕ) : ℕ :=
  b ! * ∑ r ∈ partitionMultiset b, x.choose r.card * r.countPermsTR *
    (r.map fun i ↦ (j * i)! / i !).prod

end PrimeGaps

open PrimeGaps

namespace MaynardGOpt

/-- The Hamming norm of a natural-valued function is at most the sum of its values. -/
lemma hammingNorm_le_sum {ι : Type*} [Fintype ι] (d : ι → ℕ) : hammingNorm d ≤ ∑ i, d i :=
  (Finset.card_filter _ _).trans_le (Finset.sum_le_sum fun i _ ↦ by grind)

private lemma hammingNorm_mem_range {x b : ℕ} {d : Fin x → ℕ} (h : d ∈ antidiagonalTuple x b) :
    hammingNorm d ∈ range (b + 1) :=
  mem_range_succ_iff.mpr (Nat.mem_antidiagonalTuple.mp h ▸ hammingNorm_le_sum d)

private noncomputable def fwd {x r : ℕ} (S : Finset (Fin x)) (hS : #S = r)
    (c : Fin r → ℕ) : Fin x → ℕ :=
  fun i ↦ if h : i ∈ S then c (Finset.equivFinOfCardEq hS ⟨i, h⟩) + 1 else 0

private noncomputable def bwd {x r : ℕ} (S : Finset (Fin x)) (hS : #S = r)
    (d : Fin x → ℕ) : Fin r → ℕ :=
  fun m ↦ d ((Finset.equivFinOfCardEq hS).symm m : Fin x) - 1

private lemma fwd_eq_zero_of_notMem {x r : ℕ} {S : Finset (Fin x)} (hS : #S = r)
    (c : Fin r → ℕ) {i : Fin x} (h : i ∉ S) : fwd S hS c i = 0 :=
  dif_neg h

private lemma fwd_eq_of_mem {x r : ℕ} {S : Finset (Fin x)} (hS : #S = r)
    (c : Fin r → ℕ) {i : Fin x} (h : i ∈ S) :
    fwd S hS c i = c (Finset.equivFinOfCardEq hS ⟨i, h⟩) + 1 :=
  dif_pos h

private lemma fwd_apply_symm {x r : ℕ} {S : Finset (Fin x)} (hS : #S = r)
    (c : Fin r → ℕ) (m : Fin r) :
    fwd S hS c ((Finset.equivFinOfCardEq hS).symm m : Fin x) = c m + 1 := by simp [fwd]

private lemma fwd_ne_zero {x r : ℕ} {S : Finset (Fin x)} (hS : #S = r)
    (c : Fin r → ℕ) {i : Fin x} (h : i ∈ S) : fwd S hS c i ≠ 0 :=
  (fwd_eq_of_mem hS c h).trans_ne (Nat.succ_ne_zero _)

private lemma fwd_support {x r : ℕ} {S : Finset (Fin x)} (hS : #S = r) (c : Fin r → ℕ) :
    univ.filter (fun i ↦ fwd S hS c i ≠ 0) = S := by grind [fwd]

/-- Reindexing a product over `S` through the bijection
`Finset.equivFinOfCardEq hS : S ≃ Fin r`. -/
@[to_additive /-- Reindexing a sum over `S` through the bijection
`Finset.equivFinOfCardEq hS : S ≃ Fin r`. -/]
lemma prod_eq_prod_equivFin {M : Type*} [CommMonoid M] {x r : ℕ} {S : Finset (Fin x)}
    (hS : #S = r) (g : Fin x → M) :
    ∏ i ∈ S, g i = ∏ m : Fin r, g ((Finset.equivFinOfCardEq hS).symm m : Fin x) :=
  (((Finset.equivFinOfCardEq hS).symm.prod_comp fun i ↦ g i).trans (S.prod_coe_sort g)).symm

private lemma fwd_sum_eq {x r : ℕ} {S : Finset (Fin x)} (hS : #S = r) (c : Fin r → ℕ) :
    ∑ i, fwd S hS c i = r + ∑ m, c m := by
  simp [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ fwd_eq_zero_of_notMem hS c hi,
    sum_eq_sum_equivFin hS, fwd_apply_symm, Finset.sum_add_distrib, add_comm]

private lemma weight_fwd_eq {x r : ℕ} {S : Finset (Fin x)} (hS : #S = r) (j : ℕ)
    (c : Fin r → ℕ) :
    ∏ i, (j * fwd S hS c i)! / (fwd S hS c i)! = ∏ i, (j * (c i + 1))! / (c i + 1)! := by
  rw [← Finset.prod_subset (Finset.subset_univ S)
    fun i _ hi ↦ by simp [fwd_eq_zero_of_notMem hS c hi]]
  simp [prod_eq_prod_equivFin hS, fwd_apply_symm]

private lemma bwd_fwd {x r : ℕ} {S : Finset (Fin x)} (hS : #S = r) (c : Fin r → ℕ) :
    bwd S hS (fwd S hS c) = c := by grind [bwd, fwd_apply_symm]

private lemma fwd_bwd {x r : ℕ} {S : Finset (Fin x)} (hS : #S = r) (d : Fin x → ℕ)
    (hsupp : univ.filter (fun i ↦ d i ≠ 0) = S) : fwd S hS (bwd S hS d) = d := by
  grind [fwd, bwd]

private lemma bwd_sum_eq {x r : ℕ} {S : Finset (Fin x)} (hS : #S = r) (d : Fin x → ℕ)
    (hsupp : univ.filter (fun i ↦ d i ≠ 0) = S) :
    ∑ m, bwd S hS d m + r = ∑ i, d i := by
  grind [fwd_sum_eq, fwd_bwd]

private lemma sum_fiber_support_eq {x r b : ℕ} (hrb : r ≤ b) {S : Finset (Fin x)}
    (hS : #S = r) (j : ℕ) :
    ∑ d ∈ (antidiagonalTuple x b).filter (fun d ↦ univ.filter (fun i ↦ d i ≠ 0) = S),
        ∏ i, (j * d i)! / (d i)! =
      ∑ c ∈ antidiagonalTuple r (b - r), ∏ i, (j * (c i + 1))! / (c i + 1)! :=
  (sum_nbij' (fwd S hS) (bwd S hS) (fun c hc ↦ by grind [mem_antidiagonalTuple, fwd_sum_eq, fwd])
    (fun d hd ↦ by grind [mem_antidiagonalTuple, bwd_sum_eq]) (fun c _ ↦ bwd_fwd hS c)
    (fun d hd ↦ fwd_bwd hS d (mem_filter.1 hd).2) fun c _ ↦ (weight_fwd_eq hS j c).symm).symm

/-- Grouping `antidiagonalTuple x b` by support size `r` gives `x.choose r` copies of the
shifted sum over `antidiagonalTuple r (b - r)`. -/
lemma sum_fiber_eq_choose_mul {x b r : ℕ} (j : ℕ) (hrb : r ≤ b) :
    ∑ d ∈ {d ∈ antidiagonalTuple x b | hammingNorm d = r}, ∏ i, (j * d i)! / (d i)! =
      x.choose r * ∑ c ∈ antidiagonalTuple r (b - r), ∏ i, (j * (c i + 1))! / (c i + 1)! := by
  have hmaps d (hd : d ∈ {d ∈ antidiagonalTuple x b | hammingNorm d = r}) :
      univ.filter (d · ≠ 0) ∈ powersetCard r univ := mem_powersetCard_univ.2 (mem_filter.1 hd).2
  rw [← sum_fiberwise_of_maps_to hmaps (f := fun d ↦ ∏ i, (j * d i)! / (d i)!)]
  refine (sum_eq_card_nsmul fun S hS ↦ ?_).trans <| by rw [card_powersetCard, Finset.card_fin, smul_eq_mul]
  rw [← sum_fiber_support_eq hrb (mem_powersetCard_univ.1 hS) j]
  exact sum_congr ((filter_comm ..).trans <| filter_true_of_mem fun d hd ↦
    (congrArg Finset.card (mem_filter.1 hd).2).trans (mem_powersetCard_univ.1 hS)) fun _ _ ↦ rfl

end MaynardGOpt

namespace PrimeGaps

/-- Maynard's first optimization: grouping the tuples of `antidiagonalTuple x b` by the size `r` of
their support eliminates the zero entries, each reduced tuple being counted `x.choose r` times. -/
theorem maynardG_eq_sum_range_choose (b j x : ℕ) : G[b, j] x =
    b ! * ∑ r ∈ range (b + 1), x.choose r *
      ∑ c ∈ antidiagonalTuple r (b - r), ∏ i, (j * (c i + 1))! / (c i + 1)! := by
  rw [maynardG, ← Finset.sum_fiberwise_of_maps_to (fun d hd ↦ MaynardGOpt.hammingNorm_mem_range hd)
      (f := fun d ↦ ∏ i, (j * d i)! / (d i)!)]
  exact congrArg _ <| sum_congr rfl fun r hr ↦
    MaynardGOpt.sum_fiber_eq_choose_mul j (mem_range_succ_iff.mp hr)

end PrimeGaps

namespace MaynardGFast

open Polynomial

private noncomputable def generatingMonomial (phiWeight : ℕ → ℕ) (i : ℕ) : ℕ[X] := monomial i (phiWeight i)

private lemma prod_generatingMonomial {r : ℕ} (phiWeight : ℕ → ℕ) (p : Fin r → ℕ) :
    ∏ i, generatingMonomial phiWeight (p i) = monomial (∑ i, p i) (∏ i, phiWeight (p i)) := by
  simp [generatingMonomial, ← C_mul_X_pow_eq_monomial, prod_mul_distrib, prod_pow_eq_pow_sum]

private lemma prod_map_generatingMonomial (phiWeight : ℕ → ℕ) (v : Multiset ℕ) :
    (v.map (generatingMonomial phiWeight)).prod = monomial v.sum ((v.map phiWeight).prod) := by
  induction v using Multiset.induction <;> simp [generatingMonomial, monomial_mul_monomial, *]

private lemma coeff_prod_generatingMonomial {r n : ℕ} (phiWeight : ℕ → ℕ) (p : Fin r → ℕ) :
    (∏ i, generatingMonomial phiWeight (p i)).coeff n = if ∑ i, p i = n then ∏ i, phiWeight (p i) else 0 := by
  simp [prod_generatingMonomial, coeff_monomial]

private lemma coeff_prod_map_generatingMonomial {n : ℕ} (phiWeight : ℕ → ℕ) (v : Multiset ℕ) :
    (v.map (generatingMonomial phiWeight)).prod.coeff n = if v.sum = n then (v.map phiWeight).prod else 0 := by
  simp [prod_map_generatingMonomial, coeff_monomial]

private lemma coeff_countPerms_mul_prod_map_generatingMonomial {r n : ℕ} (phiWeight : ℕ → ℕ)
    (k : Sym ℕ r) :
    ((k.1.countPerms : ℕ[X]) * (k.1.map (generatingMonomial phiWeight)).prod).coeff n =
      if k.1.sum = n then k.1.countPerms * (k.1.map phiWeight).prod else 0 := by
  rw [Polynomial.coeff_natCast_mul, coeff_prod_map_generatingMonomial]
  simp only [mul_ite, mul_zero, Nat.cast_id]

private lemma piFinset_Icc_filter_sum_eq {r n : ℕ} :
    {p ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 1 n) | ∑ i, p i = n} =
      {d ∈ antidiagonalTuple r n | ∀ i, 0 < d i} := by
  ext d
  have := fun i : Fin r ↦ Finset.single_le_sum (f := d) (fun j _ ↦ Nat.zero_le _) (mem_univ i)
  grind [Nat.mem_antidiagonalTuple]

private lemma sum_positive_eq_partitionSum (phiWeight : ℕ → ℕ) (r n : ℕ) :
    ∑ d ∈ {d ∈ antidiagonalTuple r n | ∀ i, 0 < d i}, ∏ i, phiWeight (d i) =
      ∑ v ∈ {v ∈ partitionMultiset n | v.card = r},
          v.countPermsTR * (v.map phiWeight).prod := by
  rw [← Multiset.countPerms_eq_countPermsTR, ← piFinset_Icc_filter_sum_eq, Finset.sum_filter,
    ← Finset.sum_congr rfl (fun p _ ↦ coeff_prod_generatingMonomial phiWeight p),
    ← Polynomial.finsetSum_coeff, ← Finset.sum_pow', Finset.sum_pow, Polynomial.finsetSum_coeff,
    Finset.sum_congr rfl fun k _ ↦ coeff_countPerms_mul_prod_map_generatingMonomial phiWeight k,
    ← Finset.sum_filter]
  refine Finset.sum_bij' (fun k _ ↦ k.1) (fun v hv ↦ Sym.mk v (Finset.mem_filter.mp hv).2)
    (fun k hk ↦ ?_) (fun v hv ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  · simp only [Finset.mem_filter, Finset.mem_sym_iff, mem_partitionMultiset] at hk ⊢
    exact ⟨⟨hk.2, fun h0 ↦ absurd (hk.1 0 h0) (by simp)⟩, k.2⟩
  · simp only [Finset.mem_filter, Finset.mem_sym_iff, mem_partitionMultiset] at hv ⊢
    exact ⟨fun a ha ↦ Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h ↦ hv.1.2 (h ▸ ha),
      (Multiset.le_sum_of_mem ha).trans_eq hv.1.1⟩, hv.1.1⟩

/-- Shifting a nonnegative tuple `c : Fin r → ℕ` summing to `n` up by `1` in each coordinate gives
a positive tuple summing to `n + r`. -/
lemma antidiagonalTuple_shift (r n : ℕ) (phiWeight : ℕ → ℕ) :
    ∑ c ∈ antidiagonalTuple r n, ∏ i, phiWeight (c i + 1) =
      ∑ d ∈ {d ∈ antidiagonalTuple r (n + r) | ∀ i, 0 < d i}, ∏ i, phiWeight (d i) := by
  refine Finset.sum_nbij' (fun c i ↦ c i + 1) (fun d i ↦ d i - 1) (fun c hc ↦ ?_) (fun d hd ↦ ?_)
    ?_ ?_ ?_
  · rw [Nat.mem_antidiagonalTuple] at hc
    simp [Nat.mem_antidiagonalTuple, Finset.sum_add_distrib, hc]
  · rw [Nat.mem_antidiagonalTuple, Finset.sum_tsub_distrib univ fun i _ ↦ (mem_filter.mp hd).2 i]
    simp_all [Nat.mem_antidiagonalTuple]
  all_goals grind

end MaynardGFast

namespace PrimeGaps

/-- Maynard's polynomial `maynardG` agrees with its optimized form `maynardGFast`. -/
theorem maynardG_eq_maynardGFast : maynardG = maynardGFast := funext₃ fun b j x ↦ by
  have hmaps : ∀ v ∈ partitionMultiset b, Multiset.card v ∈ range (b + 1) := fun v hv ↦
    have ⟨hsum, hzero⟩ := mem_partitionMultiset.mp hv
    mem_range_succ_iff.mpr <| hsum ▸ show v.card ≤ v.sum by
      simpa using Multiset.card_nsmul_le_sum fun x hx ↦
        Nat.one_le_iff_ne_zero.mpr fun h ↦ hzero (h ▸ hx)
  rw [maynardG_eq_sum_range_choose, maynardGFast, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine congrArg _ (Finset.sum_congr rfl fun r hr ↦ ?_)
  rw [MaynardGFast.antidiagonalTuple_shift r (b - r) (fun i ↦ (j * i)! / i !),
    Nat.sub_add_cancel (mem_range_succ_iff.mp hr),
    MaynardGFast.sum_positive_eq_partitionSum (fun i ↦ (j * i)! / i !) r b, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2, mul_assoc]

/-- Maynard's polynomial `G_{0, j}` is identically `1`. -/
@[simp] theorem maynardG_zero_fst (j x : ℕ) : G[0, j] x = 1 := by
  simp [maynardG, Nat.antidiagonalTuple_zero_right]

end PrimeGaps
end

/- PrimeGapsTheory.Variational.PartitionCounts -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/





/-!
# Support stratification of `piAntidiag` sums

Sums over tuples with a fixed total can be regrouped according to the size of their positive
support.

## Main definitions

* `posSum`: The weighted sum over positive tuples with a fixed total.

## Main results

* `lem_partition_count`: The factorial-weighted support-stratification identity.
* `lem_partition_count_piantidiag_support`: The general weighted support-stratification identity.
* `lem_multinomial_Pj`: The multinomial expansion of `(∑ i, t i ^ j) ^ b`.
-/


open scoped Finset
open scoped Nat


open Finset

namespace PrimeGaps

/-- A tuple with positive total has at least one positive entry. -/
private lemma one_le_hammingNorm_of_sum_pos {k : ℕ} (b_vec : Fin k → ℕ)
    (h : 1 ≤ ∑ i, b_vec i) : 1 ≤ hammingNorm b_vec :=
  hammingNorm_pos_iff.mpr fun h0 ↦ by simp [h0] at h

/-- For `b_vec ∈ piAntidiag univ b` with `b ≥ 1`, the Hamming norm lies in `[1, b]`. -/
private lemma hammingNorm_mem_Icc (k b : ℕ) (hb : 1 ≤ b) (b_vec : Fin k → ℕ)
    (h : b_vec ∈ ((Finset.univ : Finset (Fin k)).piAntidiag b)) :
    hammingNorm b_vec ∈ Finset.Icc 1 b := by
  rw [Finset.mem_piAntidiag] at h
  obtain ⟨hsum, _⟩ := h
  rw [Finset.mem_Icc]
  exact ⟨one_le_hammingNorm_of_sum_pos b_vec (hsum ▸ hb),
    hsum ▸ MaynardGOpt.hammingNorm_le_sum b_vec⟩

/-- Extends `c : Fin r → ℕ` by zero outside `S`. -/
private noncomputable def fwdF {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r)
    (c : Fin r → ℕ) : Fin k → ℕ :=
  fun i ↦ if h : i ∈ S then c (Finset.equivFinOfCardEq hS ⟨i, h⟩) else 0

/-- Restricts `b_vec : Fin k → ℕ` to `S` through the equivalence induced by `hS`. -/
private noncomputable def bwdF {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r)
    (b_vec : Fin k → ℕ) : Fin r → ℕ :=
  fun j ↦ b_vec ((Finset.equivFinOfCardEq hS).symm j : Fin k)

/-- `fwdF S hS c` vanishes off `S`. -/
private lemma fwdF_eq_zero_of_not_mem {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r)
    (c : Fin r → ℕ) (i : Fin k) (h : i ∉ S) : fwdF S hS c i = 0 :=
  dif_neg h

/-- On `S`, `fwdF S hS c` reads off the corresponding entry of `c`. -/
private lemma fwdF_eq_of_mem {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r)
    (c : Fin r → ℕ) (i : Fin k) (h : i ∈ S) :
    fwdF S hS c i = c (Finset.equivFinOfCardEq hS ⟨i, h⟩) :=
  dif_pos h

/-- The sum of `bwdF S hS b_vec` over `Fin r` equals the sum of `b_vec` over `Fin k`,
    given that the support of `b_vec` equals `S`. -/
private lemma bwdF_sum_eq {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r) (b_vec : Fin k → ℕ)
    (hsupp : {i ∈ (Finset.univ : Finset (Fin k)) | 0 < b_vec i} = S) :
    ∑ j, bwdF S hS b_vec j = ∑ i, b_vec i := by
  rw [show ∑ j, bwdF S hS b_vec j = ∑ i ∈ S, b_vec i from
        (MaynardGOpt.sum_eq_sum_equivFin hS b_vec).symm,
      show ∑ i, b_vec i = ∑ i ∈ S, b_vec i by
        rw [← hsupp]
        exact (Finset.sum_filter_of_ne fun i _ hne ↦ Nat.pos_of_ne_zero hne).symm]

/-- If the support of `b_vec` is exactly `S`, then `bwdF S hS b_vec` is strictly positive. -/
private lemma bwdF_pos {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r) (b_vec : Fin k → ℕ)
    (hsupp : {i ∈ (Finset.univ : Finset (Fin k)) | 0 < b_vec i} = S) :
    ∀ j, 0 < bwdF S hS b_vec j := fun j ↦ by
  let e : Fin r ≃ S := (Finset.equivFinOfCardEq hS).symm
  have hmem : (e j : Fin k) ∈ {i ∈ (Finset.univ : Finset (Fin k)) | 0 < b_vec i} := by
    rw [hsupp]
    exact (e j).property
  exact (Finset.mem_filter.mp hmem).2

/-- `bwdF` is a left inverse of `fwdF`. -/
private lemma bwdF_fwdF {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r) (c : Fin r → ℕ) :
    bwdF S hS (fwdF S hS c) = c := by
  funext j
  simp [bwdF, fwdF]

/-- On tuples whose support is exactly `S`, `fwdF` is a left inverse of `bwdF`. -/
private lemma fwdF_bwdF {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r) (b_vec : Fin k → ℕ)
    (hsupp : {i ∈ (Finset.univ : Finset (Fin k)) | 0 < b_vec i} = S) :
    fwdF S hS (bwdF S hS b_vec) = b_vec := by
  funext i
  unfold fwdF bwdF
  by_cases h : i ∈ S
  · simp [h]
  · simp only [h, dite_false]
    have hi : i ∉ {i ∈ (Finset.univ : Finset (Fin k)) | 0 < b_vec i} := hsupp ▸ h
    simp [Finset.mem_filter] at hi
    omega

/-- Extension by zero preserves the total: `∑ i, fwdF S hS c i = ∑ j, c j`. -/
private lemma fwdF_sum_eq {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r) (c : Fin r → ℕ) :
    ∑ i, fwdF S hS c i = ∑ j, c j := by
  rw [show (∑ i, fwdF S hS c i) = ∑ i ∈ S, fwdF S hS c i from
        (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦
          fwdF_eq_zero_of_not_mem S hS c i hi).symm,
      ← Finset.sum_attach S (fun i ↦ fwdF S hS c i)]
  symm
  apply Fintype.sum_equiv (Finset.equivFinOfCardEq hS).symm c
    (fun s : {x // x ∈ S} ↦ fwdF S hS c s.val)
  intro jj
  simp [fwdF]

/-- If `c` is strictly positive, the support of `fwdF S hS c` equals `S`. -/
private lemma fwdF_support {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r)
    (c : Fin r → ℕ) (hc : ∀ j, 0 < c j) :
    {i ∈ (Finset.univ : Finset (Fin k)) | 0 < fwdF S hS c i} = S := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold fwdF
  refine ⟨fun h ↦ by by_contra hi; rw [dif_neg hi] at h; exact absurd h (lt_irrefl 0),
    fun hi ↦ by rw [dif_pos hi]; exact hc _⟩

/-- The sum over vectors `b_vec : Fin k → ℕ` in `piAntidiag`
    with exactly `r` nonzero entries equals `k.choose r` times the sum over strictly
    positive vectors `c : Fin r → ℕ` with `∑ c = b`.

    This is `MaynardGOpt.sum_fiber_eq_choose_mul` transported along
    `Finset.piAntidiag_univ_fin_eq_antidiagonalTuple` and the shift
    `MaynardGFast.antidiagonalTuple_shift`, together with the degenerate case `b < r`
    in which both sides vanish. -/
private lemma sum_fiber_eq_choose_mul (k b j r : ℕ) :
    (∑ b_vec ∈ ((Finset.univ : Finset (Fin k)).piAntidiag b) with hammingNorm b_vec = r,
        ∏ i, ((j * b_vec i)! / (b_vec i)! : ℕ))
    =
    k.choose r * ∑ c ∈ ((Finset.univ : Finset (Fin r)).piAntidiag b) with (∀ i, 0 < c i),
      ∏ i, ((j * c i)! / (c i)! : ℕ) := by
  rw [Finset.piAntidiag_univ_fin_eq_antidiagonalTuple,
      Finset.piAntidiag_univ_fin_eq_antidiagonalTuple]
  rcases le_or_gt r b with hrb | hbr
  · rw [MaynardGOpt.sum_fiber_eq_choose_mul j hrb,
      MaynardGFast.antidiagonalTuple_shift r (b - r) (fun i ↦ (j * i)! / i !),
      Nat.sub_add_cancel hrb]
  · have hL : ∀ d ∈ {d ∈ (Finset.Nat.antidiagonalTuple k b) | hammingNorm d = r},
        ∏ i, ((j * d i)! / (d i)! : ℕ) = 0 := by
      intro d hd
      rw [Finset.mem_filter, Nat.mem_antidiagonalTuple] at hd
      obtain ⟨hsum, hcard⟩ := hd
      have hle := MaynardGOpt.hammingNorm_le_sum d
      exact absurd hcard (by omega)
    have hR : ∀ c ∈ {c ∈ (Finset.Nat.antidiagonalTuple r b) | ∀ i, 0 < c i},
        ∏ i, ((j * c i)! / (c i)! : ℕ) = 0 := by
      intro c hc
      rw [Finset.mem_filter, Nat.mem_antidiagonalTuple] at hc
      obtain ⟨hsum, hpos⟩ := hc
      have hge : r ≤ ∑ i, c i :=
        calc r = ∑ _ : Fin r, 1 := by simp
          _ ≤ ∑ i, c i := Finset.sum_le_sum fun i _ ↦ hpos i
      exact absurd hsum (by omega)
    rw [Finset.sum_eq_zero hL, Finset.sum_eq_zero hR, Nat.mul_zero]

/-- Partition-count identity: group compositions by support size. -/

theorem lem_partition_count (k b j : ℕ) (hb : 1 ≤ b) :
    (∑ b_vec ∈ ((Finset.univ : Finset (Fin k)).piAntidiag b),
        ∏ i, ((j * b_vec i)! / (b_vec i)! : ℕ))
    =
    ∑ r ∈ Finset.Icc 1 b, k.choose r * ∑ b_vec ∈ ((Finset.univ : Finset (Fin r)).piAntidiag b),
        if (∀ i, 0 < b_vec i) then
          ∏ i, ((j * b_vec i)! / (b_vec i)! : ℕ)
        else 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := ((Finset.univ : Finset (Fin k)).piAntidiag b))
      (t := Finset.Icc 1 b)
      (g := hammingNorm)
      (fun b_vec h ↦ hammingNorm_mem_Icc k b hb b_vec h)
      (f := fun b_vec ↦ ∏ i, ((j * b_vec i)! / (b_vec i)! : ℕ))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sum_fiber_eq_choose_mul k b j r, Finset.sum_filter]


open scoped BigOperators


/-- The sum of `∏ phiWeight(c i)` over strictly-positive `r`-tuples summing to `b`. -/
noncomputable def posSum (r b : ℕ) (phiWeight : ℕ → ℝ) : ℝ :=
  ∑ c_vec ∈ {c ∈ ((univ : Finset (Fin r)).piAntidiag b) | ∀ i, 0 < c i},
    ∏ i : Fin r, phiWeight (c_vec i)

/-- The `if`-gated form of `posSum`. -/
lemma sum_if_pos_eq_posSum (r b : ℕ) (phiWeight : ℕ → ℝ) :
    (∑ c_vec ∈ ((univ : Finset (Fin r)).piAntidiag b),
        if (∀ i, 0 < c_vec i) then ∏ i : Fin r, phiWeight (c_vec i) else 0) = posSum r b phiWeight := by
  rw [← Finset.sum_filter]
  rfl

/-- Partition a `piAntidiag` sum into the fibres of the positive-support map `c ↦ {i | 0 < c i}`. -/
lemma lhs_partition_by_support (k b : ℕ) (phiWeight : ℕ → ℝ) :
    (∑ c_vec ∈ ((univ : Finset (Fin k)).piAntidiag b), ∏ i : Fin k, phiWeight (c_vec i)) =
    ∑ S ∈ (univ : Finset (Fin k)).powerset, ∑ c_vec ∈ ((univ : Finset (Fin k)).piAntidiag b).filter
          (fun c ↦ univ.filter (fun i ↦ 0 < c i) = S),
        ∏ i : Fin k, phiWeight (c_vec i) := by
  classical
  rw [Finset.sum_fiberwise_of_maps_to]
  intros; simp

/-- For each subset `S ⊆ Fin k` of size `r := |S|`, the contribution from the
support-stratum equals `posSum r b phiWeight`. -/
lemma stratum_eq_posSum (k b : ℕ) (phiWeight : ℕ → ℝ) (hphiWeight0 : phiWeight 0 = 1) (S : Finset (Fin k)) :
    (∑ c_vec ∈ ((univ : Finset (Fin k)).piAntidiag b).filter
        (fun c ↦ univ.filter (fun i ↦ 0 < c i) = S),
      ∏ i : Fin k, phiWeight (c_vec i)) = posSum #S b phiWeight := by
  unfold posSum
  refine Finset.sum_nbij' (bwdF S rfl) (fwdF S rfl) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp only [mem_filter, mem_piAntidiag] at hc ⊢
    obtain ⟨⟨hsum, _⟩, hsupp⟩ := hc
    refine ⟨⟨?_, fun _ _ ↦ mem_univ _⟩, bwdF_pos S rfl c hsupp⟩
    rw [bwdF_sum_eq S rfl c hsupp, hsum]
  · intro c' hc'
    simp only [mem_filter, mem_piAntidiag] at hc' ⊢
    obtain ⟨⟨hsum, _⟩, hpos⟩ := hc'
    refine ⟨⟨?_, fun _ _ ↦ mem_univ _⟩, fwdF_support S rfl c' hpos⟩
    rw [fwdF_sum_eq S rfl c', hsum]
  · intro c hc
    exact fwdF_bwdF S rfl c (mem_filter.mp hc).2
  · intro c' _
    exact bwdF_fwdF S rfl c'
  · intro c hc
    have hsupp := (mem_filter.mp hc).2
    calc ∏ i : Fin k, phiWeight (c i)
        = ∏ i ∈ S, phiWeight (c i) := by
          refine (Finset.prod_subset (subset_univ S) fun i _ hi ↦ ?_).symm
          have hzero : c i = 0 := by
            by_contra hne
            exact hi (hsupp ▸ mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hne⟩)
          rw [hzero, hphiWeight0]
      _ = ∏ j : Fin #S, phiWeight (bwdF S rfl c j) :=
        MaynardGOpt.prod_eq_prod_equivFin rfl fun i ↦ phiWeight (c i)

/-- Summing `f S.card` over subsets of `Fin k` equals `∑ r, (k.choose r) * f r`. -/
lemma sum_powerset_by_card (k : ℕ) (f : ℕ → ℝ) :
    (∑ S ∈ (univ : Finset (Fin k)).powerset, f #S) =
    ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * f r := by
  rw [Finset.sum_powerset_apply_card]
  simp [card_univ, nsmul_eq_mul]

/-- When `b ≥ 1`, no `0`-tuple sums to `b`, so `posSum 0 b phiWeight = 0`. -/
lemma posSum_zero (b : ℕ) (hb : 1 ≤ b) (phiWeight : ℕ → ℝ) : posSum 0 b phiWeight = 0 := by
  simp [posSum, show b ≠ 0 from by omega]

/-- When `b < r`, no positive `r`-tuple can sum to `b`, so the sum is `0`. -/
lemma posSum_eq_zero_of_lt (r b : ℕ) (hbr : b < r) (phiWeight : ℕ → ℝ) : posSum r b phiWeight = 0 := by
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  simp only [mem_filter, mem_piAntidiag] at hc
  obtain ⟨⟨hsum, _⟩, hpos⟩ := hc
  have hge : ∑ i : Fin r, c i ≥ ∑ i : Fin r, 1 := Finset.sum_le_sum fun i _ ↦ hpos i
  simp [hsum] at hge
  omega

/-- The outer sum can be taken either over `range (k+1)` or over `Icc 1 b`. -/
lemma sum_range_eq_sum_Icc (k b : ℕ) (hb : 1 ≤ b) (phiWeight : ℕ → ℝ) :
    (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * posSum r b phiWeight) =
    ∑ r ∈ Finset.Icc 1 b, (k.choose r : ℝ) * posSum r b phiWeight := by
  trans ∑ r ∈ Finset.Icc 0 (max k b), (k.choose r : ℝ) * posSum r b phiWeight
  · refine Finset.sum_subset
      (fun r hr ↦ by rw [Finset.mem_range] at hr; rw [mem_Icc]; omega)
      (fun r _ hr' ↦ by
        rw [Finset.mem_range] at hr'
        rw [Nat.choose_eq_zero_of_lt (by omega : k < r), Nat.cast_zero, zero_mul])
  · refine (Finset.sum_subset
      (fun r hr ↦ by rw [mem_Icc] at hr ⊢; omega)
      (fun r _ hr' ↦ by
        rw [mem_Icc] at hr'
        by_cases hr0 : r = 0
        · rw [hr0, posSum_zero b hb, mul_zero]
        · rw [posSum_eq_zero_of_lt r b (by omega) phiWeight, mul_zero])).symm

/-- Support-stratification of `piAntidiag` sums: a sum over k-tuples with fixed total
`b ≥ 1` can be regrouped by positive-support size. -/
theorem lem_partition_count_piantidiag_support (k b : ℕ) (hk : 1 ≤ k) (hb : 1 ≤ b)
    (phiWeight : ℕ → ℝ) (hphiWeight0 : phiWeight 0 = 1) :
    (∑ c_vec ∈ ((Finset.univ : Finset (Fin k)).piAntidiag b), ∏ i : Fin k, phiWeight (c_vec i)) =
    ∑ r ∈ Finset.Icc 1 b, k.choose r * (∑ c_vec ∈ ((Finset.univ : Finset (Fin r)).piAntidiag b),
        if (∀ i, 0 < c_vec i) then ∏ i : Fin r, phiWeight (c_vec i) else 0) := by
  let _ := hk
  rw [lhs_partition_by_support k b phiWeight,
    Finset.sum_congr rfl (fun S _ ↦ stratum_eq_posSum k b phiWeight hphiWeight0 S),
    sum_powerset_by_card k (fun r ↦ posSum r b phiWeight),
    sum_range_eq_sum_Icc k b hb phiWeight]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [← sum_if_pos_eq_posSum r b phiWeight]

/-- Multinomial expansion of `(∑ tᵢ^j)^b`. -/

theorem lem_multinomial_Pj {R : Type*} [CommSemiring R] (k : ℕ) (t : Fin k → R) (j b : ℕ) :
    (∑ i, (t i) ^ j) ^ b = ∑ b_vec ∈ ((Finset.univ : Finset (Fin k)).piAntidiag b),
        (b ! / (∏ i, (b_vec i)!) : ℕ) *
        ∏ i, (t i) ^ (j * b_vec i) := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun b_vec hb_vec ↦ ?_
  rw [show Nat.multinomial Finset.univ b_vec = b ! / ∏ i, (b_vec i)! from
    (Finset.mem_piAntidiag.mp hb_vec).1 ▸ rfl]
  exact congrArg _ <| Finset.prod_congr rfl fun i _ ↦ (pow_mul _ _ _).symm

end PrimeGaps
end

/- PrimeGapsTheory.Variational.Integration.Simplex -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/








/-!
# Dirichlet integral over the standard simplex

The Lebesgue integral of `(1 - x₁ - ⋯ - x_k)^a · ∏ᵢ xᵢ^{aᵢ}` over the standard simplex
`𝓡 k ⊆ EuclideanSpace ℝ (Fin k)` is evaluated in terms of factorials.

## Main results

* `dirichlet_integral`: The factorial formula for the Dirichlet integral on `𝓡 k`.
* `lem_integration_formula`: The integral of `(1 - ∑ tᵢ)^a · (∑ tᵢ²)^b`.
* `lem_integration_prime`: The corresponding integral in dimension `k - 1`.
-/


open Real

open scoped Nat

section

open MeasureTheory Finset EuclideanSpace
open scoped PrimeGaps

local notation "ES(" 𝕜:65 ", " k:65 ")" => EuclideanSpace 𝕜 (Fin k)

namespace EuclideanSpace

/-- For a negative bound the scaled simplex is empty. -/
theorem scaledStdSimplex_empty_of_neg (n : ℕ) (r : ℝ) (hr : r < 0) :
    𝓡(n, r) = ∅ := by
  ext t
  simp only [EuclideanSpace.scaledStdSimplex, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro hpos
  have : (0 : ℝ) ≤ ∑ i, t i := Finset.sum_nonneg (fun i _ ↦ hpos i)
  linarith

/-- The `0`-dimensional Euclidean space is a single point of unit volume.  This is the base case
of every induction on the dimension of a simplex integral, where `∫ over 𝓡 0` collapses to
evaluation at the unique point. -/
theorem volumeReal_univ_euclideanSpace_zero : volume.real (Set.univ : Set (ES(ℝ, 0))) = 1 := by
  have hp : MeasurePreserving (WithLp.ofLp : ES(ℝ, 0) → (Fin 0 → ℝ))
      (volume : Measure (ES(ℝ, 0))) (volume : Measure (Fin 0 → ℝ)) :=
    PiLp.volume_preserving_ofLp _
  have h1 : volume (Set.univ : Set (ES(ℝ, 0))) =
      volume ((WithLp.ofLp : ES(ℝ, 0) → (Fin 0 → ℝ)) ⁻¹' Set.univ) := by
    simp
  rw [measureReal_def, h1, hp.measure_preimage MeasurableSet.univ.nullMeasurableSet,
    volume_pi]
  simp

/-- The L² vector obtained by prepending `x` to the coordinates of `t`. -/
def consLp {n : ℕ} (x : ℝ) (t : ES(ℝ, n)) : ES(ℝ, n + 1) := WithLp.toLp 2 (Fin.cons x t.ofLp)

/-- The zeroth coordinate of `consLp x t` is `x`. -/
@[simp] lemma consLp_zero {n : ℕ} (x : ℝ) (t : ES(ℝ, n)) : (consLp x t) 0 = x := by
  simp [consLp]

/-- The later coordinates of `consLp x t` are those of `t`. -/
@[simp] lemma consLp_succ {n : ℕ} (x : ℝ) (t : ES(ℝ, n)) (j : Fin n) :
    (consLp x t) j.succ = t j := by
  simp [consLp]

/-- `∑ i, (consLp x t) i = x + ∑ j, t j`. -/
lemma sum_consLp {n : ℕ} (x : ℝ) (t : ES(ℝ, n)) : ∑ i, (consLp x t) i = x + ∑ j, t j := by
  simp [Fin.sum_univ_succ]

/-- `∏ i, (consLp x t) i ^ e i = x ^ e 0 * ∏ j, t j ^ e j.succ`. -/
lemma prod_consLp {n : ℕ} (x : ℝ) (t : ES(ℝ, n)) (e : Fin (n + 1) → ℕ) :
    ∏ i, (consLp x t) i ^ (e i) = x ^ (e 0) * ∏ j, (t j) ^ (e j.succ) := by
  simp [Fin.prod_univ_succ]

/-- `consLp x t` is coordinatewise nonnegative iff `0 ≤ x` and `t` is. -/
lemma forall_consLp_nonneg {n : ℕ} {x : ℝ} {t : ES(ℝ, n)} :
    (∀ i, 0 ≤ (consLp x t) i) ↔ 0 ≤ x ∧ ∀ j, 0 ≤ t j := by
  rw [Fin.forall_fin_succ, consLp_zero]
  refine ⟨fun ⟨h0, hsucc⟩ ↦ ⟨h0, fun j ↦ ?_⟩, fun ⟨h0, hsucc⟩ ↦ ⟨h0, fun j ↦ ?_⟩⟩
  · rw [← consLp_succ x t j]; exact hsucc j
  · rw [consLp_succ]; exact hsucc j

/-- The L² vector obtained by inserting `s` into `t` at position `m`. -/
def insertLp {n : ℕ} (m : Fin (n + 1)) (s : ℝ) (t : ES(ℝ, n)) : ES(ℝ, n + 1) :=
  WithLp.toLp 2 (m.insertNth s t.ofLp)

/-- The `m`-th coordinate of `insertLp m s t` is `s`. -/
@[simp] lemma insertLp_apply_same {n : ℕ} (m : Fin (n + 1)) (s : ℝ) (t : ES(ℝ, n)) :
    (insertLp m s t) m = s := by
  simp [insertLp, Fin.insertNth_apply_same]

/-- The coordinates of `insertLp m s t` away from `m` are those of `t`. -/
@[simp] lemma insertLp_apply_succAbove {n : ℕ} (m : Fin (n + 1)) (s : ℝ) (t : ES(ℝ, n))
    (j : Fin n) : (insertLp m s t) (m.succAbove j) = t j := by
  simp [insertLp, Fin.insertNth_apply_succAbove]

/-- `∑ i, (insertLp m s t) i = s + ∑ j, t j`. -/
lemma sum_insertLp {n : ℕ} (m : Fin (n + 1)) (s : ℝ) (t : ES(ℝ, n)) :
    ∑ i, (insertLp m s t) i = s + ∑ j, t j := by
  rw [Fin.sum_univ_succAbove _ m, insertLp_apply_same]
  congr 1
  exact Finset.sum_congr rfl (fun j _ ↦ insertLp_apply_succAbove m s t j)

/-- `∑ i, (insertLp m s t) i ^ 2 = s ^ 2 + ∑ j, (t j) ^ 2`. -/
lemma sq_sum_insertLp {n : ℕ} (m : Fin (n + 1)) (s : ℝ) (t : ES(ℝ, n)) :
    ∑ i, (insertLp m s t) i ^ 2 = s ^ 2 + ∑ j, (t j) ^ 2 := by
  rw [Fin.sum_univ_succAbove _ m, insertLp_apply_same]
  congr 1
  exact Finset.sum_congr rfl (fun j _ ↦ by rw [insertLp_apply_succAbove])

/-- `insertLp m s t` is coordinatewise nonnegative iff `0 ≤ s` and `t` is. -/
lemma forall_insertLp_nonneg {n : ℕ} {m : Fin (n + 1)} {s : ℝ} {t : ES(ℝ, n)} :
    (∀ i, 0 ≤ (insertLp m s t) i) ↔ 0 ≤ s ∧ ∀ j, 0 ≤ t j := by
  refine ⟨fun h ↦ ⟨?_, fun j ↦ ?_⟩, fun ⟨hs, ht⟩ i ↦ ?_⟩
  · have := h m; rwa [insertLp_apply_same] at this
  · have := h (m.succAbove j); rwa [insertLp_apply_succAbove] at this
  · refine Fin.succAboveCases m ?_ ?_ i
    · rw [insertLp_apply_same]; exact hs
    · intro j; rw [insertLp_apply_succAbove]; exact ht j

/-- `Fin.insertNth m s` and `Fin.cons s` give the same L² element when combined with the
`(𝓡 (n+1))`-membership predicate: both correspond to the same set of nonneg constraints and
sum constraint. -/
lemma insertLp_mem_R_iff_consLp_mem_R {n : ℕ} (m : Fin (n + 1)) (s : ℝ) (t : ES(ℝ, n)) :
    insertLp m s t ∈ 𝓡 (n + 1) ↔ consLp s t ∈ 𝓡 (n + 1) := by
  change ((∀ i, 0 ≤ (insertLp m s t) i) ∧ ∑ i, (insertLp m s t) i ≤ 1) ↔
    ((∀ i, 0 ≤ (consLp s t) i) ∧ ∑ i, (consLp s t) i ≤ 1)
  rw [forall_insertLp_nonneg, forall_consLp_nonneg, sum_insertLp, sum_consLp]

/-- The section of the `(n+1)`-dimensional integrand at a fixed nonnegative first
coordinate `x` reduces to the scaled-simplex integral in the remaining `n`
coordinates, with the `x^(e 0)` factor pulled out. -/
theorem dirichlet_peel_section (n a : ℕ) (e : Fin (n + 1) → ℕ) (s x : ℝ) (hx : 0 ≤ x) :
    (∫ t' : ES(ℝ, n), 𝓡(n + 1, s).indicator
          (fun t ↦ (s - ∑ i, t i) ^ a * ∏ i, (t i) ^ (e i)) (consLp x t')) =
      x ^ (e 0) * ∫ t' in 𝓡(n, s - x),
          ((s - x) - ∑ j, t' j) ^ a * ∏ j, (t' j) ^ (e j.succ) := by
  have hfun : (fun t' : ES(ℝ, n) ↦ 𝓡(n + 1, s).indicator
          (fun t ↦ (s - ∑ i, t i) ^ a * ∏ i, (t i) ^ (e i)) (consLp x t')) =
      𝓡(n, s - x).indicator (fun t' ↦ x ^ (e 0) *
            (((s - x) - ∑ j, t' j) ^ a * ∏ j, (t' j) ^ (e j.succ))) := by
    funext t'
    by_cases hmem : t' ∈ 𝓡(n, s - x)
    · have hmem' : consLp x t' ∈ 𝓡(n + 1, s) := by
        obtain ⟨h1, h2⟩ := hmem
        refine ⟨?_, ?_⟩
        · rw [forall_consLp_nonneg]; exact ⟨hx, h1⟩
        · rw [sum_consLp]; linarith
      rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem, sum_consLp, prod_consLp]
      ring
    · have hmem' : consLp x t' ∉ 𝓡(n + 1, s) := by
        intro hcon
        apply hmem
        obtain ⟨h1, h2⟩ := hcon
        rw [forall_consLp_nonneg] at h1
        rw [sum_consLp] at h2
        exact ⟨h1.2, by linarith⟩
      rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem]
  rw [hfun, integral_indicator
    EuclideanSpace.isClosed_scaledStdSimplex.measurableSet]
  rw [integral_const_mul]

/-- The section integral vanishes when the first coordinate is negative. -/
theorem dirichlet_peel_section_neg (n a : ℕ) (e : Fin (n + 1) → ℕ) (s x : ℝ) (hx : x < 0) :
    (∫ t' : ES(ℝ, n), 𝓡(n + 1, s).indicator
          (fun t ↦ (s - ∑ i, t i) ^ a * ∏ i, (t i) ^ (e i)) (consLp x t')) = 0 := by
  have hfun : (fun t' : ES(ℝ, n) ↦ 𝓡(n + 1, s).indicator
          (fun t ↦ (s - ∑ i, t i) ^ a * ∏ i, (t i) ^ (e i)) (consLp x t')) = 0 := by
    funext t'
    apply Set.indicator_of_notMem
    intro ⟨hpos, _⟩
    have := hpos 0
    rw [consLp_zero] at this
    linarith
  rw [hfun]; simp

end EuclideanSpace

namespace Real

/-- For `s ≥ 0`,
`∫_0^s (s - t)^a · t^e dt = s^(a+e+1) · a!·e! / (a+e+1)!`. -/
theorem betaIntegralNat (a e : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    (∫ t in Set.Ioo (0 : ℝ) s, (s - t) ^ a * t ^ e) =
      s ^ (a + e + 1) * (a ! * e ! : ℝ) / (a + e + 1)! := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs,
    PrimeGaps.integral_complement_pow_mul_pow a e s]
  ring

end Real

namespace EuclideanSpace

/-- First component of `finIsolateEquivProd ℝ 0` at coordinate `j : Fin n` is the
`j.succ`-th coordinate of the input. -/
lemma finIsolateEquivProd_zero_fst_apply {n : ℕ} (v : ES(ℝ, n + 1)) (j : Fin n) :
    ((EuclideanSpace.finIsolateEquivProd ℝ (0 : Fin (n + 1))) v).1 j = v j.succ := by
  change v.ofLp ⟨if (j : ℕ) < 0 then j else (j : ℕ) + 1, by grind⟩ = v.ofLp j.succ
  have : (⟨if (j : ℕ) < 0 then j else (j : ℕ) + 1, by grind⟩ : Fin (n + 1)) = j.succ := by
    apply Fin.ext; simp
  rw [this]

/-- Second component of `finIsolateEquivProd ℝ 0` at (the unique) coord `0 : Fin 1` is the
`0`-th coordinate of the input. -/
lemma finIsolateEquivProd_zero_snd_apply {n : ℕ} (v : ES(ℝ, n + 1)) :
    ((EuclideanSpace.finIsolateEquivProd ℝ (0 : Fin (n + 1))) v).2 0 = v 0 := rfl

/-- Forward computation of `finIsolateEquivProd ℝ 0` on `consLp x rest`. -/
lemma finIsolateEquivProd_zero_consLp {n : ℕ} (x : ℝ) (rest : ES(ℝ, n)) :
    (EuclideanSpace.finIsolateEquivProd ℝ (0 : Fin (n + 1))) (consLp x rest) =
      (rest, WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) := by
  refine Prod.ext (PiLp.ext fun j ↦ ?_) (PiLp.ext fun i ↦ ?_)
  · rw [finIsolateEquivProd_zero_fst_apply, consLp_succ]
  · rw [Subsingleton.elim i 0, finIsolateEquivProd_zero_snd_apply, consLp_zero]

/-- Any element of `ES(ℝ, 1)` is the L² promotion of its constant value at `0`. -/
lemma es_one_ext (first : ES(ℝ, 1)) : first = WithLp.toLp 2 (fun _ : Fin 1 ↦ first 0) :=
  PiLp.ext fun i ↦ by rw [Subsingleton.elim i 0]

/-- Inversion identity: `(finIsolateEquivProd ℝ 0).symm (rest, first) = consLp (first 0) rest`. -/
lemma finIsolateEquivProd_zero_symm_apply {n : ℕ} (rest : ES(ℝ, n)) (first : ES(ℝ, 1)) :
    (EuclideanSpace.finIsolateEquivProd ℝ (0 : Fin (n + 1))).symm (rest, first) =
      consLp (first 0) rest := by
  apply (EuclideanSpace.finIsolateEquivProd ℝ (0 : Fin (n + 1))).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, finIsolateEquivProd_zero_consLp, ← es_one_ext first]

/-- The measurable equivalence from `ES(ℝ, 1)` to `ℝ` given by its unique coordinate. -/
noncomputable def esOneEquiv : ES(ℝ, 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

/-- `esOneEquiv y = y 0`. -/
@[simp] lemma esOneEquiv_apply (y : ES(ℝ, 1)) : esOneEquiv y = y 0 := rfl

/-- The equivalence `esOneEquiv` preserves volume. -/
lemma measurePreserving_esOneEquiv : MeasurePreserving esOneEquiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp _)

/-- The integral over the `(n+1)`-dimensional scaled simplex as an iterated integral
over its first coordinate and the remaining `n` coordinates. -/
theorem dirichlet_peel (n : ℕ) (a : ℕ) (e : Fin (n + 1) → ℕ) (s : ℝ) :
    (∫ t in 𝓡(n + 1, s), (s - ∑ i, t i) ^ a * ∏ i, (t i) ^ (e i)) =
      ∫ x in Set.Ioo (0 : ℝ) s, (x ^ (e 0)) *
        (∫ t' in 𝓡(n, s - x), ((s - x) - ∑ j, t' j) ^ a *
          ∏ j, (t' j) ^ (e j.succ)) := by
  classical
  set F : ES(ℝ, n + 1) → ℝ := fun t ↦ (s - ∑ i, t i) ^ a * ∏ i, (t i) ^ (e i) with hF
  set eqv : ES(ℝ, n + 1) ≃ᵐ ES(ℝ, n) × ES(ℝ, 1) :=
    (EuclideanSpace.finIsolateEquivProd ℝ (0 : Fin (n + 1))).toHomeomorph.toMeasurableEquiv
  have hmp_symm :
      MeasurePreserving eqv.symm (volume.prod volume) (volume : Measure (ES(ℝ, n + 1))) :=
    measurePreserving_symm_finIsolateEquivProd (0 : Fin (n + 1))
  rw [← integral_indicator EuclideanSpace.isClosed_scaledStdSimplex.measurableSet]
  rw [← MeasurePreserving.integral_comp' hmp_symm]
  have hInt : Integrable (𝓡(n + 1, s).indicator F)
      (volume : Measure (ES(ℝ, n + 1))) := by
    apply IntegrableOn.integrable_indicator _
      EuclideanSpace.isClosed_scaledStdSimplex.measurableSet
    apply ContinuousOn.integrableOn_compact EuclideanSpace.isCompact_scaledStdSimplex
    rw [hF]
    exact Continuous.continuousOn (by fun_prop)
  have hIntComp : Integrable (fun z : ES(ℝ, n) × ES(ℝ, 1) ↦
      𝓡(n + 1, s).indicator F (eqv.symm z)) (volume.prod volume) :=
    (hmp_symm.integrable_comp hInt.aestronglyMeasurable).mpr hInt
  rw [integral_prod _ hIntComp]
  have hcons : ∀ (rest : ES(ℝ, n)) (first : ES(ℝ, 1)),
      eqv.symm (rest, first) = consLp (first 0) rest := fun rest first ↦
    finIsolateEquivProd_zero_symm_apply rest first
  simp_rw [hcons]
  have hInt' : Integrable (fun z : ES(ℝ, n) × ES(ℝ, 1) ↦
        𝓡(n + 1, s).indicator F (consLp (z.2 0) z.1))
      (volume.prod volume) := by
    convert hIntComp using 1
    funext z
    exact congrArg _ (hcons z.1 z.2).symm
  have hstep : (∫ (rest : ES(ℝ, n)), ∫ (first : ES(ℝ, 1)),
                  𝓡(n + 1, s).indicator F (consLp (first 0) rest)) =
             (∫ (first : ES(ℝ, 1)), ∫ (rest : ES(ℝ, n)),
                  𝓡(n + 1, s).indicator F
                    (consLp (first 0) rest)) := by
    rw [← integral_prod _ hInt', ← integral_prod_symm _ hInt']
  rw [hstep]
  simp_rw [show ∀ (first : ES(ℝ, 1)), first 0 = esOneEquiv first from fun _ ↦ rfl]
  rw [measurePreserving_esOneEquiv.integral_comp' (fun x ↦ ∫ (rest : ES(ℝ, n)),
    𝓡(n + 1, s).indicator F (consLp x rest))]
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  have hN : volume ({0, s} : Set ℝ) = 0 :=
    Set.Countable.measure_zero (Set.countable_insert.mpr (Set.countable_singleton s)) _
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({0, s} : Set ℝ) := by
    rw [ae_iff]
    convert hN using 2
    ext x; push Not; rfl
  filter_upwards [hae] with x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  obtain ⟨hx0, hxs⟩ := hx
  by_cases hxpos : 0 ≤ x
  · have hxpos' : 0 < x := lt_of_le_of_ne hxpos (Ne.symm hx0)
    rw [hF, dirichlet_peel_section n a e s x hxpos]
    by_cases hxlt : x < s
    · rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hxpos', hxlt⟩)]
    · push Not at hxlt
      have hxgt : s < x := lt_of_le_of_ne hxlt (Ne.symm hxs)
      rw [Set.indicator_of_notMem (by simp only [Set.mem_Ioo, not_and, not_lt]; intro _; linarith)]
      rw [scaledStdSimplex_empty_of_neg n (s - x) (by linarith)]
      simp
  · push Not at hxpos
    rw [hF, dirichlet_peel_section_neg n a e s x hxpos]
    rw [Set.indicator_of_notMem (by simp only [Set.mem_Ioo, not_and, not_lt]; intro h; linarith)]

/-- For `s ≥ 0`, `∫_{EuclideanSpace.scaledStdSimplex k s} (s - ∑ x_i)^a · ∏ x_i^{e_i} dx =
s^(k+a+∑e_i) · a!·∏e_i! / (k+a+∑e_i)!`. -/
theorem dirichlet_scaled (k : ℕ) (a : ℕ) (e : Fin k → ℕ) (s : ℝ) (hs : 0 ≤ s) :
    (∫ t in 𝓡(k, s), (s - ∑ i, t i) ^ a * ∏ i, (t i) ^ (e i)) =
      s ^ (k + a + ∑ i, e i) * (a ! * ∏ i, (e i)! : ℝ) /
        (k + a + ∑ i, e i)! := by
  induction k generalizing a s with
  | zero =>
    have hregion : 𝓡(0, s) = (Set.univ : Set (ES(ℝ, 0))) := by
      ext t
      simp [EuclideanSpace.scaledStdSimplex, hs]
    rw [hregion]
    simp only [Fin.sum_univ_zero, Fin.prod_univ_zero, sub_zero, mul_one, Nat.add_zero,
      Nat.zero_add, Nat.cast_one]
    rw [setIntegral_univ, integral_const, volumeReal_univ_euclideanSpace_zero, one_smul]
    have hfac : (a ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos a).ne'
    rw [mul_div_assoc, div_self hfac, mul_one]
  | succ n ih =>
    set e' : Fin n → ℕ := fun j ↦ e j.succ with he'
    set Se : ℕ := ∑ j, e' j with hSe
    rw [dirichlet_peel n a e s]
    have hcongr : (∫ x in Set.Ioo (0 : ℝ) s, (x ^ (e 0)) *
        (∫ t' in 𝓡(n, s - x), ((s - x) - ∑ j, t' j) ^ a *
          ∏ j, (t' j) ^ (e j.succ))) = ∫ x in Set.Ioo (0 : ℝ) s,
          (a ! * ∏ j, (e' j)! : ℝ) / (n + a + Se)! *
          ((s - x) ^ (n + a + Se) * x ^ (e 0)) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      simp only [Set.mem_Ioo] at hx
      have hsx : (0 : ℝ) ≤ s - x := by linarith [hx.2]
      have hinner : (∫ t' in 𝓡(n, s - x), ((s - x) - ∑ j, t' j) ^ a *
          ∏ j, (t' j) ^ (e j.succ)) =
          (s - x) ^ (n + a + Se) * (a ! * ∏ j, (e' j)! : ℝ) /
            (n + a + Se)! := by
        rw [hSe]
        exact ih a e' (s - x) hsx
      simp only
      rw [hinner]
      ring
    rw [hcongr, integral_const_mul, betaIntegralNat (n + a + Se) (e 0) s hs]
    have hsum : ∑ i, e i = e 0 + Se := by
      rw [hSe, he', Fin.sum_univ_succ]
    have hprod : ∏ i, (e i)! = (e 0)! * ∏ j, (e' j)! := by
      rw [he', Fin.prod_univ_succ]
    have hexp : (n + a + Se) + (e 0) + 1 = n + 1 + a + (e 0 + Se) := by ring
    rw [hsum, hprod, hexp]
    have hfac : ((n + a + Se)! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hfac2 : ((n + 1 + a + (e 0 + Se))! : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos _).ne'
    push_cast
    field_simp

/-- The integral of `(1 - ∑ x_i)^a · ∏ x_i^{e i}` over
`𝓡 k ⊆ EuclideanSpace ℝ (Fin k)` equals
`a! · ∏ (e i)! / (k + a + ∑ e i)!`. -/

theorem dirichlet_integral (k : ℕ) (a : ℕ) (e : Fin k → ℕ) :
    (∫ x in 𝓡 k, (1 - ∑ i, x i) ^ a * ∏ i, (x i) ^ (e i)) =
      (a ! * ∏ i, (e i)! : ℝ) / (k + a + ∑ i, e i)! := by
  simpa using dirichlet_scaled k a e 1 (by norm_num)

end EuclideanSpace

end

open scoped BigOperators PrimeGaps
open Finset MeasureTheory EuclideanSpace

local notation "ES(" 𝕜:65 ", " k:65 ")" => EuclideanSpace 𝕜 (Fin k)

section

namespace PrimeGaps

/-- The factorial formula for the images under `Rk_integral` of
`(1 - ∑ tᵢ)^a · (∑ tᵢ²)^b`. -/
def IsFactorialMoment {k : ℕ} (Rk_integral : (ES(ℝ, k) → ℝ) → ℝ) (G : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a' b' : ℕ), Rk_integral (fun t ↦ (1 - ∑ i, t i) ^ a' * (∑ i, (t i) ^ 2) ^ b') =
      (a' ! : ℝ) * (G b' 2 k : ℝ) / ((k + a' + 2 * b')! : ℝ)

end PrimeGaps

namespace IntegrationFormula

open PrimeGaps

/-- Block weight `(2 b)! / b!`. -/
def blockWeight (bi : ℕ) : ℕ := (2 * bi)! / bi !

/-- Natural division distributes over a product of exact quotients:
`∏ i ∈ s, f i / g i = (∏ i ∈ s, f i) / ∏ i ∈ s, g i` when `g i ∣ f i` on `s`. -/
lemma prod_div {α} (s : Finset α) (f g : α → ℕ) (h : ∀ i ∈ s, g i ∣ f i) :
    ∏ i ∈ s, f i / g i = (∏ i ∈ s, f i) / (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
        ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)),
        Nat.div_mul_div_comm (h a (Finset.mem_insert_self a s))
          (Finset.prod_dvd_prod_of_dvd g f (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))]

/-- `(B / Q) * R = B * (R / Q)` in `ℕ`, given `Q ∣ B` and `Q ∣ R`. -/
lemma per_div (Q R B : ℕ) (hQb : Q ∣ B) (hQR : Q ∣ R) : (B / Q) * R = B * (R / Q) := by
  rw [Nat.mul_comm (B / Q) R, ← Nat.mul_div_assoc _ hQb, Nat.mul_comm R B, Nat.mul_div_assoc _ hQR]

/-- `maynardG b 2 k` as a factorial-weighted sum over `piAntidiag`. -/
lemma Gbj_bfact (k b : ℕ) : maynardG b 2 k =
      b ! * ∑ v ∈ (univ : Finset (Fin k)).piAntidiag b, ∏ i, blockWeight (v i) := by
  unfold maynardG blockWeight
  rw [Finset.piAntidiag_univ_fin_eq_antidiagonalTuple]

/-- The multinomial form of `maynardG`:
`∑_{v ∈ piAntidiag b} (b! / ∏ᵢ (vᵢ)!) * ∏ᵢ (2 vᵢ)! = maynardG b 2 k`. -/
lemma key_nat (k b : ℕ) : (∑ v ∈ (univ : Finset (Fin k)).piAntidiag b,
        (b ! / ∏ i, (v i)!) * ∏ i, (2 * v i)!) = maynardG b 2 k := by
  rw [Gbj_bfact k b, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hsum : ∑ i, v i = b := by have := (mem_piAntidiag.mp hv).1; simpa using this
  have hQb : (∏ i, (v i)!) ∣ b ! := by
    have := Nat.prod_factorial_dvd_factorial_sum (univ : Finset (Fin k)) v
    simpa [hsum] using this
  have hQR : (∏ i, (v i)!) ∣ ∏ i, (2 * v i)! :=
    Finset.prod_dvd_prod_of_dvd _ _ (fun i _ ↦ Nat.factorial_dvd_factorial (by omega))
  have hW : ∏ i, blockWeight (v i) = (∏ i, (2 * v i)!) / (∏ i, (v i)!) := by
    simp only [blockWeight]
    exact prod_div _ (fun i ↦ (2 * v i)!) (fun i ↦ (v i)!)
      (fun i _ ↦ Nat.factorial_dvd_factorial (by omega))
  rw [hW]
  exact per_div _ _ _ hQb hQR

/-- On the L² simplex `𝓡 k`, the polynomial
`(1 - ∑ tᵢ)^a · (∑ tᵢ²)^b` integrates to `a! · G_{b,2}(k) / (k + a + 2b)!`. -/
theorem lem_integration_formula_real (k : ℕ) (a b : ℕ) :
    (∫ t in 𝓡 k, (1 - ∑ i, t i) ^ a * (∑ i, (t i) ^ 2) ^ b) =
      (a ! : ℝ) * (maynardG b 2 k : ℝ) / ((k + a + 2 * b)! : ℝ) := by
  have hcpt : IsCompact (𝓡 k) := EuclideanSpace.isCompact_scaledStdSimplex
  have hexp : ∀ t : ES(ℝ, k),
      (1 - ∑ i, t i) ^ a * (∑ i, (t i) ^ 2) ^ b = ∑ v ∈ (univ : Finset (Fin k)).piAntidiag b,
            (((b ! / ∏ i, (v i)! : ℕ) : ℝ) *
              ((1 - ∑ i, t i) ^ a * ∏ i, (t i) ^ (2 * v i))) := by
    intro t
    rw [PrimeGaps.lem_multinomial_Pj k (fun i ↦ t i) 2 b, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ ↦ by ring)
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun v _ ↦
        ContinuousOn.integrableOn_compact hcpt (by fun_prop))]
  have hstep : ∀ v ∈ (univ : Finset (Fin k)).piAntidiag b, (∫ t in 𝓡 k,
          ((b ! / ∏ i, (v i)! : ℕ) : ℝ) *
            ((1 - ∑ i, t i) ^ a * ∏ i, (t i) ^ (2 * v i))) =
      ((b ! / ∏ i, (v i)! : ℕ) : ℝ) *
          ((a ! : ℝ) * (∏ i, ((2 * v i)! : ℝ)) /
            ((k + a + 2 * b)! : ℝ)) := by
    intro v hv
    have hsum : ∑ i, v i = b := by simpa using (mem_piAntidiag.mp hv).1
    rw [integral_const_mul, dirichlet_integral k a (fun i ↦ 2 * v i)]
    have he : (k + a + ∑ i, 2 * v i) = k + a + 2 * b := by rw [← Finset.mul_sum, hsum]
    rw [he, Nat.cast_prod]
  rw [Finset.sum_congr rfl hstep]
  have hcast : (∑ v ∈ (univ : Finset (Fin k)).piAntidiag b,
      ((b ! / ∏ i, (v i)! : ℕ) : ℝ) * ∏ i, ((2 * v i)! : ℝ)) =
      ((maynardG b 2 k : ℕ) : ℝ) := by
    rw [← key_nat k b]; push_cast; rfl
  rw [← hcast, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl (fun v _ ↦ by ring)

end IntegrationFormula

namespace PrimeGaps

/-- The factorial formula `IsFactorialMoment` for integration over the L² simplex `𝓡 k`. -/

theorem lem_integration_formula (k : ℕ) : IsFactorialMoment (fun f ↦ ∫ t in 𝓡 k, f t) maynardG :=
  fun a b ↦ IntegrationFormula.lem_integration_formula_real k a b

end PrimeGaps

end

section

namespace PrimeGaps

/-- For `k ≥ 2` and nonnegative integers
`a, c`, `∫_{𝓡_{k-1}} (1 − ∑ tᵢ)^a · (∑ tᵢ²)^c dt = a! / (k+a+2c−1)! · G_{c,2}(k − 1)`,
where the integral is over `𝓡_{k-1} ⊆ EuclideanSpace ℝ (Fin (k-1))`. -/

theorem lem_integration_prime (k : ℕ) (hk : 2 ≤ k) (a c : ℕ) :
    (∫ t in 𝓡 (k - 1), (1 - ∑ i, t i) ^ a * (∑ i, (t i) ^ 2) ^ c) =
      (a ! : ℝ) / ((k + a + 2 * c - 1)! : ℝ) * (maynardG c 2 (k - 1) : ℝ) := by
  rw [IntegrationFormula.lem_integration_formula_real (k - 1) a c,
    show (k - 1) + a + 2 * c = k + a + 2 * c - 1 by omega]
  ring

/-- The integral of the square of a finite combination of continuous functions over a compact set
is the double sum of the pairwise integrals. -/
theorem setIntegral_sq_sum {k : ℕ} {ι : Type*} [Fintype ι]
    {s : Set (EuclideanSpace ℝ (Fin k))} (hs : IsCompact s) (c : ι → ℝ)
    (f : ι → EuclideanSpace ℝ (Fin k) → ℝ) (hf : ∀ i, Continuous (f i)) :
    (∫ x in s, (∑ i, c i * f i x) ^ 2) =
      ∑ i, ∑ j, c i * c j * ∫ x in s, f i x * f j x := by
  have hint : ∀ i j, MeasureTheory.IntegrableOn
      (fun x ↦ (c i * f i x) * (c j * f j x)) s := fun i j ↦
    ((continuous_const.mul (hf i)).mul
      (continuous_const.mul (hf j))).continuousOn.integrableOn_compact hs
  rw [show (fun x : EuclideanSpace ℝ (Fin k) ↦ (∑ i, c i * f i x) ^ 2) =
      fun x ↦ ∑ i, ∑ j, (c i * f i x) * (c j * f j x) by
    funext x
    rw [sq, Finset.sum_mul_sum]]
  rw [MeasureTheory.integral_finsetSum _
    (fun i _ ↦ MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ (fun j _ ↦ hint i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun x : EuclideanSpace ℝ (Fin k) ↦ (c i * f i x) * (c j * f j x)) =
      fun x ↦ (c i * c j) * (f i x * f j x) by
    funext x
    ring]
  rw [MeasureTheory.integral_const_mul]

end PrimeGaps

end
end

/- PrimeGapsTheory.Variational.SmoothApprox -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/














/-!
# Smooth approximation on the simplex

Constructs smooth cutoffs on a simplex and smooth approximations to bounded square-integrable
functions supported there.

## Main definitions

* `RkEps`: The simplex obtained by imposing an epsilon margin on every boundary inequality.
* `simplexPi`: The standard simplex in a finite real product.

## Main results

* `exists_smooth_simplex_cutoff`: Gives a smooth simplex cutoff with a truncation bound.
* `smooth_L2_approx_on_simplex`: Approximates bounded square-integrable functions by smooth
  simplex-supported functions.
-/


open scoped Manifold

open MeasureTheory Set EuclideanSpace
open scoped PrimeGaps

namespace PrimeGaps

/-- Every coordinate of a point of `𝓡 k` lies in `[0,1]`: it is nonnegative, and it is bounded by
the sum of the coordinates, which is at most `1`. -/
lemma coord_mem_Icc_of_mem_R {k : ℕ} {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ 𝓡 k) (i : Fin k) :
    x.ofLp i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [EuclideanSpace.mem_scaledStdSimplex_iff] at hx
  obtain ⟨hnn, hsum⟩ := hx
  refine ⟨hnn i, ?_⟩
  have hle : x.ofLp i ≤ ∑ j, x.ofLp j := Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)
  linarith

/-- The inner `ε`-shrunken simplex `{ t : t_i ≥ ε for all i, ∑ t_i ≤ 1 - ε }`. -/
def RkEps (k : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {x | (∀ i, ε ≤ x i) ∧ (∑ i, x i) ≤ 1 - ε}

/-- The pi-Lebesgue standard simplex over `Fin n → ℝ`. -/
def simplexPi (n : ℕ) (a : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ a}

/-- `simplexPi n a` is measurable, being an intersection of closed half-spaces. -/
lemma measurableSet_simplexPi (n : ℕ) (a : ℝ) : MeasurableSet (simplexPi n a) := by
  have h1 : MeasurableSet (⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i}) := MeasurableSet.iInter fun i ↦
    measurableSet_le measurable_const (measurable_pi_apply i)
  have h2 : MeasurableSet {x : Fin n → ℝ | (∑ i, x i) ≤ a} :=
    measurableSet_le (Finset.measurable_sum _ (fun i _ ↦ measurable_pi_apply i)) measurable_const
  have : simplexPi n a =
      (⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i}) ∩ {x : Fin n → ℝ | (∑ i, x i) ≤ a} := by
    ext x; simp only [simplexPi, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [this]; exact h1.inter h2

section

open scoped Nat

/-- Exact volume of the pi-Lebesgue simplex for `a ≥ 0`. -/
lemma simplexPi_volume (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    volume (simplexPi n a) = ENNReal.ofReal (a ^ n / (n ! : ℝ)) := by
  induction n generalizing a with
  | zero =>
    have huniv : simplexPi 0 a = Set.univ := by
      ext x
      simp only [simplexPi, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨fun i ↦ i.elim0, ?_⟩
      simpa using ha
    rw [huniv]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ENNReal.ofReal_one]
    rw [volume_pi]
    exact Measure.pi_empty_univ _
  | succ n ih =>
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0 with he
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) (0 : Fin (n + 1))
    have hsymm (t : ℝ) (y : Fin n → ℝ) : e.symm (t, y) = Fin.cons t y := by
      rw [show e.symm (t, y) = Fin.insertNth 0 t y from rfl, Fin.insertNth_zero']
    have himg : e '' simplexPi (n + 1) a =
        {p : ℝ × (Fin n → ℝ) | 0 ≤ p.1 ∧ (∀ j, 0 ≤ p.2 j) ∧ p.1 + ∑ j, p.2 j ≤ a} := by
      ext ⟨t, y⟩
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, hxe⟩
        have hxx : x = e.symm (t, y) := by rw [← hxe]; exact (e.symm_apply_apply x).symm
        rw [hxx, hsymm] at hx
        simpa only [simplexPi, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero,
          Fin.cons_succ, Fin.sum_univ_succ, and_assoc] using hx
      · intro hp
        refine ⟨e.symm (t, y), ?_, ?_⟩
        · rw [hsymm]
          simpa only [simplexPi, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero,
            Fin.cons_succ, Fin.sum_univ_succ, and_assoc] using hp
        · exact e.apply_symm_apply (t, y)
    have hmeasS : MeasurableSet (simplexPi (n + 1) a) := measurableSet_simplexPi (n + 1) a
    have hmeasImg : MeasurableSet (e '' simplexPi (n + 1) a) := e.measurableSet_image.mpr hmeasS
    have hstep1 : volume (simplexPi (n + 1) a) =
        (volume.prod (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)))
            (e '' simplexPi (n + 1) a) := by
      rw [volume_pi, ← hmp.measure_preimage hmeasImg.nullMeasurableSet]
      congr 1
      rw [Set.preimage_image_eq _ e.injective]
    rw [hstep1, Measure.prod_apply hmeasImg]
    have hslice : ∀ t : ℝ, (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))
            (Prod.mk t ⁻¹' (e '' simplexPi (n + 1) a)) = (Set.Icc (0 : ℝ) a).indicator
              (fun t ↦ ENNReal.ofReal ((a - t) ^ n / (n ! : ℝ))) t := by
      intro t
      have hpre : Prod.mk t ⁻¹' (e '' simplexPi (n + 1) a) =
          {y : Fin n → ℝ | 0 ≤ t ∧ (∀ j, 0 ≤ y j) ∧ t + ∑ j, y j ≤ a} := by
        rw [himg]; ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [hpre]
      by_cases ht0 : 0 ≤ t
      · by_cases hta : t ≤ a
        · have hslice_eq : {y : Fin n → ℝ | 0 ≤ t ∧ (∀ j, 0 ≤ y j) ∧ t + ∑ j, y j ≤ a} =
              simplexPi n (a - t) := by
            ext y
            simp only [simplexPi, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨_, hy, hs⟩; exact ⟨hy, by linarith⟩
            · rintro ⟨hy, hs⟩; exact ⟨ht0, hy, by linarith⟩
          rw [hslice_eq, ← volume_pi, ih (a - t) (by linarith)]
          rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ht0, hta⟩)]
        · have hempty : {y : Fin n → ℝ | 0 ≤ t ∧ (∀ j, 0 ≤ y j) ∧ t + ∑ j, y j ≤ a} = ∅ := by
            ext y
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro _ hy
            have : (0 : ℝ) ≤ ∑ j, y j := Finset.sum_nonneg (fun j _ ↦ hy j)
            linarith
          rw [hempty, measure_empty, Set.indicator_of_notMem]
          simp only [Set.mem_Icc, not_and, not_le]; intro _; linarith
      · have hempty : {y : Fin n → ℝ | 0 ≤ t ∧ (∀ j, 0 ≤ y j) ∧ t + ∑ j, y j ≤ a} = ∅ := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro h; exact absurd h ht0
        rw [hempty, measure_empty, Set.indicator_of_notMem]
        simp only [Set.mem_Icc, not_and, not_le]; intro h; exact absurd h ht0
    simp_rw [hslice]
    have hmeasIcc : MeasurableSet (Set.Icc (0 : ℝ) a) := measurableSet_Icc
    rw [lintegral_indicator hmeasIcc]
    set g : ℝ → ℝ := fun t ↦ (a - t) ^ n / (n ! : ℝ) with hg
    have hcont : Continuous g := ((continuous_const.sub continuous_id).pow n).div_const _
    have hintg : IntegrableOn g (Set.Icc (0 : ℝ) a) volume := hcont.integrableOn_Icc
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) a)] g := by
      filter_upwards [ae_restrict_mem hmeasIcc] with x hx
      simp only [hg]
      have : (0 : ℝ) ≤ a - x := by
        rw [Set.mem_Icc] at hx; linarith [hx.2]
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hintg hnn]
    congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha]
    have hpow : ∫ x in (0 : ℝ)..a, (a - x) ^ n = a ^ (n + 1) / (n + 1) := by
      rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ n) a]
      simp only [sub_self, sub_zero]
      rw [integral_pow]
      simp
    calc ∫ x in (0 : ℝ)..a, g x = (∫ x in (0 : ℝ)..a, (a - x) ^ n) / (n ! : ℝ) := by
          simp only [hg]; rw [intervalIntegral.integral_div]
      _ = (a ^ (n + 1) / (n + 1)) / (n ! : ℝ) := by rw [hpow]
      _ = a ^ (n + 1) / ((n + 1)! : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          field_simp

end

/-- The Lebesgue volume of the standard simplex `𝓡 k` is at most `1 / k!`. -/
lemma R_volume_le (k : ℕ) : (volume (𝓡 k)).toReal ≤ 1 / (k.factorial : ℝ) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
  set phiWeight := (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm with hphiWeight
  have hpre : 𝓡 k = phiWeight ⁻¹' (simplexPi k 1) := by
    ext x
    rw [EuclideanSpace.mem_scaledStdSimplex_iff]
    simp only [simplexPi, Set.mem_preimage, Set.mem_ofPred_eq]
    rfl
  have hvol : volume (𝓡 k) = volume (simplexPi k 1) := by
    rw [hpre]
    exact hmp.measure_preimage (measurableSet_simplexPi k 1).nullMeasurableSet
  rw [hvol, simplexPi_volume k 1 (by norm_num), ENNReal.toReal_ofReal (by positivity)]
  simp only [one_pow, le_refl]

open scoped Nat

open scoped Pointwise in
/-- The volume of `RkEps k ε` is `(1 - (k + 1) * ε) ^ k` times the volume of `𝓡 k`. -/
lemma RkEps_volume (k : ℕ) (ε : ℝ) (hc : 0 ≤ 1 - (k + 1) * ε) :
    volume (RkEps k ε) = ENNReal.ofReal ((1 - (k + 1) * ε) ^ k) * volume (𝓡 k) := by
  set c : ℝ := 1 - (k + 1) * ε with hcdef
  set v : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun _ ↦ ε) with hvdef
  have hcnn : 0 ≤ c := hc
  have hvcoord : ∀ i, v i = ε := fun i ↦ rfl
  have hset : RkEps k ε = (fun x : EuclideanSpace ℝ (Fin k) ↦ v + c • x) '' 𝓡 k := by
    ext z
    simp only [RkEps, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz1, hz2⟩
      by_cases hc0 : c = 0
      · refine ⟨0, EuclideanSpace.mem_scaledStdSimplex_iff.mpr
          ⟨fun i ↦ le_refl 0, by simp⟩, ?_⟩
        rw [hc0]
        simp only [zero_smul, add_zero]
        have hkε : (k : ℝ) * ε = 1 - ε := by
          have : (↑k + 1) * ε = 1 := by linarith [hc0, hcdef]
          nlinarith [this]
        have hsumge : (k : ℝ) * ε ≤ ∑ i, z i :=
          calc (k : ℝ) * ε = ∑ _ : Fin k, ε := by
                rw [Finset.sum_const]; simp [mul_comm]
            _ ≤ ∑ i, z i := Finset.sum_le_sum (fun i _ ↦ hz1 i)
        have hsumeq : ∑ i, z i = (k : ℝ) * ε := le_antisymm (by linarith [hz2, hkε]) hsumge
        have hzeq : ∀ i, z i = ε := by
          intro i
          by_contra hne
          have hlt : ε < z i := lt_of_le_of_ne (hz1 i) (Ne.symm hne)
          have : (k : ℝ) * ε < ∑ i, z i :=
            calc (k : ℝ) * ε = ∑ _ : Fin k, ε := by rw [Finset.sum_const]; simp [mul_comm]
              _ < ∑ j, z j := by
                  exact Finset.sum_lt_sum (fun j _ ↦ hz1 j) ⟨i, Finset.mem_univ i, hlt⟩
          linarith [hsumeq]
        ext i
        rw [hvcoord i, hzeq i]
      · have hcpos : 0 < c := lt_of_le_of_ne hcnn (Ne.symm hc0)
        refine ⟨c⁻¹ • (z - v), EuclideanSpace.mem_scaledStdSimplex_iff.mpr ⟨?_, ?_⟩, ?_⟩
        · intro i
          simp only [PiLp.smul_apply, PiLp.sub_apply, hvcoord, smul_eq_mul]
          have : ε ≤ z i := hz1 i
          have hnn2 : 0 ≤ z i - ε := by linarith
          positivity
        · simp only [PiLp.smul_apply, PiLp.sub_apply, hvcoord, smul_eq_mul]
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const]
          simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [inv_mul_le_iff₀ hcpos]
          have hsum : ∑ i, z i ≤ 1 - ε := hz2
          have : (k : ℝ) * ε + c = 1 - ε := by rw [hcdef]; ring
          nlinarith [hsum, this]
        · ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hvcoord, smul_eq_mul]
          field_simp
          ring
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx1, hx2⟩ := EuclideanSpace.mem_scaledStdSimplex_iff.mp hx
      refine ⟨?_, ?_⟩
      · intro i
        simp only [PiLp.add_apply, PiLp.smul_apply, hvcoord, smul_eq_mul]
        have : 0 ≤ c * x i := mul_nonneg hcnn (hx1 i)
        linarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, hvcoord, smul_eq_mul]
        rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum]
        simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hcx : c * ∑ i, x i ≤ c * 1 := mul_le_mul_of_nonneg_left hx2 hcnn
        have : (k : ℝ) * ε + c = 1 - ε := by rw [hcdef]; ring
        nlinarith [hcx, this]
  rw [hset]
  have himg2 : (fun x : EuclideanSpace ℝ (Fin k) ↦ v + c • x) '' 𝓡 k = v +ᵥ (c • 𝓡 k) := by
    ext z
    simp only [Set.mem_image, Set.mem_vadd_set, Set.mem_smul_set, vadd_eq_add]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨c • x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [himg2, measure_vadd, Measure.addHaar_smul_of_nonneg volume hcnn (𝓡 k),
    finrank_euclideanSpace, Fintype.card_fin]

/-- For integers `k ≥ 2`, `k * (k + 1) / k! ≤ 2 * k`, equivalently `(k+1)/(k-1)! ≤ 2k`. -/
lemma factorial_arith_bound (k : ℕ) (hk : 2 ≤ k) :
    (k : ℝ) * (k + 1) / (k ! : ℝ) ≤ 2 * k := by
  have hfac_pos : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hfac_pos]
  have hk_le : (k : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast Nat.self_le_factorial k
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith [hk_le, hk2]

/-- For `k ≥ 2` and `ε ∈ (0, 1/(2k))` there is a smooth function `χ` valued in `[0,1]` that equals
`1` on the inner simplex `R_k^(ε)`, vanishes outside `R_k`, and truncates any bounded measurable
`G` (with `|G| ≤ M` on `R_k`) with squared `L²` error at most `M² · vol(R_k \ R_k^(ε)) ≤ M² · 2kε`.
-/

theorem exists_smooth_simplex_cutoff (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε)
    (hε2 : ε < 1 / (2 * k)) :
    ∃ χ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ t, χ t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t ∈ RkEps k ε, χ t = 1) ∧
      (∀ t ∉ 𝓡 k, χ t = 0) ∧
      (∀ (G : EuclideanSpace ℝ (Fin k) → ℝ) (M : ℝ), Measurable G → 0 ≤ M → (∀ t ∈ 𝓡 k, |G t| ≤ M) →
        (∫ t in 𝓡 k, (G t - G t * χ t) ^ 2) ≤ M ^ 2 * (volume (𝓡 k \ RkEps k ε)).toReal ∧
          M ^ 2 * (volume (𝓡 k \ RkEps k ε)).toReal ≤ M ^ 2 * (2 * k * ε)) := by
  have hcoord : ∀ i : Fin k, Continuous (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hsum : Continuous (fun x : EuclideanSpace ℝ (Fin k) ↦ ∑ i, x i) :=
    continuous_finsetSum _ (fun i _ ↦ hcoord i)
  have hclosedEps : IsClosed (RkEps k ε) := by
    have h1 : IsClosed (⋂ i : Fin k, {x : EuclideanSpace ℝ (Fin k) | ε ≤ x i}) :=
      isClosed_iInter (fun i ↦ isClosed_le continuous_const (hcoord i))
    have h2 : IsClosed {x : EuclideanSpace ℝ (Fin k) | (∑ i, x i) ≤ 1 - ε} :=
      isClosed_le hsum continuous_const
    have : RkEps k ε = (⋂ i : Fin k, {x : EuclideanSpace ℝ (Fin k) | ε ≤ x i}) ∩
          {x : EuclideanSpace ℝ (Fin k) | (∑ i, x i) ≤ 1 - ε} := by
      ext x
      simp only [RkEps, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [this]
    exact h1.inter h2
  have hclosedRk : IsClosed (𝓡 k) := isClosed_scaledStdSimplex
  have hsub : RkEps k ε ⊆ interior (𝓡 k) := by
    set U : Set (EuclideanSpace ℝ (Fin k)) :=
      (⋂ i : Fin k, {x | 0 < x i}) ∩ {x | (∑ i, x i) < 1} with hU
    have hUopen : IsOpen U :=
      (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (hcoord i)).inter
        (isOpen_lt hsum continuous_const)
    have hUsub : U ⊆ 𝓡 k := by
      intro x hx
      simp only [hU, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hx
      exact EuclideanSpace.mem_scaledStdSimplex_iff.mpr ⟨fun i ↦ (hx.1 i).le, hx.2.le⟩
    have hEpsU : RkEps k ε ⊆ U := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := hx
      simp only [hU, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun i ↦ lt_of_lt_of_le hε (hx1 i), ?_⟩
      have : (∑ i, x i) ≤ 1 - ε := hx2
      linarith
    calc RkEps k ε ⊆ U := hEpsU
      _ = interior U := (hUopen.interior_eq).symm
      _ ⊆ interior (𝓡 k) := interior_mono hUsub
  have hdisj : Disjoint (interior (𝓡 k))ᶜ (RkEps k ε) := by
    rwa [Set.disjoint_compl_left_iff_subset]
  obtain ⟨f, hf0, hf1, hfIcc⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
      (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin k)))) (n := (⊤ : ℕ∞))
      (isOpen_interior.isClosed_compl) hclosedEps hdisj
  refine ⟨⇑f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← contMDiff_iff_contDiff]
    exact f.contMDiff
  · exact hfIcc
  · exact fun t ht ↦ hf1.self_of_nhdsSet t ht
  · intro t ht
    have hmem : t ∈ (interior (𝓡 k))ᶜ := by
      simp only [Set.mem_compl_iff]
      exact fun hc ↦ ht (interior_subset hc)
    exact hf0.self_of_nhdsSet t hmem
  · have hmeasRk : MeasurableSet (𝓡 k) := hclosedRk.measurableSet
    have hmeasEps : MeasurableSet (RkEps k ε) := hclosedEps.measurableSet
    have hRkball : 𝓡 k ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 := by
      intro x hx
      obtain ⟨hx0, hxs⟩ := EuclideanSpace.mem_scaledStdSimplex_iff.mp hx
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [EuclideanSpace.norm_eq, show (1 : ℝ) = √1 by simp]
      apply Real.sqrt_le_sqrt
      calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ i, x i := by
            apply Finset.sum_le_sum
            intro i _
            rw [Real.norm_eq_abs, sq_abs]
            have hxi : 0 ≤ x i := hx0 i
            have hxile : x i ≤ 1 := by
              have : x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ ↦ hx0 j) (Finset.mem_univ i)
              linarith
            nlinarith [hxi, hxile]
        _ ≤ 1 := hxs
    have hvolRk_lt : volume (𝓡 k) < ⊤ := by
      have : volume (𝓡 k) ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
        measure_mono hRkball
      exact lt_of_le_of_lt this (measure_closedBall_lt_top)
    have hvolRk_ne : volume (𝓡 k) ≠ ⊤ := ne_of_lt hvolRk_lt
    have hvolbound : (volume (𝓡 k \ RkEps k ε)).toReal ≤ 2 * k * ε := by
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : (0 : ℕ) < k)
      have hkpe : ((k : ℝ) + 1) * ε < 1 := by
        have h2k : (0 : ℝ) < 2 * k := by positivity
        have hlt := (lt_div_iff₀ h2k).mp hε2
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (1 : ℕ) ≤ k)
        nlinarith [hε, hkR, hlt, hk1]
      have hc0 : (0 : ℝ) ≤ 1 - ((k : ℝ) + 1) * ε := by linarith
      have hc1 : (1 : ℝ) - ((k : ℝ) + 1) * ε ≤ 1 := by nlinarith [hε, hkR]
      have hEpsRk : RkEps k ε ⊆ 𝓡 k := by
        rintro x ⟨hx1, hx2⟩
        exact EuclideanSpace.mem_scaledStdSimplex_iff.mpr
          ⟨fun i ↦ le_trans hε.le (hx1 i), by linarith⟩
      have hdiff : volume (𝓡 k \ RkEps k ε) = volume (𝓡 k) - volume (RkEps k ε) := by
        rw [measure_sdiff hEpsRk hmeasEps.nullMeasurableSet]
        exact ne_top_of_le_ne_top hvolRk_ne (measure_mono hEpsRk)
      have hscale := RkEps_volume k ε hc0
      set VR : ℝ := (volume (𝓡 k)).toReal with hVR
      have hVR0 : 0 ≤ VR := ENNReal.toReal_nonneg
      have hVReps : (volume (RkEps k ε)).toReal = (1 - ((k : ℝ) + 1) * ε) ^ k * VR := by
        rw [hscale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hVR]
      have hVReps_ne : volume (RkEps k ε) ≠ ⊤ := ne_top_of_le_ne_top hvolRk_ne (measure_mono hEpsRk)
      have hdiffR : (volume (𝓡 k \ RkEps k ε)).toReal = VR - (1 - ((k : ℝ) + 1) * ε) ^ k * VR := by
        rw [hdiff, ENNReal.toReal_sub_of_le (measure_mono hEpsRk) hvolRk_ne, hVR, ← hVReps]
      rw [hdiffR]
      have hbern : (1 : ℝ) - (k : ℝ) * (((k : ℝ) + 1) * ε) ≤ (1 - ((k : ℝ) + 1) * ε) ^ k := by
        have := one_add_mul_le_pow (a := -(((k : ℝ) + 1) * ε)) (by nlinarith [hc0]) k
        simpa [mul_comm, mul_neg, sub_eq_add_neg] using this
      have hstep1 : VR - (1 - ((k : ℝ) + 1) * ε) ^ k * VR ≤
          (k : ℝ) * (((k : ℝ) + 1) * ε) * VR := by nlinarith [hbern, hVR0]
      have hVRle : VR ≤ 1 / (k ! : ℝ) := R_volume_le k
      have hfacpos : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have hcoeff0 : (0 : ℝ) ≤ (k : ℝ) * (((k : ℝ) + 1) * ε) := by positivity
      have hstep2 : (k : ℝ) * (((k : ℝ) + 1) * ε) * VR ≤
          (k : ℝ) * (((k : ℝ) + 1) * ε) * (1 / (k ! : ℝ)) :=
        mul_le_mul_of_nonneg_left hVRle hcoeff0
      have harith : (k : ℝ) * ((k : ℝ) + 1) / (k ! : ℝ) ≤ 2 * k :=
        factorial_arith_bound k hk
      have hstep3 : (k : ℝ) * (((k : ℝ) + 1) * ε) * (1 / (k ! : ℝ)) ≤ 2 * k * ε := by
        have hrewrite : (k : ℝ) * (((k : ℝ) + 1) * ε) * (1 / (k ! : ℝ)) =
            ((k : ℝ) * ((k : ℝ) + 1) / (k ! : ℝ)) * ε := by ring
        rw [hrewrite]
        have := mul_le_mul_of_nonneg_right harith hε.le
        linarith [this]
      linarith [hstep1, hstep2, hstep3]
    classical
    intro G M hG hM hGM
    have hcont_f : Continuous (fun t : EuclideanSpace ℝ (Fin k) ↦ f t) := f.contMDiff.continuous
    set h := fun t ↦ (G t - G t * f t) ^ 2 with hh
    have hMsq : (0 : ℝ) ≤ M ^ 2 := sq_nonneg M
    have hfin : IsFiniteMeasure (volume.restrict (𝓡 k)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hvolRk_lt⟩
    have hconstInt : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin k) ↦ M ^ 2) (𝓡 k) volume :=
      integrable_const _
    have hbound : ∀ t ∈ 𝓡 k, h t ≤ M ^ 2 := by
      intro t ht
      have hft := hfIcc t
      obtain ⟨hf0', hf1'⟩ := hft
      have hGt : |G t| ≤ M := hGM t ht
      have heq : h t = (G t) ^ 2 * (1 - f t) ^ 2 := by
        change (G t - G t * f t) ^ 2 = (G t) ^ 2 * (1 - f t) ^ 2; ring
      rw [heq]
      have h1 : (G t) ^ 2 ≤ M ^ 2 := by
        have : |G t| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg (G t), hGt]
        rwa [sq_abs] at this
      have h2 : (1 - f t) ^ 2 ≤ 1 := by nlinarith [hf0', hf1']
      nlinarith [sq_nonneg (G t), sq_nonneg (1 - f t), h1, h2, hMsq]
    have hzero : ∀ t ∈ RkEps k ε, h t = 0 := by
      intro t ht
      have hft1 : f t = 1 := hf1.self_of_nhdsSet t ht
      change (G t - G t * f t) ^ 2 = 0
      rw [hft1]; ring
    have hnonneg : ∀ t, 0 ≤ h t := fun t ↦ sq_nonneg _
    have hmeas_h : Measurable h := by
      change Measurable (fun t ↦ (G t - G t * f t) ^ 2)
      exact ((hG.sub (hG.mul hcont_f.measurable)).pow_const 2)
    have hint : IntegrableOn h (𝓡 k) volume := by
      refine Integrable.mono' (g := fun _ ↦ M ^ 2) hconstInt ?_ ?_
      · exact hmeas_h.aestronglyMeasurable.restrict
      · filter_upwards [ae_restrict_mem hmeasRk] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg t)]
        exact hbound t ht
    have hA : (∫ t in 𝓡 k, h t) ≤ M ^ 2 * (volume (𝓡 k \ RkEps k ε)).toReal := by
      have hle : ∀ t ∈ 𝓡 k, h t ≤ (𝓡 k \ RkEps k ε).indicator (fun _ ↦ M ^ 2) t := by
        intro t ht
        by_cases htE : t ∈ RkEps k ε
        · rw [hzero t htE, Set.indicator_apply]
          split_ifs
          · exact hMsq
          · exact le_refl 0
        · have hmem : t ∈ 𝓡 k \ RkEps k ε := ⟨ht, htE⟩
          rw [Set.indicator_apply, if_pos hmem]
          exact hbound t ht
      have hintind : IntegrableOn (fun t ↦ (𝓡 k \ RkEps k ε).indicator (fun _ ↦ M ^ 2) t)
          (𝓡 k) volume := by
        refine Integrable.mono' (g := fun _ ↦ M ^ 2) hconstInt ?_ ?_
        · exact (measurable_const.indicator (hmeasRk.diff hmeasEps)).aestronglyMeasurable.restrict
        · filter_upwards with t
          rw [Real.norm_eq_abs, Set.indicator_apply]
          split_ifs
          · rw [abs_of_nonneg hMsq]
          · simp [hMsq]
      have hmono := setIntegral_mono_on hint hintind hmeasRk hle
      refine hmono.trans_eq ?_
      rw [setIntegral_indicator (hmeasRk.diff hmeasEps),
        Set.inter_eq_self_of_subset_right Set.sdiff_subset,
        setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    exact ⟨hA, by nlinarith [hvolbound, hMsq]⟩

end PrimeGaps

open scoped ENNReal

namespace MeasureTheory

/-- For a real function in `L²`, the `L²` seminorm equals `ofReal` of the square root of the
integral of its square.
-/
theorem eLpNorm_two_eq_ofReal_sqrt_integral_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hmeas : AEStronglyMeasurable h μ) (hmem : MemLp h 2 μ) :
    eLpNorm h 2 μ = ENNReal.ofReal (√(∫ x, (h x) ^ 2 ∂μ)) := by
  have hint : Integrable (fun x ↦ (h x) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hmeas).1 hmem
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have h2t : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [h2t]
  have henorm : ∀ x, ‖h x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((h x) ^ 2) := by
    intro x
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hlint : ∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, (h x) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall (fun x ↦ sq_nonneg _))]
    exact lintegral_congr (fun x ↦ henorm x)
  rw [hlint, Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (fun x ↦ sq_nonneg _))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)]

end MeasureTheory

namespace PrimeGaps

/-- `L²`-approximation of bounded `L²` functions on the simplex `R_k` by smooth functions with
support contained in `R_k`.
-/

theorem smooth_L2_approx_on_simplex (k : ℕ) (hk : 2 ≤ k) (F₀ : EuclideanSpace ℝ (Fin k) → ℝ)
    (hF₀mem : MemLp F₀ 2 (volume.restrict (𝓡 k)))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ F₁ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F₁ ∧ tsupport F₁ ⊆ 𝓡 k ∧
      (eLpNorm (fun x ↦ F₀ x - F₁ x) 2 (volume.restrict (𝓡 k))).toReal < δ := by
  classical
  set μ : Measure (EuclideanSpace ℝ (Fin k)) := volume.restrict (𝓡 k) with hμ
  have hRkvol : volume (𝓡 k) < ∞ :=
    (EuclideanSpace.isCompact_scaledStdSimplex (k := k) (s := 1)).measure_lt_top
  have hμfin : IsFiniteMeasure μ := by
    rw [hμ]; exact ⟨by rw [Measure.restrict_apply_univ]; exact hRkvol⟩
  have hμfoc : IsFiniteMeasureOnCompacts μ := by infer_instance
  obtain ⟨g, hg_supp, hg_smooth, hg_close⟩ :=
    hF₀mem.exist_eLpNorm_sub_le (p := 2) (by norm_num) (by norm_num)
      (ε := δ / 3) (by positivity)
  have hg_cont : Continuous g := hg_smooth.continuous
  obtain ⟨C, hC⟩ :=
    (EuclideanSpace.isCompact_scaledStdSimplex (k := k) (s := 1)).exists_bound_of_continuousOn
      hg_cont.continuousOn
  set M : ℝ := max C 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMbd : ∀ t ∈ 𝓡 k, |g t| ≤ M := by
    intro t ht
    calc |g t| = ‖g t‖ := (Real.norm_eq_abs _).symm
      _ ≤ C := hC t ht
      _ ≤ M := le_max_left _ _
  have hkpos : (0 : ℝ) < k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set ε_cut : ℝ := min (1 / (4 * k)) (((δ / (3 * (M + 1))) ^ 2) / (2 * k)) with hεcut
  have hεpos : 0 < ε_cut := lt_min (by positivity) (by positivity)
  have hεlt : ε_cut < 1 / (2 * k) :=
    calc ε_cut ≤ 1 / (4 * k) := min_le_left _ _
      _ < 1 / (2 * k) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  obtain ⟨χ, hχ_smooth, _, _, hχ_zero, hχ_bound⟩ :=
    exists_smooth_simplex_cutoff k hk ε_cut hεpos hεlt
  have hnum : 2 * k * ε_cut ≤ (δ / (3 * (M + 1))) ^ 2 := by
    have h2 : ε_cut ≤ ((δ / (3 * (M + 1))) ^ 2) / (2 * k) := min_le_right _ _
    have h2k : (0 : ℝ) < 2 * k := by positivity
    have h3 : ε_cut * (2 * k) ≤ (δ / (3 * (M + 1))) ^ 2 := by
      rw [le_div_iff₀ h2k] at h2; linarith
    nlinarith [h3]
  refine ⟨fun x ↦ g x * χ x, ?_, ?_, ?_⟩
  · exact hg_smooth.mul hχ_smooth
  · have hsupp_sub : Function.support (fun x ↦ g x * χ x) ⊆ 𝓡 k := by
      intro x hx
      simp only [Function.mem_support] at hx
      by_contra hxRk
      exact hx (by rw [hχ_zero x hxRk, mul_zero])
    calc tsupport (fun x ↦ g x * χ x) = closure (Function.support (fun x ↦ g x * χ x)) := rfl
      _ ⊆ closure (𝓡 k) := closure_mono hsupp_sub
      _ = 𝓡 k := (EuclideanSpace.isClosed_scaledStdSimplex (k := k) (s := 1)).closure_eq
  · have hg_meas : Measurable g := hg_cont.measurable
    have hχ_cont : Continuous χ := hχ_smooth.continuous
    have hχ_meas : Measurable χ := hχ_cont.measurable
    have hF₀aesm : AEStronglyMeasurable F₀ μ := hF₀mem.aestronglyMeasurable
    have hgaesm : AEStronglyMeasurable g μ := hg_cont.aestronglyMeasurable
    have hχaesm : AEStronglyMeasurable χ μ := hχ_cont.aestronglyMeasurable
    set e : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ g x * (1 - χ x) with he
    have heaesm : AEStronglyMeasurable e μ := by
      rw [he]
      exact (hg_meas.mul (measurable_const.sub hχ_meas)).aestronglyMeasurable
    have hS1 : eLpNorm (fun x ↦ F₀ x - g x * χ x) 2 μ ≤
          eLpNorm (fun x ↦ F₀ x - g x) 2 μ + eLpNorm e 2 μ := by
      have hcongr : (fun x ↦ F₀ x - g x * χ x) = (fun x ↦ (F₀ x - g x) + e x) := by
        funext x; rw [he]; ring
      rw [hcongr]
      exact eLpNorm_add_le (hF₀aesm.sub hgaesm) heaesm (by norm_num)
    have hS3 : eLpNorm e 2 μ ≤ ENNReal.ofReal (δ / 3) := by
      have he_cont : Continuous e := by
        rw [he]; exact hg_cont.mul (continuous_const.sub hχ_cont)
      have he_csupp : HasCompactSupport e := by
        rw [he]; exact hg_supp.mul_right
      have hemem : MemLp e 2 μ := he_cont.memLp_of_hasCompactSupport he_csupp
      have heq : eLpNorm e 2 μ = ENNReal.ofReal (√(∫ x, (e x) ^ 2 ∂μ)) :=
        eLpNorm_two_eq_ofReal_sqrt_integral_sq heaesm hemem
      rw [heq]
      have hint_eq : (∫ x, (e x) ^ 2 ∂μ) = ∫ x in 𝓡 k, (g x - g x * χ x) ^ 2 := by
        rw [hμ]
        apply setIntegral_congr_fun
          (EuclideanSpace.isClosed_scaledStdSimplex (k := k) (s := 1)).measurableSet
        intro x _
        rw [he]; ring
      obtain ⟨hb1, hb2⟩ := hχ_bound g M hg_meas hM0 hMbd
      have hint_bound : (∫ x, (e x) ^ 2 ∂μ) ≤ M ^ 2 * (2 * (k : ℝ) * ε_cut) := by
        rw [hint_eq]; exact hb1.trans hb2
      have hint_bound2 : (∫ x, (e x) ^ 2 ∂μ) ≤ M ^ 2 * (δ / (3 * (M + 1))) ^ 2 :=
        hint_bound.trans (mul_le_mul_of_nonneg_left hnum (by positivity))
      have hMfrac : M * (δ / (3 * (M + 1))) ≤ δ / 3 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hM0, hδ.le]
      have hsqrt_le : √(∫ x, (e x) ^ 2 ∂μ) ≤ δ / 3 := by
        have hb : (∫ x, (e x) ^ 2 ∂μ) ≤ (M * (δ / (3 * (M + 1)))) ^ 2 := by
          rw [mul_pow]; exact hint_bound2
        calc √(∫ x, (e x) ^ 2 ∂μ)
            ≤ √((M * (δ / (3 * (M + 1)))) ^ 2) := Real.sqrt_le_sqrt hb
          _ = M * (δ / (3 * (M + 1))) := Real.sqrt_sq (by positivity)
          _ ≤ δ / 3 := hMfrac
      exact ENNReal.ofReal_le_ofReal hsqrt_le
    have hle : eLpNorm (fun x ↦ F₀ x - g x * χ x) 2 μ ≤ ENNReal.ofReal (2 * δ / 3) :=
      calc eLpNorm (fun x ↦ F₀ x - g x * χ x) 2 μ
          ≤ eLpNorm (fun x ↦ F₀ x - g x) 2 μ + eLpNorm e 2 μ := hS1
        _ ≤ ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) := add_le_add hg_close hS3
        _ = ENNReal.ofReal (2 * δ / 3) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    calc (eLpNorm (fun x ↦ F₀ x - g x * χ x) 2 μ).toReal ≤ (ENNReal.ofReal (2 * δ / 3)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = 2 * δ / 3 := ENNReal.toReal_ofReal (by positivity)
      _ < δ := by linarith

end PrimeGaps
end

/- PrimeGapsTheory.Variational.MkVerified -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/







/-!
# Integral formulas for the variational operators

Expresses the norm and marginal quadratic forms of polynomial functions as simplex integrals.

## Main results

* `powerSumListMoment_integral`: Evaluates products of arbitrary power sums.
* `lem_Ik_quadratic_I`: Evaluates the norm quadratic form of a polynomial.
* `J_toLp_eq_iterated`: Expresses a marginal quadratic form as an iterated integral.
-/


open scoped ENNReal
open scoped Nat

open scoped PrimeGaps RealInnerProductSpace
open MeasureTheory EuclideanSpace

namespace PrimeGaps

/-- The exponent of coordinate `i` obtained by assigning the entries of `L` to coordinates
according to `c`. -/
def powerSumColouringExponent {k : ℕ} (L : List ℕ) (c : Fin L.length → Fin k) (i : Fin k) : ℕ :=
  ∑ j : Fin L.length, if c j = i then L.get j else 0

/-- The numerator in the Dirichlet integral of a product of power sums. -/
def powerSumListMoment (k : ℕ) (L : List ℕ) : ℕ :=
  ∑ c : Fin L.length → Fin k, ∏ i : Fin k, (powerSumColouringExponent L c i)!

/-- A colouring redistributes the entries of `L` without loss: `∑ i, powerSumColouringExponent L c i
= L.sum`. -/
theorem powerSumColouringExponent_sum {k : ℕ} (L : List ℕ) (c : Fin L.length → Fin k) :
    ∑ i : Fin k, powerSumColouringExponent L c i = L.sum := by
  classical
  unfold powerSumColouringExponent
  rw [Finset.sum_comm]
  have hin : ∀ j : Fin L.length, ∑ i : Fin k, (if c j = i then L.get j else 0) = L.get j := by
    intro j
    rw [Finset.sum_eq_single (c j)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  simp_rw [hin]
  rw [← List.sum_ofFn, List.ofFn_get]

/-- Expanding a product of power sums over colourings:
`∏_{r ∈ L} (∑ i, xᵢ ^ r) = ∑ c, ∏ i, xᵢ ^ powerSumColouringExponent L c i`. -/
theorem powerSumProd_expand {k : ℕ} (L : List ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    (L.map (fun r ↦ ∑ i, (x i) ^ r)).prod = ∑ c : Fin L.length → Fin k,
      ∏ i : Fin k, (x i) ^ powerSumColouringExponent L c i := by
  classical
  calc
    (L.map (fun r ↦ ∑ i, (x i) ^ r)).prod =
        ∏ j : Fin L.length, ∑ i : Fin k, (x i) ^ L.get j := by
      rw [← List.prod_ofFn]
      congr 1
      calc
        L.map (fun r ↦ ∑ i, (x i) ^ r) =
            (List.ofFn L.get).map (fun r ↦ ∑ i, (x i) ^ r) := by
          rw [List.ofFn_get]
        _ = List.ofFn ((fun r ↦ ∑ i, (x i) ^ r) ∘ L.get) := List.map_ofFn
        _ = List.ofFn (fun j ↦ ∑ i, (x i) ^ L.get j) := rfl
    _ = ∑ c : Fin L.length → Fin k, ∏ j, (x (c j)) ^ L.get j := by
      rw [Fintype.prod_sum]
    _ = ∑ c : Fin L.length → Fin k,
        ∏ i : Fin k, (x i) ^ powerSumColouringExponent L c i := by
      apply Finset.sum_congr rfl
      intro c _
      rw [← Finset.prod_fiberwise Finset.univ c (fun j ↦ (x (c j)) ^ L.get j)]
      apply Finset.prod_congr rfl
      intro i _
      calc
        ∏ j with c j = i, (x (c j)) ^ L.get j =
            ∏ j with c j = i, (x i) ^ L.get j := by
          apply Finset.prod_congr rfl
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [hj]
        _ = (x i) ^ ∑ j with c j = i, L.get j := Finset.prod_pow_eq_pow_sum _ _ _
        _ = (x i) ^ powerSumColouringExponent L c i := by
          congr 1
          simp [powerSumColouringExponent, Finset.sum_filter]

/-- Dirichlet integration of an arbitrary finite product of power sums. -/
theorem powerSumListMoment_integral (k a : ℕ) (L : List ℕ) :
    (∫ x in 𝓡 k, (1 - ∑ i, x i) ^ a * (L.map (fun r ↦ ∑ i, (x i) ^ r)).prod) =
      (a ! : ℝ) * powerSumListMoment k L /
        ((k + a + L.sum)! : ℝ) := by
  classical
  have hcpt : IsCompact (𝓡 k) := EuclideanSpace.isCompact_scaledStdSimplex
  simp_rw [powerSumProd_expand L]
  have hmul : (fun x : EuclideanSpace ℝ (Fin k) ↦ (1 - ∑ i, x i) ^ a * ∑ c : Fin L.length → Fin k,
          ∏ i : Fin k, (x i) ^ powerSumColouringExponent L c i) =
        fun x ↦ ∑ c : Fin L.length → Fin k, (1 - ∑ i, x i) ^ a *
          ∏ i : Fin k, (x i) ^ powerSumColouringExponent L c i := by
    funext x
    rw [Finset.mul_sum]
  rw [hmul, MeasureTheory.integral_finsetSum _ (fun c _ ↦
    ContinuousOn.integrableOn_compact hcpt (by fun_prop))]
  have hterm : ∀ c : Fin L.length → Fin k, (∫ x in 𝓡 k, (1 - ∑ i, x i) ^ a *
        ∏ i, (x i) ^ powerSumColouringExponent L c i) = (a ! : ℝ) *
            (∏ i, ((powerSumColouringExponent L c i)! : ℝ)) /
              ((k + a + L.sum)! : ℝ) := by
    intro c
    rw [dirichlet_integral k a (powerSumColouringExponent L c), powerSumColouringExponent_sum L c]
    simp only [Nat.cast_prod]
  simp_rw [hterm, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp only [powerSumListMoment, Nat.cast_sum, Nat.cast_prod]

/-- For a product of copies of `P₂`, the list moment is `maynardG`. -/
theorem powerSumListMoment_replicate_two (k b : ℕ) :
    powerSumListMoment k (List.replicate b 2) = maynardG b 2 k := by
  have hlist := powerSumListMoment_integral k 0 (List.replicate b 2)
  have hmaynard := lem_integration_formula k 0 b
  simp only [List.map_replicate, List.prod_replicate, List.sum_replicate, nsmul_eq_mul,
    Nat.factorial_zero, Nat.cast_one, one_mul] at hlist hmaynard
  have hden : (0 : ℝ) < ((k + 2 * b)! : ℕ) := by positivity
  have hcast : (powerSumListMoment k (List.replicate b 2) : ℝ) = maynardG b 2 k := by
    apply (div_left_inj' hden.ne').mp
    simpa [Nat.mul_comm] using hlist.symm.trans hmaynard
  exact_mod_cast hcast

/-- Cross-term integrability over the compact simplex `𝓡 k`. -/
theorem term_int_R (k d : ℕ) (a : Fin d → ℝ) (b c : Fin d → ℕ) (i j : Fin d) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin k) ↦
      (a i * (1 - ∑ ℓ, x ℓ) ^ (b i) * (∑ ℓ, (x ℓ) ^ 2) ^ (c i)) *
      (a j * (1 - ∑ ℓ, x ℓ) ^ (b j) * (∑ ℓ, (x ℓ) ^ 2) ^ (c j))) (𝓡 k) volume :=
  (Continuous.continuousOn (by fun_prop)).integrableOn_compact
    (EuclideanSpace.isCompact_scaledStdSimplex (k := k) (s := 1))

/-- The integral of the square of `polyP` over `𝓡 k` equals its quadratic form. -/
theorem intP_closed_R (k d : ℕ) (a : Fin d → ℝ) (b c : Fin d → ℕ) :
    (∫ x in 𝓡 k, (∑ i, a i * (1 - ∑ ℓ, x ℓ) ^ (b i) * (∑ ℓ, (x ℓ) ^ 2) ^ (c i)) ^ 2) =
    ∑ i, ∑ j, a i * a j * ((b i + b j)! : ℝ) * (maynardG (c i + c j) 2 k : ℝ) /
        ((k + b i + b j + 2 * c i + 2 * c j)! : ℝ) := by
  have h2 : ∀ x : EuclideanSpace ℝ (Fin k),
      (∑ i, a i * (1 - ∑ ℓ, x ℓ) ^ (b i) * (∑ ℓ, (x ℓ) ^ 2) ^ (c i)) ^ 2 =
      ∑ i, ∑ j, (a i * (1 - ∑ ℓ, x ℓ) ^ (b i) * (∑ ℓ, (x ℓ) ^ 2) ^ (c i)) *
                  (a j * (1 - ∑ ℓ, x ℓ) ^ (b j) * (∑ ℓ, (x ℓ) ^ 2) ^ (c j)) := by
    intro x; rw [sq, Finset.sum_mul_sum]
  rw [MeasureTheory.setIntegral_congr_fun
        (EuclideanSpace.isClosed_scaledStdSimplex (k := k) (s := 1)).measurableSet (fun x _ ↦ h2 x),
    MeasureTheory.integral_finsetSum]
  · apply Finset.sum_congr rfl; intro i _
    rw [MeasureTheory.integral_finsetSum]
    · apply Finset.sum_congr rfl; intro j _
      have hcomb : ∀ x : EuclideanSpace ℝ (Fin k),
          (a i * (1 - ∑ ℓ, x ℓ) ^ (b i) * (∑ ℓ, (x ℓ) ^ 2) ^ (c i)) *
          (a j * (1 - ∑ ℓ, x ℓ) ^ (b j) * (∑ ℓ, (x ℓ) ^ 2) ^ (c j)) =
          (a i * a j) * ((1 - ∑ ℓ, x ℓ) ^ (b i + b j) * (∑ ℓ, (x ℓ) ^ 2) ^ (c i + c j)) := by
        intro x; rw [pow_add, pow_add]; ring
      have hformula : (∫ x in 𝓡 k, (1 - ∑ ℓ, x ℓ) ^ (b i + b j) * (∑ ℓ, (x ℓ) ^ 2) ^ (c i + c j)) =
            ((b i + b j)! : ℝ) * (maynardG (c i + c j) 2 k : ℝ) /
              ((k + (b i + b j) + 2 * (c i + c j))! : ℝ) := by
        simpa only [IsFactorialMoment] using (lem_integration_formula k (b i + b j) (c i + c j))
      rw [MeasureTheory.setIntegral_congr_fun
            (EuclideanSpace.isClosed_scaledStdSimplex (k := k) (s := 1)).measurableSet
              (fun x _ ↦ hcomb x),
        MeasureTheory.integral_const_mul, hformula,
        show k + (b i + b j) + 2 * (c i + c j) = k + b i + b j + 2 * c i + 2 * c j from by ring]
      ring
    · intro j _; exact term_int_R k d a b c i j
  · intro i _
    apply MeasureTheory.integrable_finsetSum
    intro j _; exact term_int_R k d a b c i j

/-- The squared `L²` norm equals the integral of the square. -/
theorem I_toLp_eq (k : ℕ) (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (hF : MemLp F 2 (volume.restrict (𝓡 k))) :
    ‖hF.toLp F‖ ^ 2 = ∫ x in 𝓡 k, (F x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp] with a ha
  rw [ha, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The polynomial belongs to `L²(𝓡 k)`. -/
theorem polyP_memLp (k d : ℕ) (a : Fin d → ℝ) (b c : Fin d → ℕ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin k) ↦
      ∑ i, a i * (1 - ∑ ℓ, x ℓ) ^ (b i) * (∑ ℓ, (x ℓ) ^ 2) ^ (c i)) 2
      (volume.restrict (𝓡 k)) := by
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin k) ↦
      ∑ i, a i * (1 - ∑ ℓ, x ℓ) ^ (b i) * (∑ ℓ, (x ℓ) ^ 2) ^ (c i)) := by fun_prop
  haveI : IsFiniteMeasure (volume.restrict (𝓡 k)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (EuclideanSpace.isCompact_scaledStdSimplex (k := k) (s := 1)).measure_lt_top⟩
  obtain ⟨C, hC⟩ :=
    (EuclideanSpace.isCompact_scaledStdSimplex (k := k) (s := 1)).exists_bound_of_continuousOn
      hc.continuousOn
  refine MemLp.of_bound hc.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' (EuclideanSpace.isClosed_scaledStdSimplex (k := k) (s := 1)).measurableSet]
  exact Filter.Eventually.of_forall hC

/-- The squared norm of the polynomial witness equals its closed-form quadratic form. -/

theorem lem_Ik_quadratic_I (k d : ℕ) (a : Fin d → ℝ) (b c : Fin d → ℕ) :
    ‖(polyP_memLp k d a b c).toLp _‖ ^ 2 =
    ∑ i, ∑ j, a i * a j * ((b i + b j)! : ℝ) * (maynardG (c i + c j) 2 k : ℝ) /
        ((k + b i + b j + 2 * c i + 2 * c j)! : ℝ) := by
  rw [I_toLp_eq, intP_closed_R k d a b c]

/-- Coordinate reassembly: `finIsolateEquivProd⁻¹ (y, t)` re-inserts the isolated coordinate `t 0`
at position `m`, giving `Fin.insertNth m (t 0) y`.
-/
theorem symm_finIsolate_apply (n : ℕ) (m : Fin (n + 1))
    (y : EuclideanSpace ℝ (Fin n)) (t : EuclideanSpace ℝ (Fin 1)) :
    ((finIsolateEquivProd ℝ m).symm (y, t)) = WithLp.toLp 2 (m.insertNth (t 0) (fun j ↦ y j)) := by
  have hinl : ∀ s : Fin n, (Fin.finIsolateEquivSum m).symm (Sum.inl s) = m.succAbove s := by
    intro s
    apply Fin.ext
    simp only [Fin.finIsolateEquivSum, Equiv.coe_fn_symm_mk, Sum.elim_inl, Fin.succAbove,
      Fin.lt_def, Fin.val_castSucc, Fin.val_succ, apply_ite Fin.val]
  have hinr : (Fin.finIsolateEquivSum m).symm (Sum.inr 0) = m := by
    simp only [Fin.finIsolateEquivSum, Equiv.coe_fn_symm_mk, Sum.elim_inr, Matrix.cons_val_zero]
  rw [ContinuousLinearEquiv.symm_apply_eq]
  simp only [finIsolateEquivProd, EuclideanSpace.sumEquivProd,
    ContinuousLinearEquiv.trans_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  ext s
  all_goals simp only [WithLp.prodContinuousLinearEquiv_apply,
    PiLp.sumPiLpEquivProdLpPiLp_apply_ofLp, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, WithLp.ofLp_toLp]
  · rw [hinl s, Fin.insertNth_apply_succAbove]
  · obtain rfl : s = 0 := Subsingleton.elim s 0
    rw [hinr, Fin.insertNth_apply_same]

/-- Concrete coefficient function of `Lp.integralLeftCLM`. -/
theorem coeFn_integralLeftCLM {p : ℝ≥0∞} {E α β : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace α] [MeasurableSpace β]
    {mu : Measure α} {nu : Measure β} [SFinite nu] [Fact (1 ≤ p)]
    {S : Set (α × β)} (hMS : MeasurableSet S) (hS : EssFiniteSnd S mu nu)
    (f : Lp E p ((mu.prod nu).restrict S)) :
    Lp.integralLeftCLM hMS hS f =ᵐ[mu] fun x ↦ ∫ y, S.indicator f (x, y) ∂nu :=
  MemLp.coeFn_toLp (memLp_integral_left hMS hS Fact.out (Lp.memLp f))

/-- Concrete coefficient function of `Lp.integralVarCLM`. -/
theorem coeFn_integralVarCLM {k : ℕ} (m : Fin k) {S : Set (EuclideanSpace ℝ (Fin k))}
    (hMS : MeasurableSet S)
    (hS : EssFiniteSnd (finIsolateEquivProd ℝ m '' S) volume volume)
    (f : Lp ℝ 2 (volume.restrict S)) :
    Lp.integralVarCLM m hMS hS f =ᵐ[volume] fun y : EuclideanSpace ℝ (Fin (k - 1)) ↦
      ∫ t : EuclideanSpace ℝ (Fin 1), (finIsolateEquivProd ℝ m '' S).indicator
          (fun z ↦ f ((finIsolateEquivProd ℝ m).symm z)) (y, t) ∂volume := by
  have hf : MeasurePreserving (finIsolateEquivProd ℝ m).symm
      (volume.restrict (finIsolateEquivProd ℝ m '' S)) (volume.restrict S) := by
    have h := (measurePreserving_symm_finIsolateEquivProd m).restrict_preimage hMS
    rwa [← (finIsolateEquivProd ℝ m).image_eq_preimage_symm] at h
  set g := (Lp.compMeasurePreservingₗᵢ ℝ _ hf).toContinuousLinearMap f with hg
  have himg : MeasurableSet (finIsolateEquivProd ℝ m '' S) :=
    (finIsolateEquivProd ℝ m).toHomeomorph.measurableEmbedding.measurableSet_image.mpr hMS
  have hstep1 : Lp.integralVarCLM m hMS hS f = Lp.integralLeftCLM himg hS g := rfl
  rw [Filter.EventuallyEq, hstep1]
  have h1 := coeFn_integralLeftCLM himg hS g
  have h2 : (g : EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (finIsolateEquivProd ℝ m '' S)]
        fun z ↦ f ((finIsolateEquivProd ℝ m).symm z) :=
    Lp.coeFn_compMeasurePreserving f hf
  have h3 : (finIsolateEquivProd ℝ m '' S).indicator (g : _ → ℝ)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin 1)))]
        (finIsolateEquivProd ℝ m '' S).indicator
          (fun z ↦ f ((finIsolateEquivProd ℝ m).symm z)) := by
    filter_upwards [(ae_restrict_iff' himg).mp h2] with z hz
    by_cases hzS : z ∈ finIsolateEquivProd ℝ m '' S
    · simp [Set.indicator_of_mem hzS, hz hzS]
    · simp [Set.indicator_of_notMem hzS]
  filter_upwards [h1, Measure.ae_ae_of_ae_prod h3] with y hy hfiber
  rw [hy]
  exact integral_congr_ae hfiber

/-- The marginal functional `J m f` as an explicit iterated integral. -/
theorem J_marginal {k : ℕ} (m : Fin k) (f : Lp ℝ 2 (volume.restrict (𝓡 k))) :
    PrimeGaps.J m f = ∫ y : EuclideanSpace ℝ (Fin (k - 1)), (∫ t : EuclideanSpace ℝ (Fin 1),
        (finIsolateEquivProd ℝ m '' (𝓡 k)).indicator
          (fun z ↦ f ((finIsolateEquivProd ℝ m).symm z)) (y, t) ∂volume) ^ 2 ∂volume := by
  rw [PrimeGaps.J_apply, PrimeGaps.JBilinCLM, EuclideanSpace.tonelliBilinCLM]
  simp only [ContinuousLinearMap.bilinearComp_apply, coe_innerSL_apply]
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_integralVarCLM m
    (EuclideanSpace.isClosed_scaledStdSimplex (k := k) (s := 1)).measurableSet
    (.of_isCompact (EuclideanSpace.isCompact_scaledStdSimplex (k := k) (s := 1))) f] with y hy
  rw [hy, RCLike.inner_apply, conj_trivial, ← sq]

/-- The marginal of a `toLp` witness equals its explicit iterated integral. -/
theorem J_marginal_toLp {k : ℕ} (m : Fin k) (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (hF : MemLp F 2 (volume.restrict (𝓡 k))) :
    PrimeGaps.J m (hF.toLp F) = ∫ y : EuclideanSpace ℝ (Fin (k - 1)),
      (∫ t : EuclideanSpace ℝ (Fin 1), (finIsolateEquivProd ℝ m '' (𝓡 k)).indicator
          (fun z ↦ F ((finIsolateEquivProd ℝ m).symm z)) (y, t) ∂volume) ^ 2 ∂volume := by
  rw [J_marginal]
  have hf : MeasurePreserving (finIsolateEquivProd ℝ m).symm
      (volume.restrict (finIsolateEquivProd ℝ m '' (𝓡 k))) (volume.restrict (𝓡 k)) := by
    have h := (measurePreserving_symm_finIsolateEquivProd m).restrict_preimage
      (EuclideanSpace.isClosed_scaledStdSimplex (k := k) (s := 1)).measurableSet
    rwa [← (finIsolateEquivProd ℝ m).image_eq_preimage_symm] at h
  have himg : MeasurableSet (finIsolateEquivProd ℝ m '' (𝓡 k)) :=
    (finIsolateEquivProd ℝ m).toHomeomorph.measurableEmbedding.measurableSet_image.mpr
      (EuclideanSpace.isClosed_scaledStdSimplex (k := k) (s := 1)).measurableSet
  have h3 : (finIsolateEquivProd ℝ m '' (𝓡 k)).indicator
        (fun z ↦ (hF.toLp F : EuclideanSpace ℝ (Fin k) → ℝ) ((finIsolateEquivProd ℝ m).symm z))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin 1)))]
        (finIsolateEquivProd ℝ m '' (𝓡 k)).indicator
          (fun z ↦ F ((finIsolateEquivProd ℝ m).symm z)) := by
    have hae : (fun z ↦ (hF.toLp F : _ → ℝ) ((finIsolateEquivProd ℝ m).symm z))
        =ᵐ[volume.restrict (finIsolateEquivProd ℝ m '' (𝓡 k))]
          fun z ↦ F ((finIsolateEquivProd ℝ m).symm z) :=
      hf.quasiMeasurePreserving.ae_eq_comp hF.coeFn_toLp
    filter_upwards [(ae_restrict_iff' himg).mp hae] with z hz
    by_cases hzS : z ∈ finIsolateEquivProd ℝ m '' (𝓡 k)
    · simp [Set.indicator_of_mem hzS, hz hzS]
    · simp [Set.indicator_of_notMem hzS]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod h3] with y hfiber
  rw [integral_congr_ae hfiber]

/-- Integration over `EuclideanSpace ℝ (Fin 1)` agrees with integration over `ℝ`. -/
theorem integral_ES1 (G : ℝ → ℝ) : ∫ t : EuclideanSpace ℝ (Fin 1), G (t 0) = ∫ s : ℝ, G s := by
  rw [← (PiLp.volume_preserving_toLp (Fin 1)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding (fun t ↦ G (t 0)),
    ← (volume_preserving_funUnique (Fin 1) ℝ).integral_comp
        (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding G]
  rfl

/-- `∑ i, (m.insertNth s g) i = s + ∑ j, g j`. -/
theorem insertNth_sum (n : ℕ) (m : Fin (n + 1)) (s : ℝ) (g : Fin n → ℝ) :
    ∑ i, (m.insertNth s g) i = s + ∑ j, g j := by
  rw [Fin.sum_univ_succAbove _ m]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-- Membership in the image of `𝓡 k` under `finIsolateEquivProd ℝ m` is membership of the preimage
under the inverse equivalence. -/
theorem mem_image_R_iff {k : ℕ} (m : Fin k)
    (z : EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin 1)) :
    z ∈ finIsolateEquivProd ℝ m '' (𝓡 k) ↔ (finIsolateEquivProd ℝ m).symm z ∈ 𝓡 k := by
  rw [(finIsolateEquivProd ℝ m).image_eq_preimage_symm, Set.mem_preimage]

/-- The inner marginal at an admissible point equals its interval integral. -/
theorem inner_pointwise (n : ℕ) (m : Fin (n + 1)) (F : (Fin (n + 1) → ℝ) → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1 - 1))) (hP : ∀ j, 0 ≤ y j) :
    (∫ t : EuclideanSpace ℝ (Fin 1), (finIsolateEquivProd ℝ m '' (𝓡 (n + 1))).indicator
          (fun z ↦ F ((finIsolateEquivProd ℝ m).symm z).ofLp) (y, t)) =
      ∫ s in Set.Icc 0 (1 - ∑ j, y j), F (m.insertNth s (fun j ↦ y j)) := by
  have hint : ∀ t : EuclideanSpace ℝ (Fin 1), (finIsolateEquivProd ℝ m '' (𝓡 (n + 1))).indicator
          (fun z ↦ F ((finIsolateEquivProd ℝ m).symm z).ofLp) (y, t) =
        (Set.Icc (0 : ℝ) (1 - ∑ j, y j)).indicator
            (fun s ↦ F (m.insertNth s (fun j ↦ y j))) (t 0) := by
    intro t
    have hval : F (((finIsolateEquivProd ℝ m).symm (y, t)).ofLp) =
        F (m.insertNth (t 0) (fun j ↦ y j)) := by
      rw [symm_finIsolate_apply]
    have hRiff : (finIsolateEquivProd ℝ m).symm (y, t) ∈ 𝓡 (n + 1) ↔
        (0 ≤ t 0 ∧ t 0 + ∑ j, y j ≤ 1) := by
      rw [symm_finIsolate_apply, EuclideanSpace.mem_scaledStdSimplex_iff]
      simp only []
      constructor
      · rintro ⟨h0, h1⟩
        exact ⟨by have := h0 m; rwa [Fin.insertNth_apply_same] at this,
               by rwa [insertNth_sum] at h1⟩
      · rintro ⟨ht, hsum⟩
        refine ⟨fun i ↦ ?_, ?_⟩
        · refine Fin.succAboveCases m ?_ ?_ i
          · rwa [Fin.insertNth_apply_same]
          · intro j; rw [Fin.insertNth_apply_succAbove]; exact hP j
        · rw [insertNth_sum]; exact hsum
    by_cases hc : t 0 ∈ Set.Icc (0 : ℝ) (1 - ∑ j, y j)
    · have hmem : (y, t) ∈ finIsolateEquivProd ℝ m '' (𝓡 (n + 1)) :=
        (mem_image_R_iff m (y, t)).mpr (hRiff.mpr ⟨hc.1, by linarith [hc.2]⟩)
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hc, hval]
    · have hnmem : (y, t) ∉ finIsolateEquivProd ℝ m '' (𝓡 (n + 1)) := by
        rw [mem_image_R_iff]
        exact fun hR ↦ hc ⟨(hRiff.mp hR).1, by linarith [(hRiff.mp hR).2]⟩
      rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hc]
  simp_rw [hint]
  rw [integral_ES1 (fun s ↦ (Set.Icc (0 : ℝ) (1 - ∑ j, y j)).indicator
        (fun s ↦ F (m.insertNth s (fun j ↦ y j))) s),
    MeasureTheory.integral_indicator measurableSet_Icc]

/-- At a non-admissible point (some coordinate negative), the inner marginal vanishes. -/
theorem inner_zero (n : ℕ) (m : Fin (n + 1)) (F : (Fin (n + 1) → ℝ) → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1 - 1))) (hnP : ¬ ∀ j, 0 ≤ y j) :
    (∫ t : EuclideanSpace ℝ (Fin 1), (finIsolateEquivProd ℝ m '' (𝓡 (n + 1))).indicator
          (fun z ↦ F ((finIsolateEquivProd ℝ m).symm z).ofLp) (y, t)) = 0 := by
  have h0 : ∀ t : EuclideanSpace ℝ (Fin 1), (finIsolateEquivProd ℝ m '' (𝓡 (n + 1))).indicator
        (fun z ↦ F ((finIsolateEquivProd ℝ m).symm z).ofLp) (y, t) = 0 := by
    intro t
    rw [Set.indicator_of_notMem]
    rw [mem_image_R_iff, symm_finIsolate_apply, EuclideanSpace.mem_scaledStdSimplex_iff]
    rintro ⟨hall, -⟩
    apply hnP
    intro j
    have := hall (m.succAbove j)
    rwa [WithLp.ofLp_toLp, Fin.insertNth_apply_succAbove] at this
  simp only [h0, integral_zero]

/-- The marginal of a `toLp` witness equals the squared iterated integral over `𝓡 n` and the
admissible coordinate interval. -/
theorem J_toLp_eq_iterated (n : ℕ) (m : Fin (n + 1)) (G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hmem : MemLp G 2 (volume.restrict (𝓡 (n + 1)))) :
    PrimeGaps.J m (hmem.toLp _) = ∫ t in 𝓡 (n + 1 - 1),
          (∫ s in Set.Icc (0 : ℝ) (1 - ∑ i, t i), G (insertLp m s t)) ^ 2 := by
  set F : (Fin (n + 1) → ℝ) → ℝ := fun x ↦ G (WithLp.toLp 2 x) with hFdef
  have hpoint : ∀ y : EuclideanSpace ℝ (Fin (n + 1 - 1)), (∫ t : EuclideanSpace ℝ (Fin 1),
          (finIsolateEquivProd ℝ m '' (𝓡 (n + 1))).indicator
            (fun z ↦ F ((finIsolateEquivProd ℝ m).symm z).ofLp) (y, t)) ^ 2 =
        (𝓡 (n + 1 - 1)).indicator
            (fun t ↦ (∫ s in Set.Icc (0 : ℝ) (1 - ∑ i, t i), G (insertLp m s t)) ^ 2) y := by
    intro y
    by_cases hP : ∀ j, 0 ≤ y j
    · rw [inner_pointwise n m F y hP]
      by_cases hsum : ∑ i, y i ≤ 1
      · have hymem : y ∈ 𝓡 (n + 1 - 1) := by
          exact ⟨hP, hsum⟩
        rw [Set.indicator_of_mem hymem]
        congr 1
      · have hnot : y ∉ 𝓡 (n + 1 - 1) := by
          intro h; exact hsum h.2
        rw [Set.indicator_of_notMem hnot, Set.Icc_eq_empty (by linarith [not_le.mp hsum])]
        simp
    · rw [inner_zero n m F y hP]
      have hnot : y ∉ 𝓡 (n + 1 - 1) := by
        intro h; exact hP h.1
      rw [Set.indicator_of_notMem hnot]
      simp
  have hmeas : MeasurableSet (𝓡 (n + 1 - 1)) :=
    (EuclideanSpace.isClosed_scaledStdSimplex (k := n) (s := 1)).measurableSet
  rw [J_marginal_toLp]
  have hidx : (fun z : EuclideanSpace ℝ (Fin (n + 1 - 1)) × EuclideanSpace ℝ (Fin 1) ↦
        G ((finIsolateEquivProd ℝ m).symm z)) =
      (fun z ↦ F ((finIsolateEquivProd ℝ m).symm z).ofLp) := by
    funext z
    simp only [hFdef, WithLp.toLp_ofLp]
  rw [hidx, ← MeasureTheory.integral_indicator hmeas]
  exact integral_congr_ae (Filter.Eventually.of_forall hpoint)

end PrimeGaps
end

/- PrimeGapsTheory.Gap246.Variational.Marginal -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-!
# Enlarged marginal quadratic forms

This module defines the ε-shrunken marginal `jEps`, its Rayleigh quotient `qEps`, and
their continuous quadratic-form realizations on the enlarged simplex.

## Main definitions

* `jEps`: The ε-shrunken marginal quadratic form.
* `qEps`: The enlarged Rayleigh quotient.
* `enlargedJQF`: The intrinsic marginal quadratic form on `LÂ²`.
-/


open scoped InnerProductSpace

open MeasureTheory
open EuclideanSpace
open scoped PrimeGaps
open PrimeGaps

namespace Gaps246

theorem measurableSet_shrunkenSlice (k : ℕ) (ε : ℝ) : MeasurableSet (shrunkenSlice k ε) := by
  unfold shrunkenSlice
  have hproj : ∀ i, Measurable (fun x : EuclideanSpace ℝ (Fin (k - 1)) ↦ x i) :=
    fun i ↦ (EuclideanSpace.proj i).continuous.measurable
  have hcoord : MeasurableSet {x : EuclideanSpace ℝ (Fin (k - 1)) | ∀ i, 0 ≤ x i} := by
    have heq : {x : EuclideanSpace ℝ (Fin (k - 1)) | ∀ i, 0 ≤ x i} =
        ⋂ i, {x : EuclideanSpace ℝ (Fin (k - 1)) | 0 ≤ x i} := by
      ext x
      simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (hproj i)
  have hsum : MeasurableSet {x : EuclideanSpace ℝ (Fin (k - 1)) | ∑ i, x i ≤ 1 - ε} :=
    measurableSet_le (Finset.measurable_sum _ fun i _ ↦ hproj i) measurable_const
  exact hcoord.inter hsum



/-- The slice-insertion `sliceInsert` agrees with `Fin.insertNth`: reconstructing a
point by splicing `s` at coordinate `i` is the standard `insertNth`.  (The original
`sliceInsert` is written index-by-index so it typechecks at a generic `k`; here we
identify it with the library map on the successor shape `k = n+1`.) -/
theorem sliceInsert_eq_insertNth {n : ℕ} (i : Fin (n + 1)) (s : ℝ)
    (t : EuclideanSpace ℝ (Fin n)) :
    sliceInsert (n + 1) i s (fun j ↦ t j) = i.insertNth s (fun j ↦ t j) := by
  funext j
  refine Fin.succAboveCases i ?_ ?_ j
  · -- j = i: `sliceInsert` picks the `= i` branch, `insertNth` gives `s`.
    simp only [sliceInsert, Fin.insertNth_apply_same, lt_irrefl, dif_neg,
      not_false_eq_true, dif_pos]
  · -- j = i.succAbove k: `insertNth` gives `t k`; `sliceInsert` also picks `t k`.
    intro k
    rw [Fin.insertNth_apply_succAbove]
    simp only [sliceInsert]
    rcases lt_or_ge (k : ℕ) (i : ℕ) with hk | hk
    · -- below the insertion point: `succAbove` is `castSucc`, index unchanged.
      have hji : ((i.succAbove k : Fin (n + 1)) : ℕ) = (k : ℕ) := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by exact_mod_cast hk)]; rfl
      rw [dif_pos (by omega)]
      exact congrArg (fun idx : Fin n ↦ t idx) (Fin.ext hji)
    · -- at or above: `succAbove` is `succ`, index is `k+1`, minus one is `k`.
      have hji : ((i.succAbove k : Fin (n + 1)) : ℕ) = (k : ℕ) + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by exact_mod_cast hk)]; rfl
      have hidx : ((i.succAbove k : Fin (n + 1)) : ℕ) - 1 = (k : ℕ) := by omega
      rw [dif_neg (by omega), dif_neg (by omega)]
      exact congrArg (fun idx : Fin n ↦ t idx) (Fin.ext hidx)



/-- **`def_q`.** The enlarged witness ratio
`𝒬_ε(F) = (∑ᵢ J^{(i)}_ε(F)) / ∫_{𝒯_ε} F²`.

This is deliberately a functional of a concrete function, rather than of an `L²`
equivalence class on the standard simplex.  The marginal samples `F` throughout the
enlarged simplex, so quotienting only modulo a.e. equality on `𝓡 k` would not define it. -/
noncomputable def qEps (k : ℕ) (ε : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ) : ℝ :=
  (∑ i, jEps k ε i F) / (∫ x in enlargedSimplex k ε, (F x) ^ 2)

/-!
## The enlarged marginal as a continuous `L²` operator

The concrete definition `jEps` is the form used by the sieve and certificate.
For approximation arguments we also need its intrinsic `L²` realization.  First
integrate an `L²(𝒯_ε)` function in coordinate `i`, then restrict the resulting
function of the other coordinates to the shrunken slice `𝒮_ε`.  Both operations
are continuous linear maps; taking the squared norm therefore gives a continuous
quadratic form.  The representative theorem below identifies this construction
with `jEps`.
-/

/-- The `L²` space on the enlarged simplex. -/
noncomputable abbrev EnlargedLp (k : ℕ) (ε : ℝ) := Lp ℝ 2 (volume.restrict (enlargedSimplex k ε))

/-- Partial integration followed by restriction to the shrunken slice. -/
noncomputable def enlargedMarginalCLM {k : ℕ} (ε : ℝ) (i : Fin k) :
    EnlargedLp k ε →L[ℝ] Lp ℝ 2 (volume.restrict (shrunkenSlice k ε)) :=
  (LpToLpRestrictCLM (EuclideanSpace ℝ (Fin (k - 1))) ℝ ℝ volume 2 (shrunkenSlice k ε)).comp
    (Lp.integralVarCLM i (isClosed_enlargedSimplex k ε).measurableSet
      (.of_isCompact (isCompact_enlargedSimplex k ε)))

/-- The intrinsic enlarged marginal quadratic form on `L²(𝒯_ε)`. -/
noncomputable def enlargedJQF {k : ℕ} (ε : ℝ) (i : Fin k) : QuadraticForm ℝ (EnlargedLp k ε) :=
  ((innerSL ℝ).bilinearComp (enlargedMarginalCLM ε i)
    (enlargedMarginalCLM ε i)).toBilinForm.toQuadraticMap

/-- The draft enlarged marginal is the shared `JEps` operator. -/
theorem enlargedJQF_eq_JEps {k : ℕ} (ε : ℝ) (i : Fin k) :
    enlargedJQF ε i = PrimeGaps.JEps ε i := rfl

theorem enlargedJQF_apply {k : ℕ} (ε : ℝ) (i : Fin k) (f : EnlargedLp k ε) :
    enlargedJQF ε i f = ‖enlargedMarginalCLM ε i f‖ ^ 2 := by
  rw [enlargedJQF]
  simp [ContinuousLinearMap.bilinearComp_apply]

@[fun_prop]
theorem continuous_enlargedJQF {k : ℕ} (ε : ℝ) (i : Fin k) : Continuous (enlargedJQF ε i) := by
  have hqf : (enlargedJQF ε i : EnlargedLp k ε → ℝ) = fun f ↦ ‖enlargedMarginalCLM ε i f‖ ^ 2 := by
    funext f
    exact enlargedJQF_apply ε i f
  rw [hqf]
  fun_prop

/-- Iterated-integral formula for the intrinsic enlarged marginal, with an
honest concrete representative in the integrand. -/
theorem enlargedJQF_marginal_toLp {k : ℕ} (ε : ℝ) (i : Fin k) (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (hF : MemLp F 2 (volume.restrict (enlargedSimplex k ε))) :
    enlargedJQF ε i (hF.toLp F) =
      ∫ y in shrunkenSlice k ε,
        (∫ t : EuclideanSpace ℝ (Fin 1),
            (finIsolateEquivProd ℝ i '' enlargedSimplex k ε).indicator
              (fun z ↦ F ((finIsolateEquivProd ℝ i).symm z)) (y, t) ∂volume) ^ 2 ∂volume := by
  let S := enlargedSimplex k ε
  have hMS : MeasurableSet S := (isClosed_enlargedSimplex k ε).measurableSet
  have hES : EssFiniteSnd (finIsolateEquivProd ℝ i '' S) volume volume :=
    .of_isCompact (isCompact_enlargedSimplex k ε)
  have himg : MeasurableSet (finIsolateEquivProd ℝ i '' S) :=
    (finIsolateEquivProd ℝ i).toHomeomorph.measurableEmbedding.measurableSet_image.mpr hMS
  have hmp :
      MeasurePreserving (finIsolateEquivProd ℝ i).symm
        (volume.restrict (finIsolateEquivProd ℝ i '' S)) (volume.restrict S) := by
    have h := (measurePreserving_symm_finIsolateEquivProd i).restrict_preimage hMS
    rwa [← (finIsolateEquivProd ℝ i).image_eq_preimage_symm] at h
  have hrep :
      (finIsolateEquivProd ℝ i '' S).indicator (fun z ↦ (hF.toLp F : EuclideanSpace ℝ (Fin k) → ℝ)
            ((finIsolateEquivProd ℝ i).symm z)) =ᵐ[volume]
        (finIsolateEquivProd ℝ i '' S).indicator
          (fun z ↦ F ((finIsolateEquivProd ℝ i).symm z)) := by
    have hae :
        (fun z ↦ (hF.toLp F : EuclideanSpace ℝ (Fin k) → ℝ)
            ((finIsolateEquivProd ℝ i).symm z)) =ᵐ[volume.restrict (finIsolateEquivProd ℝ i '' S)]
          fun z ↦ F ((finIsolateEquivProd ℝ i).symm z) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hF.coeFn_toLp
    filter_upwards [(ae_restrict_iff' himg).mp hae] with z hz
    by_cases hzS : z ∈ finIsolateEquivProd ℝ i '' S
    · simp [Set.indicator_of_mem hzS, hz hzS]
    · simp [Set.indicator_of_notMem hzS]
  rw [enlargedJQF_apply, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  have hrestrict := LpToLpRestrictCLM_coeFn ℝ (shrunkenSlice k ε)
    (Lp.integralVarCLM i hMS hES (hF.toLp F))
  have hvar := PrimeGaps.coeFn_integralVarCLM i hMS hES (hF.toLp F)
  filter_upwards [hrestrict, ae_restrict_of_ae hvar,
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hrep)] with y hyr hyv hyrep
  change ⟪((LpToLpRestrictCLM
        (EuclideanSpace ℝ (Fin (k - 1))) ℝ ℝ volume 2 (shrunkenSlice k ε))
        (Lp.integralVarCLM i hMS hES (hF.toLp F)) y),
      ((LpToLpRestrictCLM
          (EuclideanSpace ℝ (Fin (k - 1))) ℝ ℝ volume 2 (shrunkenSlice k ε))
        (Lp.integralVarCLM i hMS hES (hF.toLp F)) y)⟫_ℝ = _
  rw [hyr, hyv, integral_congr_ae hyrep]
  simp [sq, S]

/-- For an honest representative that vanishes off the enlarged simplex, the
intrinsic quadratic form is exactly the concrete shrunken marginal `jEps`. -/
theorem enlargedJQF_toLp_eq_jEps {n : ℕ} (ε : ℝ) (i : Fin (n + 1))
    (F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hF : MemLp F 2 (volume.restrict (enlargedSimplex (n + 1) ε)))
    (hsupp : ∀ x, x ∉ enlargedSimplex (n + 1) ε → F x = 0) :
    enlargedJQF ε i (hF.toLp F) = jEps (n + 1) ε i F := by
  rw [enlargedJQF_marginal_toLp ε i F hF, jEps]
  refine setIntegral_congr_fun ?_ fun y _ ↦ ?_
  · exact measurableSet_shrunkenSlice (n + 1) ε
  congr 1
  let G : ℝ → ℝ := fun s ↦
    (finIsolateEquivProd ℝ i '' enlargedSimplex (n + 1) ε).indicator
      (fun z ↦ F ((finIsolateEquivProd ℝ i).symm z))
      (y, WithLp.toLp 2 (fun _ ↦ s))
  have hinner :
      (∫ t : EuclideanSpace ℝ (Fin 1),
          (finIsolateEquivProd ℝ i '' enlargedSimplex (n + 1) ε).indicator
            (fun z ↦ F ((finIsolateEquivProd ℝ i).symm z)) (y, t) ∂volume) = ∫ s : ℝ, G s :=
    calc _
        = ∫ t : EuclideanSpace ℝ (Fin 1), G (t 0) ∂volume := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
          unfold G
          congr 3
          ext j
          exact congrArg (fun q ↦ t q) (Subsingleton.elim j 0)
      _ = ∫ s : ℝ, G s := PrimeGaps.integral_ES1 G
  rw [hinner, ← MeasureTheory.integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  let t : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ s)
  let x : EuclideanSpace ℝ (Fin (n + 1)) := (finIsolateEquivProd ℝ i).symm (y, t)
  have hx : x = WithLp.toLp 2 (sliceInsert (n + 1) i s fun j ↦ y j) := by
    have hsymm : x = WithLp.toLp 2 (i.insertNth (t 0) (fun j ↦ y j)) :=
      PrimeGaps.symm_finIsolate_apply n i y t
    have ht0 : t 0 = s := by simp [t]
    rw [hsymm, ht0, sliceInsert_eq_insertNth i s y]
  have himg : (y, t) ∈ finIsolateEquivProd ℝ i '' enlargedSimplex (n + 1) ε ↔
        x ∈ enlargedSimplex (n + 1) ε := by
    constructor
    · rintro ⟨z, hz, hzi⟩
      have hxdef : x = (finIsolateEquivProd ℝ i).symm (y, t) := rfl
      have : z = x := by
        rw [hxdef, ← hzi]
        exact (finIsolateEquivProd ℝ i).symm_apply_apply z |>.symm
      rwa [← this]
    · intro hxmem
      exact ⟨x, hxmem, (finIsolateEquivProd ℝ i).apply_symm_apply (y, t)⟩
  by_cases hs : 0 ≤ s
  · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs)]
    by_cases hxin : x ∈ enlargedSimplex (n + 1) ε
    · have hG : G s = F x := by
        change (finIsolateEquivProd ℝ i '' enlargedSimplex (n + 1) ε).indicator
          (fun z ↦ F ((finIsolateEquivProd ℝ i).symm z)) (y, t) = F x
        rw [Set.indicator_of_mem (himg.mpr hxin)]
      rw [hG, hx]
    · have hG : G s = 0 := by
        change (finIsolateEquivProd ℝ i '' enlargedSimplex (n + 1) ε).indicator
          (fun z ↦ F ((finIsolateEquivProd ℝ i).symm z)) (y, t) = 0
        rw [Set.indicator_of_notMem (not_congr himg |>.mpr hxin)]
      rw [hG, ← hx]
      exact (hsupp x hxin).symm
  · have hxout : x ∉ enlargedSimplex (n + 1) ε := by
      intro hxin
      have hnonneg := hxin.1 i
      rw [hx] at hnonneg
      simp only [sliceInsert, lt_irrefl, dif_pos] at hnonneg
      exact hs hnonneg
    have hG : G s = 0 := by
      change (finIsolateEquivProd ℝ i '' enlargedSimplex (n + 1) ε).indicator
        (fun z ↦ F ((finIsolateEquivProd ℝ i).symm z)) (y, t) = 0
      rw [Set.indicator_of_notMem (not_congr himg |>.mpr hxout)]
    rw [hG, Set.indicator_of_notMem (by simpa [Set.mem_Ici] using hs)]

/-- The numerator of the enlarged Rayleigh quotient, intrinsically on `L²`. -/
noncomputable def enlargedNumerator {k : ℕ} (ε : ℝ) (f : EnlargedLp k ε) : ℝ :=
  ∑ i, enlargedJQF ε i f

theorem continuous_enlargedNumerator {k : ℕ} (ε : ℝ) :
    Continuous (enlargedNumerator ε : EnlargedLp k ε → ℝ) :=
  continuous_finsetSum _ fun i _ ↦ continuous_enlargedJQF ε i

theorem enlargedNumerator_toLp {n : ℕ} (ε : ℝ) (F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hF : MemLp F 2 (volume.restrict (enlargedSimplex (n + 1) ε)))
    (hsupp : ∀ x, x ∉ enlargedSimplex (n + 1) ε → F x = 0) :
    enlargedNumerator ε (hF.toLp F) = ∑ i, jEps (n + 1) ε i F := by
  unfold enlargedNumerator
  exact Finset.sum_congr rfl fun i _ ↦ enlargedJQF_toLp_eq_jEps ε i F hF hsupp

/-- The denominator of the enlarged Rayleigh quotient, intrinsically on `L²`. -/
noncomputable def enlargedDenominator {k : ℕ} {ε : ℝ} (f : EnlargedLp k ε) : ℝ := ‖f‖ ^ 2

theorem continuous_enlargedDenominator {k : ℕ} {ε : ℝ} :
    Continuous (enlargedDenominator : EnlargedLp k ε → ℝ) := by
  unfold enlargedDenominator
  fun_prop

/-- Concrete integral formula for the intrinsic denominator. -/
theorem enlargedDenominator_toLp {k : ℕ} {ε : ℝ} (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (hF : MemLp F 2 (volume.restrict (enlargedSimplex k ε))) :
    enlargedDenominator (hF.toLp F) = ∫ x in enlargedSimplex k ε, (F x) ^ 2 := by
  rw [enlargedDenominator, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hx]
  simp [sq]

/-- The intrinsic enlarged Rayleigh quotient. -/
noncomputable def enlargedRayleigh {k : ℕ} (ε : ℝ) (f : EnlargedLp k ε) : ℝ :=
  enlargedNumerator ε f / enlargedDenominator f

theorem enlargedRayleigh_eq_shared {k : ℕ} (ε : ℝ) (f : EnlargedLp k ε) :
    enlargedRayleigh ε f = (∑ m, PrimeGaps.JEps ε m f) / ‖f‖ ^ 2 := by
  rw [enlargedRayleigh, enlargedNumerator, enlargedDenominator]
  simp_rw [enlargedJQF_eq_JEps]
  congr 2

theorem continuousAt_enlargedRayleigh {k : ℕ} (ε : ℝ)
    (f : EnlargedLp k ε) (hf : enlargedDenominator f ≠ 0) :
    ContinuousAt (enlargedRayleigh ε) f :=
  (continuous_enlargedNumerator ε).continuousAt.div
    continuous_enlargedDenominator.continuousAt hf

theorem enlargedRayleigh_toLp_eq_qEps {n : ℕ} (ε : ℝ) (F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hF : MemLp F 2 (volume.restrict (enlargedSimplex (n + 1) ε)))
    (hsupp : ∀ x, x ∉ enlargedSimplex (n + 1) ε → F x = 0) :
    enlargedRayleigh ε (hF.toLp F) = qEps (n + 1) ε F := by
  rw [enlargedRayleigh, qEps, enlargedNumerator_toLp ε F hF hsupp, enlargedDenominator_toLp F hF]

theorem dist_toLp_toLp_eq_eLpNorm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (F G : α → ℝ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    dist (hF.toLp F) (hG.toLp G) = (eLpNorm (fun x ↦ F x - G x) 2 μ).toReal := by
  rw [Lp.dist_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
  filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with x hxF hxG
  simp [hxF, hxG]

/-- **Recovery (`ε = 0`).** For a genuine function `G` that is square-integrable on the
simplex and **vanishes off `𝓡 (n+1)`**, the shrunken marginal `jEps (n+1) 0 i G` equals
the 600 marginal `PrimeGaps.J i (G.toLp)`.  The support hypothesis is essential: `jEps`
integrates the inner coordinate over `[0, ∞)`, so without `G` vanishing beyond the
simplex face the unbounded tail does not match `PrimeGaps.J`'s truncated `[0, 1-∑t]`
integral.  (The earlier `⇑F`-form was *false* precisely because the `Lp` representative
is unconstrained off the null simplex complement.) -/
theorem jEps_zero {n : ℕ} (i : Fin (n + 1)) (G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hmem : MemLp G 2 (volume.restrict (𝓡 (n + 1))))
    (hsupp : ∀ x, x ∉ 𝓡 (n + 1) → G x = 0) :
    jEps (n + 1) 0 i G = PrimeGaps.J i (hmem.toLp G) := by
  rw [PrimeGaps.J_toLp_eq_iterated n i G hmem, jEps, shrunkenSlice_zero]
  refine setIntegral_congr_fun isClosed_scaledStdSimplex.measurableSet (fun t ht ↦ ?_)
  have htmem := ht
  obtain ⟨htnn, htsum⟩ := htmem
  congr 1
  have hins : ∀ s : ℝ, G (WithLp.toLp 2 (sliceInsert (n + 1) i s t)) = G (insertLp i s t) := by
    intro s
    congr 1
    rw [insertLp, sliceInsert_eq_insertNth i s t]
  simp_rw [hins]
  have hvanish : ∀ s ∈ Set.Ioi (1 - ∑ j, t j), G (insertLp i s t) = 0 := by
    intro s hs
    apply hsupp
    rw [EuclideanSpace.mem_scaledStdSimplex_iff]
    rintro ⟨ - , hsum⟩
    rw [insertLp, WithLp.ofLp_toLp, insertNth_sum] at hsum
    simp only [Set.mem_Ioi] at hs
    have hsum' : s + ∑ j, t j ≤ 1 := hsum
    linarith [hs]
  rw [← MeasureTheory.integral_indicator measurableSet_Ici,
    ← MeasureTheory.integral_indicator measurableSet_Icc]
  refine congrArg _ (funext fun s ↦ ?_)
  by_cases hIcc : s ∈ Set.Icc (0 : ℝ) (1 - ∑ j, t j)
  · rw [Set.indicator_of_mem hIcc, Set.indicator_of_mem (Set.mem_Ici.mpr hIcc.1)]
  · rw [Set.indicator_of_notMem hIcc]
    by_cases hIci : s ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem hIci]
      simp only [Set.mem_Ici] at hIci
      simp only [Set.mem_Icc, not_and, not_le] at hIcc
      exact hvanish s (Set.mem_Ioi.mpr (hIcc hIci))
    · rw [Set.indicator_of_notMem hIci]

/-- **Recovery (`ε = 0`) for the witness ratio.** -/
theorem qEps_zero {n : ℕ} (G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hmem : MemLp G 2 (volume.restrict (𝓡 (n + 1))))
    (hsupp : ∀ x, x ∉ 𝓡 (n + 1) → G x = 0) :
    qEps (n + 1) 0 G = (∑ i, PrimeGaps.J i (hmem.toLp G)) / ‖hmem.toLp G‖ ^ 2 := by
  unfold qEps
  rw [enlargedSimplex_zero]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    exact jEps_zero i G hmem hsupp
  · exact (PrimeGaps.I_toLp_eq (n + 1) G hmem).symm

end Gaps246
end

/- PrimeGapsTheory.Gap246.Sieve.Certificate.ExplicitToAbstract -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/





/-! # From explicit to abstract epsilon-enlarged certificates

This file realizes an explicit rational certificate by its monomial-symmetric polynomial on the
enlarged simplex and evaluates the resulting analytic quadratic forms.
-/


open scoped Nat

open Finset MeasureTheory EuclideanSpace
open scoped PrimeGaps BigOperators

namespace PrimeGaps

/-- The monomial belonging to an exponent vector. -/
noncomputable def exponentMonomial {k : ℕ} (A : Fin k → ℕ) (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∏ i, x i ^ A i

/-- The monomial-symmetric polynomial with exponent signature `α`. -/
noncomputable def monomialSymmetric (k : ℕ) (α : Multiset ℕ) (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ A ∈ α.embeddings k, exponentMonomial A x

/-- The polynomial basis element represented by `(a, α)` in an explicit certificate. -/
noncomputable def epsBasis (k : ℕ) (ε : ℝ) (a : ℕ) (α : Multiset ℕ)
    (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (1 + ε - ∑ i, x i) ^ a * monomialSymmetric k α x

/-- The polynomial represented by an explicit certificate. -/
noncomputable def EpsCertificateExplicit.polynomial {k : ℕ} {ε : ℚ}
    (ct : EpsCertificateExplicit k ε) (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ i, (ct.coeff i : ℝ) * epsBasis k (ε : ℝ) (ct.a i) (ct.α i) x

theorem sum_eq_of_mem_embeddings {k : ℕ} {α : Multiset ℕ} {A : Fin k → ℕ}
    (hA : A ∈ α.embeddings k) : ∑ i, A i = α.sum := by
  rw [Multiset.mem_embeddings_iff] at hA
  have hsum := congrArg Multiset.sum hA
  have sum_filter_ne_zero (m : Multiset ℕ) : (m.filter (· ≠ 0)).sum = m.sum := by
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons a m ih => by_cases ha : a = 0 <;> simp [ha, ih]
  rw [sum_filter_ne_zero, sum_filter_ne_zero] at hsum
  simpa [List.sum_ofFn] using hsum

theorem continuous_exponentMonomial {k : ℕ} (A : Fin k → ℕ) : Continuous (exponentMonomial A) := by
  unfold exponentMonomial
  fun_prop

theorem continuous_monomialSymmetric (k : ℕ) (α : Multiset ℕ) :
    Continuous (monomialSymmetric k α) := by
  unfold monomialSymmetric
  exact continuous_finsetSum _ fun A _ ↦ continuous_exponentMonomial A

theorem continuous_epsBasis (k : ℕ) (ε : ℝ) (a : ℕ) (α : Multiset ℕ) :
    Continuous (epsBasis k ε a α) := by
  unfold epsBasis
  exact (show Continuous (fun x : EuclideanSpace ℝ (Fin k) ↦
    (1 + ε - ∑ i, x i) ^ a) by fun_prop).mul (continuous_monomialSymmetric k α)

theorem EpsCertificateExplicit.continuous_polynomial {k : ℕ} {ε : ℚ}
    (ct : EpsCertificateExplicit k ε) : Continuous ct.polynomial := by
  unfold polynomial
  exact continuous_finsetSum _ fun i _ ↦
    continuous_const.mul (continuous_epsBasis k (ε : ℝ) (ct.a i) (ct.α i))

/-- The polynomial represented by an explicit certificate belongs to the required `L²` space. -/
theorem EpsCertificateExplicit.polynomial_memLp {k : ℕ} {ε : ℚ} (ct : EpsCertificateExplicit k ε) :
    MemLp ct.polynomial 2 (volume.restrict 𝓡(k, 1 + (ε : ℝ))) := by
  haveI : IsFiniteMeasure (volume.restrict 𝓡(k, 1 + (ε : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (isCompact_scaledStdSimplex (k := k) (s := 1 + (ε : ℝ))).measure_lt_top⟩
  obtain ⟨C, hC⟩ :=
    (isCompact_scaledStdSimplex (k := k) (s := 1 + (ε : ℝ))).exists_bound_of_continuousOn
      ct.continuous_polynomial.continuousOn
  refine MemLp.of_bound ct.continuous_polynomial.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' (isClosed_scaledStdSimplex (k := k) (s := 1 + (ε : ℝ))).measurableSet]
  exact Filter.Eventually.of_forall hC

theorem epsBasis_pair_integral {k : ℕ} {ε : ℚ} (hε : 0 ≤ 1 + ε)
    (a₁ : ℕ) (α₁ : Multiset ℕ) (a₂ : ℕ) (α₂ : Multiset ℕ) :
    (∫ x in 𝓡(k, 1 + (ε : ℝ)), epsBasis k (ε : ℝ) a₁ α₁ x * epsBasis k (ε : ℝ) a₂ α₂ x) =
      (IEpsExplicit k ε a₁ α₁ a₂ α₂ : ℚ) := by
  classical
  unfold epsBasis monomialSymmetric exponentMonomial IEpsExplicit facMoment
  push_cast
  rw [show (fun x : EuclideanSpace ℝ (Fin k) ↦
      ((1 + (ε : ℝ) - ∑ i, x i) ^ a₁ * ∑ A ∈ α₁.embeddings k, ∏ i, x i ^ A i) *
        ((1 + (ε : ℝ) - ∑ i, x i) ^ a₂ * ∑ B ∈ α₂.embeddings k, ∏ i, x i ^ B i)) =
      fun x ↦ ∑ A ∈ α₁.embeddings k, ∑ B ∈ α₂.embeddings k,
        ((1 + (ε : ℝ) - ∑ i, x i) ^ a₁ * ∏ i, x i ^ A i) *
          ((1 + (ε : ℝ) - ∑ i, x i) ^ a₂ * ∏ i, x i ^ B i) by
    funext x
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]]
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A hA
    rw [integral_finsetSum]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro B hB
      rw [show (fun x : EuclideanSpace ℝ (Fin k) ↦
          ((1 + (ε : ℝ) - ∑ i, x i) ^ a₁ * ∏ i, x i ^ A i) *
            ((1 + (ε : ℝ) - ∑ i, x i) ^ a₂ * ∏ i, x i ^ B i)) =
          fun x ↦ (1 + (ε : ℝ) - ∑ i, x i) ^ (a₁ + a₂) *
            ∏ i, x i ^ (A i + B i) by
        funext x
        simp_rw [pow_add, Finset.prod_mul_distrib]
        ring]
      change (∫ x in 𝓡(k, 1 + (ε : ℝ)),
        (1 + (ε : ℝ) - ∑ i, x i) ^ (a₁ + a₂) * ∏ i, x i ^ (A i + B i)) = _
      rw [dirichlet_scaled k (a₁ + a₂) (fun i ↦ A i + B i) (1 + (ε : ℝ))]
      · rw [sum_add_distrib, sum_eq_of_mem_embeddings hA, sum_eq_of_mem_embeddings hB]
        push_cast
        ring
      · exact_mod_cast hε
    · intro B hB
      exact (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin k) ↦
        ((1 + (ε : ℝ) - ∑ i, x i) ^ a₁ * ∏ i, x i ^ A i) * ((1 + (ε : ℝ) - ∑ i, x i) ^ a₂ *
            ∏ i, x i ^ B i))).continuousOn.integrableOn_compact
            (isCompact_scaledStdSimplex (k := k) (s := 1 + (ε : ℝ)))
  · intro A hA
    apply integrable_finsetSum
    intro B hB
    exact (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin k) ↦
      ((1 + (ε : ℝ) - ∑ i, x i) ^ a₁ * ∏ i, x i ^ A i) * ((1 + (ε : ℝ) - ∑ i, x i) ^ a₂ *
          ∏ i, x i ^ B i))).continuousOn.integrableOn_compact
            (isCompact_scaledStdSimplex (k := k) (s := 1 + (ε : ℝ)))

/-- The analytic witness represented by an explicit certificate. -/
noncomputable def EpsCertificateExplicit.toLp {k : ℕ} {ε : ℚ} (ct : EpsCertificateExplicit k ε) :
    Lp ℝ 2 (volume.restrict 𝓡(k, 1 + (ε : ℝ))) :=
  ct.polynomial_memLp.toLp ct.polynomial

theorem EpsCertificateExplicit.norm_sq_toLp {k : ℕ} {ε : ℚ} (ct : EpsCertificateExplicit k ε) :
    ‖ct.toLp‖ ^ 2 = ∫ x in 𝓡(k, 1 + (ε : ℝ)), ct.polynomial x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ct.polynomial_memLp.coeFn_toLp] with x hx
  rw [show (ct.toLp : EuclideanSpace ℝ (Fin k) → ℝ) x = ct.polynomial x from hx]
  simp [sq]

/-- Evaluation of the denominator of the analytic witness by the explicit rational Gram form. -/
theorem EpsCertificateExplicit.norm_sq_eq_explicit {k : ℕ} {ε : ℚ}
    (ct : EpsCertificateExplicit k ε) (hε : 0 ≤ 1 + ε) :
    ‖ct.toLp‖ ^ 2 = ((∑ i, ∑ j, ct.coeff i * ct.coeff j *
      IEpsExplicit k ε (ct.a i) (ct.α i) (ct.a j) (ct.α j) : ℚ) : ℝ) := by
  classical
  rw [ct.norm_sq_toLp]
  unfold polynomial
  rw [PrimeGaps.setIntegral_sq_sum (isCompact_scaledStdSimplex (k := k) (s := 1 + (ε : ℝ)))
    (fun i ↦ (ct.coeff i : ℝ)) (fun i ↦ epsBasis k (ε : ℝ) (ct.a i) (ct.α i))
    (fun i ↦ continuous_epsBasis k (ε : ℝ) (ct.a i) (ct.α i))]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [epsBasis_pair_integral hε (ct.a i) (ct.α i) (ct.a j) (ct.α j)]

/-- Evaluation of a shifted monomial on the shrunken simplex. -/
theorem shiftedMonomial_integral (K e : ℕ) (ε : ℚ) (hε1 : ε ≤ 1) (C : Fin K → ℕ) :
    (∫ x in 𝓡(K, 1 - (ε : ℝ)), (1 + (ε : ℝ) - ∑ i, x i) ^ e * ∏ i, x i ^ C i) =
      (radialExplicit (K + ∑ i, C i) ε e : ℚ) * ∏ i, (C i)! := by
  classical
  unfold radialExplicit
  push_cast
  rw [show (fun x : EuclideanSpace ℝ (Fin K) ↦ (1 + (ε : ℝ) - ∑ i, x i) ^ e * ∏ i, x i ^ C i) =
      fun x ↦ ∑ m ∈ Finset.range (e + 1), ((e.choose m : ℝ) * (2 * (ε : ℝ)) ^ (e - m)) *
          (((1 - (ε : ℝ)) - ∑ i, x i) ^ m * ∏ i, x i ^ C i) by
    funext x
    rw [show 1 + (ε : ℝ) - ∑ i, x i =
      ((1 - (ε : ℝ)) - ∑ i, x i) + 2 * (ε : ℝ) by ring, add_pow]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    ring]
  rw [integral_finsetSum]
  · rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    rw [integral_const_mul]
    change _ * (∫ x in 𝓡(K, 1 - (ε : ℝ)),
      ((1 - (ε : ℝ)) - ∑ i, x i) ^ m * ∏ i, x i ^ C i) = _
    rw [dirichlet_scaled K m C (1 - (ε : ℝ))]
    · push_cast
      ring_nf
    · exact_mod_cast sub_nonneg.mpr hε1
  · intro m _
    exact (continuous_const.mul (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin K) ↦
        ((1 - (ε : ℝ)) - ∑ i, x i) ^ m * ∏ i, x i ^ C i))).continuousOn.integrableOn_compact
          (isCompact_scaledStdSimplex (k := K) (s := 1 - (ε : ℝ)))

/-- The certificate polynomial, extended by zero away from its enlarged simplex. -/
noncomputable def EpsCertificateExplicit.supportedPolynomial {k : ℕ} {ε : ℚ}
    (ct : EpsCertificateExplicit k ε) : EuclideanSpace ℝ (Fin k) → ℝ :=
  𝓡(k, 1 + (ε : ℝ)).indicator ct.polynomial

theorem EpsCertificateExplicit.supportedPolynomial_memLp {k : ℕ} {ε : ℚ}
    (ct : EpsCertificateExplicit k ε) :
    MemLp ct.supportedPolynomial 2 (volume.restrict 𝓡(k, 1 + (ε : ℝ))) :=
  ct.polynomial_memLp.indicator
    (isClosed_scaledStdSimplex (k := k) (s := 1 + (ε : ℝ))).measurableSet

theorem EpsCertificateExplicit.supported_toLp_eq {k : ℕ} {ε : ℚ} (ct : EpsCertificateExplicit k ε) :
    ct.supportedPolynomial_memLp.toLp ct.supportedPolynomial = ct.toLp := by
  apply MemLp.toLp_congr
  filter_upwards [ae_restrict_mem
    (isClosed_scaledStdSimplex (k := k) (s := 1 + (ε : ℝ))).measurableSet] with x hx
  exact Set.indicator_of_mem hx ct.polynomial

/-- The available length in the isolated coordinate above an outer point. -/
noncomputable def epsOuterFace {n : ℕ} (ε : ℝ) (t : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 + ε - ∑ i, t i

/-- The monomial in the coordinates remaining after coordinate `m` is isolated. -/
noncomputable def residualMonomial {n : ℕ} (m : Fin (n + 1)) (A : Fin (n + 1) → ℕ)
    (t : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i, t i ^ A (m.succAbove i)

@[fun_prop]
theorem continuous_epsOuterFace {n : ℕ} (ε : ℝ) : Continuous (epsOuterFace (n := n) ε) := by
  unfold epsOuterFace
  fun_prop

@[fun_prop]
theorem continuous_residualMonomial {n : ℕ} (m : Fin (n + 1)) (A : Fin (n + 1) → ℕ) :
    Continuous (residualMonomial m A) := by
  unfold residualMonomial
  fun_prop

theorem sum_sliceInsert {n : ℕ} (m : Fin (n + 1)) (s : ℝ) (t : EuclideanSpace ℝ (Fin n)) :
    ∑ i, (WithLp.toLp 2 (Gaps246.sliceInsert (n + 1) m s t) :
      EuclideanSpace ℝ (Fin (n + 1))) i = s + ∑ i, t i := by
  rw [show Gaps246.sliceInsert (n + 1) m s t.ofLp =
    m.insertNth s (fun i ↦ t i) from Gaps246.sliceInsert_eq_insertNth m s t]
  exact Fin.sum_insertNth m s (fun i ↦ t i)

theorem exponentMonomial_sliceInsert {n : ℕ} (m : Fin (n + 1)) (A : Fin (n + 1) → ℕ)
    (s : ℝ) (t : EuclideanSpace ℝ (Fin n)) :
    exponentMonomial A (WithLp.toLp 2 (Gaps246.sliceInsert (n + 1) m s t)) =
      s ^ A m * residualMonomial m A t := by
  unfold exponentMonomial residualMonomial
  rw [show Gaps246.sliceInsert (n + 1) m s t.ofLp =
    m.insertNth s (fun i ↦ t i) from Gaps246.sliceInsert_eq_insertNth m s t]
  rw [Fin.prod_univ_succAbove _ m]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem epsOuterFace_nonneg {n : ℕ} {ε : ℚ} (hε : 0 ≤ ε)
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ 𝓡(n, 1 - (ε : ℝ))) :
    0 ≤ epsOuterFace (ε : ℝ) t := by
  unfold epsOuterFace
  have hεR : (0 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε
  calc 0
      ≤ 2 * (ε : ℝ) := mul_nonneg (by norm_num) hεR
    _ = (1 + (ε : ℝ)) - (1 - (ε : ℝ)) := by ring
    _ ≤ (1 + (ε : ℝ)) - ∑ i, t i := sub_le_sub_left ht.2 _

theorem sliceInsert_mem_scaledStdSimplex {n : ℕ} {ε : ℚ}
    (m : Fin (n + 1)) {s : ℝ} {t : EuclideanSpace ℝ (Fin n)}
    (ht : t ∈ 𝓡(n, 1 - (ε : ℝ))) (hs0 : 0 ≤ s)
    (hs : s ≤ epsOuterFace (ε : ℝ) t) :
    (WithLp.toLp 2 (Gaps246.sliceInsert (n + 1) m s t) :
      EuclideanSpace ℝ (Fin (n + 1))) ∈ 𝓡(n + 1, 1 + (ε : ℝ)) := by
  rw [mem_scaledStdSimplex_iff]
  constructor
  · intro i
    rw [show Gaps246.sliceInsert (n + 1) m s t.ofLp =
      m.insertNth s (fun i ↦ t i) from Gaps246.sliceInsert_eq_insertNth m s t]
    refine Fin.succAboveCases m ?_ (fun j ↦ ?_) i
    · simpa using hs0
    · simp [ht.1 j]
  · rw [sum_sliceInsert m]
    unfold epsOuterFace at hs
    exact (le_sub_iff_add_le).mp hs

theorem sliceInsert_notMem_scaledStdSimplex {n : ℕ} {ε : ℚ}
    (m : Fin (n + 1)) {s : ℝ} {t : EuclideanSpace ℝ (Fin n)}
    (hs : epsOuterFace (ε : ℝ) t < s) :
    (WithLp.toLp 2 (Gaps246.sliceInsert (n + 1) m s t) :
      EuclideanSpace ℝ (Fin (n + 1))) ∉ 𝓡(n + 1, 1 + (ε : ℝ)) := by
  intro hmem
  have hsum := hmem.2
  rw [sum_sliceInsert m] at hsum
  unfold epsOuterFace at hs
  exact (not_lt_of_ge hsum) ((sub_lt_iff_lt_add).mp hs)

/-- The coordinate marginal of one monomial-symmetric basis polynomial. -/
noncomputable def epsBasisMarginal {n : ℕ} (m : Fin (n + 1)) (ε : ℝ)
    (a : ℕ) (α : Multiset ℕ) (t : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ A ∈ α.embeddings (n + 1), ((a ! * (A m)! : ℝ) / (a + A m + 1)!) *
      epsOuterFace ε t ^ (a + A m + 1) * residualMonomial m A t

@[fun_prop]
theorem continuous_epsBasisMarginal {n : ℕ} (m : Fin (n + 1)) (ε : ℝ)
    (a : ℕ) (α : Multiset ℕ) : Continuous (epsBasisMarginal m ε a α) := by
  unfold epsBasisMarginal
  exact continuous_finsetSum _ fun A _ ↦ by fun_prop

theorem epsBasis_sliceInsert {n : ℕ} (m : Fin (n + 1)) (ε : ℝ)
    (a : ℕ) (α : Multiset ℕ) (s : ℝ) (t : EuclideanSpace ℝ (Fin n)) :
    epsBasis (n + 1) ε a α (WithLp.toLp 2 (Gaps246.sliceInsert (n + 1) m s t)) =
      ∑ A ∈ α.embeddings (n + 1), (epsOuterFace ε t - s) ^ a *
          (s ^ A m * residualMonomial m A t) := by
  classical
  unfold epsBasis monomialSymmetric
  rw [sum_sliceInsert m, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  rw [exponentMonomial_sliceInsert]
  unfold epsOuterFace
  ring_nf

theorem epsBasis_intervalMarginal {n : ℕ} (m : Fin (n + 1)) (ε : ℝ)
    (a : ℕ) (α : Multiset ℕ) (t : EuclideanSpace ℝ (Fin n)) :
    (∫ s in (0 : ℝ)..epsOuterFace ε t, epsBasis (n + 1) ε a α
        (WithLp.toLp 2 (Gaps246.sliceInsert (n + 1) m s t))) =
      epsBasisMarginal m ε a α t := by
  classical
  rw [intervalIntegral.integral_congr fun s _ ↦ epsBasis_sliceInsert m ε a α s t]
  rw [intervalIntegral.integral_finsetSum]
  · unfold epsBasisMarginal
    apply Finset.sum_congr rfl
    intro A _
    rw [show (fun s : ℝ ↦ (epsOuterFace ε t - s) ^ a * (s ^ A m * residualMonomial m A t)) =
        fun s ↦ residualMonomial m A t *
          ((epsOuterFace ε t - s) ^ a * s ^ A m) by
      funext s
      ring]
    rw [intervalIntegral.integral_const_mul, PrimeGaps.integral_complement_pow_mul_pow_all]
    ring
  · intro A _
    exact (by fun_prop : Continuous (fun s : ℝ ↦ (epsOuterFace ε t - s) ^ a *
        (s ^ A m * residualMonomial m A t))).intervalIntegrable _ _

theorem epsBasis_supportedMarginal {n : ℕ} {ε : ℚ} (hε : 0 ≤ ε)
    (m : Fin (n + 1)) (a : ℕ) (α : Multiset ℕ)
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ 𝓡(n, 1 - (ε : ℝ))) :
    (∫ s in Set.Ici (0 : ℝ), 𝓡(n + 1, 1 + (ε : ℝ)).indicator (epsBasis (n + 1) (ε : ℝ) a α)
        (WithLp.toLp 2 (Gaps246.sliceInsert (n + 1) m s t))) =
      epsBasisMarginal m (ε : ℝ) a α t := by
  let c := epsOuterFace (ε : ℝ) t
  let f : ℝ → ℝ := fun s ↦ 𝓡(n + 1, 1 + (ε : ℝ)).indicator (epsBasis (n + 1) (ε : ℝ) a α)
      (WithLp.toLp 2 (Gaps246.sliceInsert (n + 1) m s t))
  have hc : 0 ≤ c := epsOuterFace_nonneg hε ht
  have hsupport : (∫ s in Set.Ioi (0 : ℝ), f s) = ∫ s in Set.Ioc (0 : ℝ) c, f s := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · exact Set.Ioc_subset_Ioi_self
    · intro s hs
      have hcs : c < s := not_le.mp fun h ↦ hs.2 ⟨hs.1, h⟩
      unfold f
      rw [Set.indicator_of_notMem (sliceInsert_notMem_scaledStdSimplex m hcs)]
  rw [integral_Ici_eq_integral_Ioi, hsupport, ← intervalIntegral.integral_of_le hc]
  have hon : (∫ s in (0 : ℝ)..c, f s) = ∫ s in (0 : ℝ)..c, epsBasis (n + 1) (ε : ℝ) a α
        (WithLp.toLp 2 (Gaps246.sliceInsert (n + 1) m s t)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Set.Icc (0 : ℝ) c := by simpa [Set.uIcc_of_le hc] using hs
    unfold f
    rw [Set.indicator_of_mem (sliceInsert_mem_scaledStdSimplex m ht hs'.1 hs'.2)]
  rw [hon, epsBasis_intervalMarginal]

/-- A one-coordinate marginal Gram entry before grouping exponent vectors by the exponent in the
isolated coordinate. -/
def JEpsDirect (n : ℕ) (ε : ℚ) (m : Fin (n + 1))
    (a₁ : ℕ) (α₁ : Multiset ℕ) (a₂ : ℕ) (α₂ : Multiset ℕ) : ℚ :=
  ∑ A ∈ α₁.embeddings (n + 1), ∑ B ∈ α₂.embeddings (n + 1),
    ((A m)! * a₁ ! / (a₁ + A m + 1)!) *
      ((B m)! * a₂ ! / (a₂ + B m + 1)!) *
      radialExplicit (n + ((α₁.sum - A m) + (α₂.sum - B m))) ε ((a₁ + A m + 1) + (a₂ + B m + 1)) *
      ∏ i : Fin n, (A (m.succAbove i) + B (m.succAbove i))!

theorem sum_residual_eq {n : ℕ} {α : Multiset ℕ} {m : Fin (n + 1)}
    {A : Fin (n + 1) → ℕ} (hA : A ∈ α.embeddings (n + 1)) :
    ∑ i : Fin n, A (m.succAbove i) = α.sum - A m := by
  have hsum := sum_eq_of_mem_embeddings hA
  rw [Fin.sum_univ_succAbove _ m] at hsum
  omega

theorem exponentMultiset_split {n : ℕ} (m : Fin (n + 1)) (A : Fin (n + 1) → ℕ) :
    (List.ofFn A : Multiset ℕ) =
      A m ::ₘ (List.ofFn (fun i : Fin n ↦ A (m.succAbove i)) : Multiset ℕ) := by
  induction n with
  | zero =>
    have hm : m = 0 := Fin.eq_zero m
    subst m
    simp
  | succ n ih =>
    refine Fin.cases ?_ (fun m ↦ ?_) m
    · simp [List.ofFn_succ]
    · rw [List.ofFn_succ]
      change ({A 0} : Multiset ℕ) + (List.ofFn (fun i ↦ A i.succ) : Multiset ℕ) = _
      rw [ih m (fun i ↦ A i.succ), List.ofFn_succ]
      simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]
      exact Quotient.sound (List.Perm.swap _ _ _)

theorem filter_erase_zero (α : Multiset ℕ) : (α.erase 0).filter (· ≠ 0) = α.filter (· ≠ 0) := by
  induction α using Multiset.induction_on with
  | empty => simp
  | @cons a α ih => by_cases ha : a = 0 <;> simp [ha, ih]

theorem filter_erase_ne_zero (α : Multiset ℕ) {r : ℕ} (hr : r ≠ 0) :
    (α.filter (· ≠ 0)).erase r = (α.erase r).filter (· ≠ 0) := by
  induction α using Multiset.induction_on with
  | empty => simp
  | @cons a α ih =>
    by_cases har : a = r
    · subst a
      simp [hr]
    · by_cases ha : a = 0
      · subst a
        simp [har, ih]
      · simp [har, ha, ih]

theorem mem_embeddings_iff_coord_residual {n : ℕ} {α : Multiset ℕ}
    (m : Fin (n + 1)) (A : Fin (n + 1) → ℕ) :
    A ∈ α.embeddings (n + 1) ↔ A m ∈ insert 0 α.toFinset ∧
      (fun i : Fin n ↦ A (m.succAbove i)) ∈ (α.erase (A m)).embeddings n := by
  classical
  rw [Multiset.mem_embeddings_iff, Multiset.mem_embeddings_iff, exponentMultiset_split m A]
  by_cases hr : A m = 0
  · simp [hr, filter_erase_zero]
  · constructor
    · intro h
      have hrmem : A m ∈ α := by
        have : A m ∈ (A m ::ₘ (List.ofFn (fun i : Fin n ↦ A (m.succAbove i)) : Multiset ℕ)).filter
              (· ≠ 0) := by
          simp [hr]
        rw [h] at this
        exact Multiset.mem_of_mem_filter this
      refine ⟨by simp [hr, hrmem], ?_⟩
      have := congrArg (Multiset.erase · (A m)) h
      rw [filter_erase_ne_zero α hr] at this
      simpa [hr] using this
    · rintro ⟨_, h⟩
      have hrmem : A m ∈ α := by simpa [hr] using ‹A m ∈ insert 0 α.toFinset›
      have hα : A m ::ₘ α.erase (A m) = α := Multiset.cons_erase hrmem
      rw [← hα]
      simpa [hr] using congrArg (A m ::ₘ ·) h

/-- Group a sum over exponent embeddings by the exponent in one distinguished coordinate. -/
theorem sum_embeddings_eq_sum_coord {R : Type*} [AddCommMonoid R]
    {n : ℕ} (α : Multiset ℕ) (m : Fin (n + 1))
    (f : ℕ → (Fin n → ℕ) → R) :
    ∑ A ∈ α.embeddings (n + 1), f (A m) (fun i ↦ A (m.succAbove i)) =
      ∑ r ∈ insert 0 α.toFinset, ∑ C ∈ (α.erase r).embeddings n, f r C := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := insert 0 α.toFinset)
    (fun A hA ↦ (mem_embeddings_iff_coord_residual m A).mp hA |>.1)
    (fun A ↦ f (A m) (fun i ↦ A (m.succAbove i)))]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_bij (fun A _ ↦ fun i ↦ A (m.succAbove i))
  · intro A hA
    obtain ⟨hA', hcoord⟩ := Finset.mem_filter.mp hA
    rw [← hcoord]
    exact (mem_embeddings_iff_coord_residual m A).mp hA' |>.2
  · intro A₁ hA₁ A₂ hA₂ heq
    have hcoord₁ := (Finset.mem_filter.mp hA₁).2
    have hcoord₂ := (Finset.mem_filter.mp hA₂).2
    funext i
    refine Fin.succAboveCases m ?_ (fun j ↦ ?_) i
    · exact hcoord₁.trans hcoord₂.symm
    · exact congr_fun heq j
  · intro C hC
    let A : Fin (n + 1) → ℕ := m.insertNth r C
    have hA : A ∈ α.embeddings (n + 1) := (mem_embeddings_iff_coord_residual m A).mpr <| by
      simpa [A] using And.intro hr hC
    refine ⟨A, Finset.mem_filter.mpr ⟨hA, by simp [A]⟩, ?_⟩
    funext i
    simp [A]
  · intro A hA
    rw [(Finset.mem_filter.mp hA).2]

theorem epsBasisMarginal_pair_integral {n : ℕ} {ε : ℚ} (hε1 : ε ≤ 1)
    (m : Fin (n + 1)) (a₁ : ℕ) (α₁ : Multiset ℕ) (a₂ : ℕ) (α₂ : Multiset ℕ) :
    (∫ t in 𝓡(n, 1 - (ε : ℝ)),
      epsBasisMarginal m (ε : ℝ) a₁ α₁ t * epsBasisMarginal m (ε : ℝ) a₂ α₂ t) =
      (JEpsDirect n ε m a₁ α₁ a₂ α₂ : ℚ) := by
  classical
  unfold epsBasisMarginal JEpsDirect
  push_cast
  rw [show (fun t : EuclideanSpace ℝ (Fin n) ↦ (∑ A ∈ α₁.embeddings (n + 1),
        ((a₁ ! : ℝ) * (A m)! / (a₁ + A m + 1)!) *
          epsOuterFace (ε : ℝ) t ^ (a₁ + A m + 1) * residualMonomial m A t) *
      (∑ B ∈ α₂.embeddings (n + 1),
        ((a₂ ! : ℝ) * (B m)! / (a₂ + B m + 1)!) *
          epsOuterFace (ε : ℝ) t ^ (a₂ + B m + 1) * residualMonomial m B t)) =
      fun t ↦ ∑ A ∈ α₁.embeddings (n + 1), ∑ B ∈ α₂.embeddings (n + 1),
        (((a₁ ! : ℝ) * (A m)! / (a₁ + A m + 1)!) *
          epsOuterFace (ε : ℝ) t ^ (a₁ + A m + 1) * residualMonomial m A t) *
        (((a₂ ! : ℝ) * (B m)! / (a₂ + B m + 1)!) *
          epsOuterFace (ε : ℝ) t ^ (a₂ + B m + 1) * residualMonomial m B t) by
    funext t
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro A hA
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro B hB
      let C : Fin n → ℕ := fun i ↦ A (m.succAbove i) + B (m.succAbove i)
      rw [show (fun t : EuclideanSpace ℝ (Fin n) ↦
          (((a₁ ! : ℝ) * (A m)! / (a₁ + A m + 1)!) *
            epsOuterFace (ε : ℝ) t ^ (a₁ + A m + 1) * residualMonomial m A t) *
          (((a₂ ! : ℝ) * (B m)! / (a₂ + B m + 1)!) *
            epsOuterFace (ε : ℝ) t ^ (a₂ + B m + 1) * residualMonomial m B t)) =
          fun t ↦ (((a₁ ! : ℝ) * (A m)! / (a₁ + A m + 1)!) *
            ((a₂ ! : ℝ) * (B m)! / (a₂ + B m + 1)!)) *
            ((1 + (ε : ℝ) - ∑ i, t i) ^
              ((a₁ + A m + 1) + (a₂ + B m + 1)) * ∏ i, t i ^ C i) by
        funext t
        unfold epsOuterFace residualMonomial C
        simp_rw [pow_add, Finset.prod_mul_distrib]
        ring]
      rw [integral_const_mul,
        shiftedMonomial_integral n ((a₁ + A m + 1) + (a₂ + B m + 1)) ε hε1 C]
      rw [show ∑ i, C i = (α₁.sum - A m) + (α₂.sum - B m) by
        unfold C
        rw [sum_add_distrib, sum_residual_eq hA, sum_residual_eq hB]]
      push_cast
      ring
    · intro B _
      exact (by fun_prop : Continuous (fun t : EuclideanSpace ℝ (Fin n) ↦
        (((a₁ ! : ℝ) * (A m)! / (a₁ + A m + 1)!) *
          epsOuterFace (ε : ℝ) t ^ (a₁ + A m + 1) * residualMonomial m A t) *
        (((a₂ ! : ℝ) * (B m)! / (a₂ + B m + 1)!) *
          epsOuterFace (ε : ℝ) t ^ (a₂ + B m + 1) *
            residualMonomial m B t))).continuousOn.integrableOn_compact
            (isCompact_scaledStdSimplex (k := n) (s := 1 - (ε : ℝ)))
  · intro A _
    apply integrable_finsetSum
    intro B _
    exact (by fun_prop : Continuous (fun t : EuclideanSpace ℝ (Fin n) ↦
      (((a₁ ! : ℝ) * (A m)! / (a₁ + A m + 1)!) *
        epsOuterFace (ε : ℝ) t ^ (a₁ + A m + 1) * residualMonomial m A t) *
      (((a₂ ! : ℝ) * (B m)! / (a₂ + B m + 1)!) *
        epsOuterFace (ε : ℝ) t ^ (a₂ + B m + 1) *
          residualMonomial m B t))).continuousOn.integrableOn_compact
          (isCompact_scaledStdSimplex (k := n) (s := 1 - (ε : ℝ)))

/-- A single grouped summand of `JEpsExplicit`: the contribution of the pinned exponents
`r₁, r₂` together with the remaining exponent vectors `C₁, C₂`, consisting of the two radial
Beta factors, the radial integral `radialExplicit`, and the factorial moment `∏ (C₁ i + C₂ i)!`. -/
def JEpsGroupedTerm (n : ℕ) (ε : ℚ) (a₁ : ℕ) (α₁ : Multiset ℕ)
    (a₂ : ℕ) (α₂ : Multiset ℕ) (r₁ : ℕ) (C₁ : Fin n → ℕ) (r₂ : ℕ)
    (C₂ : Fin n → ℕ) : ℚ :=
  (r₁ ! * a₁ ! / (a₁ + r₁ + 1)!) *
    (r₂ ! * a₂ ! / (a₂ + r₂ + 1)!) *
    radialExplicit (n + ((α₁.sum - r₁) + (α₂.sum - r₂))) ε ((a₁ + r₁ + 1) + (a₂ + r₂ + 1)) *
    ∏ i, (C₁ i + C₂ i)!

theorem JEpsDirect_eq_explicit {n : ℕ} (ε : ℚ) (m : Fin (n + 1))
    (a₁ : ℕ) (α₁ : Multiset ℕ) (a₂ : ℕ) (α₂ : Multiset ℕ) :
    JEpsDirect n ε m a₁ α₁ a₂ α₂ = JEpsExplicit (n + 1) ε a₁ α₁ a₂ α₂ := by
  classical
  unfold JEpsDirect JEpsExplicit facMoment
  change (∑ A ∈ α₁.embeddings (n + 1), ∑ B ∈ α₂.embeddings (n + 1),
    JEpsGroupedTerm n ε a₁ α₁ a₂ α₂ (A m) (fun i ↦ A (m.succAbove i))
      (B m) (fun i ↦ B (m.succAbove i))) = _
  rw [sum_embeddings_eq_sum_coord α₁ m (fun r₁ C₁ ↦ ∑ B ∈ α₂.embeddings (n + 1),
      JEpsGroupedTerm n ε a₁ α₁ a₂ α₂ r₁ C₁ (B m) (fun i ↦ B (m.succAbove i)))]
  apply Finset.sum_congr rfl
  intro r₁ _
  have hgroup (C₁ : Fin n → ℕ) : (∑ B ∈ α₂.embeddings (n + 1),
        JEpsGroupedTerm n ε a₁ α₁ a₂ α₂ r₁ C₁ (B m) (fun i ↦ B (m.succAbove i))) =
      ∑ r₂ ∈ insert 0 α₂.toFinset, ∑ C₂ ∈ (α₂.erase r₂).embeddings n,
        JEpsGroupedTerm n ε a₁ α₁ a₂ α₂ r₁ C₁ r₂ C₂ :=
    sum_embeddings_eq_sum_coord α₂ m _
  simp_rw [hgroup]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r₂ _
  unfold JEpsGroupedTerm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C₁ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C₂ _
  push_cast
  ring_nf
  rfl

theorem epsBasis_supported_integrableOn_Ici {n : ℕ} {ε : ℚ} (hε : 0 ≤ ε)
    (m : Fin (n + 1)) (a : ℕ) (α : Multiset ℕ)
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ 𝓡(n, 1 - (ε : ℝ))) :
    IntegrableOn (fun s : ℝ ↦ 𝓡(n + 1, 1 + (ε : ℝ)).indicator (epsBasis (n + 1) (ε : ℝ) a α)
        (WithLp.toLp 2 (Gaps246.sliceInsert (n + 1) m s t))) (Set.Ici 0) := by
  let c := epsOuterFace (ε : ℝ) t
  let f : ℝ → ℝ := fun s ↦ 𝓡(n + 1, 1 + (ε : ℝ)).indicator (epsBasis (n + 1) (ε : ℝ) a α)
      (WithLp.toLp 2 (Gaps246.sliceInsert (n + 1) m s t))
  let g : ℝ → ℝ := fun s ↦ epsBasis (n + 1) (ε : ℝ) a α
    (WithLp.toLp 2 (Gaps246.sliceInsert (n + 1) m s t))
  have hc : 0 ≤ c := epsOuterFace_nonneg hε ht
  have hg : Continuous g := by
    unfold g
    apply (continuous_epsBasis (n + 1) (ε : ℝ) a α).comp
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro j
    unfold Gaps246.sliceInsert
    split_ifs <;> fun_prop
  have hgInt : IntegrableOn g (Set.Icc 0 c) := hg.continuousOn.integrableOn_compact isCompact_Icc
  have hfInt : IntegrableOn f (Set.Icc 0 c) := by
    refine hgInt.congr_fun ?_ measurableSet_Icc
    intro s hs
    unfold f g
    rw [Set.indicator_of_mem (sliceInsert_mem_scaledStdSimplex m ht hs.1 hs.2)]
  apply hfInt.of_forall_sdiff_eq_zero measurableSet_Ici
  intro s hs
  have hcs : c < s := not_le.mp fun h ↦ hs.2 ⟨hs.1, h⟩
  unfold f
  rw [Set.indicator_of_notMem (sliceInsert_notMem_scaledStdSimplex m hcs)]

theorem EpsCertificateExplicit.supportedPolynomial_eq_sum {n : ℕ} {ε : ℚ}
    (ct : EpsCertificateExplicit (n + 1) ε) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ct.supportedPolynomial x = ∑ i, (ct.coeff i : ℝ) * 𝓡(n + 1, 1 + (ε : ℝ)).indicator
        (epsBasis (n + 1) (ε : ℝ) (ct.a i) (ct.α i)) x := by
  classical
  by_cases hx : x ∈ 𝓡(n + 1, 1 + (ε : ℝ))
  · simp [supportedPolynomial, polynomial, hx]
  · simp [supportedPolynomial, Set.indicator_of_notMem hx]

/-- The concrete coordinate marginal of a certificate polynomial. -/
noncomputable def EpsCertificateExplicit.marginalPolynomial {n : ℕ} {ε : ℚ}
    (ct : EpsCertificateExplicit (n + 1) ε) (m : Fin (n + 1))
    (t : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, (ct.coeff i : ℝ) * epsBasisMarginal m (ε : ℝ) (ct.a i) (ct.α i) t

theorem EpsCertificateExplicit.inner_supportedPolynomial {n : ℕ} {ε : ℚ}
    (ct : EpsCertificateExplicit (n + 1) ε) (hε : 0 ≤ ε) (m : Fin (n + 1))
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ 𝓡(n, 1 - (ε : ℝ))) :
    (∫ s in Set.Ici (0 : ℝ), ct.supportedPolynomial
        (WithLp.toLp 2 (Gaps246.sliceInsert (n + 1) m s t))) =
      ct.marginalPolynomial m t := by
  classical
  simp_rw [ct.supportedPolynomial_eq_sum]
  rw [integral_finsetSum]
  · unfold marginalPolynomial
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul, epsBasis_supportedMarginal hε m (ct.a i) (ct.α i) ht]
  · intro i _
    exact (epsBasis_supported_integrableOn_Ici hε m (ct.a i) (ct.α i) ht).const_mul _

theorem EpsCertificateExplicit.marginalPolynomial_pair_integral {n : ℕ} {ε : ℚ}
    (ct : EpsCertificateExplicit (n + 1) ε) (hε1 : ε ≤ 1) (m : Fin (n + 1)) :
    (∫ t in 𝓡(n, 1 - (ε : ℝ)), ct.marginalPolynomial m t ^ 2) =
      ((∑ i, ∑ j, ct.coeff i * ct.coeff j *
        JEpsExplicit (n + 1) ε (ct.a i) (ct.α i) (ct.a j) (ct.α j) : ℚ) : ℝ) := by
  classical
  unfold marginalPolynomial
  rw [PrimeGaps.setIntegral_sq_sum (isCompact_scaledStdSimplex (k := n) (s := 1 - (ε : ℝ)))
    (fun i ↦ (ct.coeff i : ℝ)) (fun i ↦ epsBasisMarginal m (ε : ℝ) (ct.a i) (ct.α i))
    (fun i ↦ by fun_prop)]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [epsBasisMarginal_pair_integral hε1 m (ct.a i) (ct.α i) (ct.a j) (ct.α j),
    JEpsDirect_eq_explicit]

theorem EpsCertificateExplicit.jEps_eq_explicit {n : ℕ} {ε : ℚ}
    (ct : EpsCertificateExplicit (n + 1) ε) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (m : Fin (n + 1)) :
    Gaps246.jEps (n + 1) (ε : ℝ) m ct.supportedPolynomial = ((∑ i, ∑ j, ct.coeff i * ct.coeff j *
        JEpsExplicit (n + 1) ε (ct.a i) (ct.α i) (ct.a j) (ct.α j) : ℚ) : ℝ) := by
  unfold Gaps246.jEps
  rw [show Gaps246.shrunkenSlice (n + 1) (ε : ℝ) = 𝓡(n, 1 - (ε : ℝ)) by rfl]
  change (∫ t : EuclideanSpace ℝ (Fin n) in 𝓡(n, 1 - (ε : ℝ)),
    (∫ s in Set.Ici (0 : ℝ), ct.supportedPolynomial
      (WithLp.toLp 2 (Gaps246.sliceInsert (n + 1) m s t))) ^ 2) = _
  rw [setIntegral_congr_fun
    (isClosed_scaledStdSimplex (k := n) (s := 1 - (ε : ℝ))).measurableSet
    (fun t ht ↦ by rw [ct.inner_supportedPolynomial hε m ht])]
  exact ct.marginalPolynomial_pair_integral hε1 m

theorem EpsCertificateExplicit.JEps_toLp_eq_explicit {n : ℕ} {ε : ℚ}
    (ct : EpsCertificateExplicit (n + 1) ε) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (m : Fin (n + 1)) :
    JEps (ε : ℝ) m ct.toLp = ((∑ i, ∑ j, ct.coeff i * ct.coeff j *
        JEpsExplicit (n + 1) ε (ct.a i) (ct.α i) (ct.a j) (ct.α j) : ℚ) : ℝ) := by
  rw [← ct.supported_toLp_eq]
  change Gaps246.enlargedJQF (ε : ℝ) m
      (ct.supportedPolynomial_memLp.toLp ct.supportedPolynomial) = _
  rw [Gaps246.enlargedJQF_toLp_eq_jEps (ε : ℝ) m ct.supportedPolynomial
    ct.supportedPolynomial_memLp (fun x hx ↦ Set.indicator_of_notMem hx ct.polynomial)]
  exact ct.jEps_eq_explicit hε hε1 m

theorem EpsCertificateExplicit.sum_JEps_toLp_eq_explicit {n : ℕ} {ε : ℚ}
    (ct : EpsCertificateExplicit (n + 1) ε) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∑ m, JEps (ε : ℝ) m ct.toLp = (((n + 1) * ∑ i, ∑ j, ct.coeff i * ct.coeff j *
        JEpsExplicit (n + 1) ε (ct.a i) (ct.α i) (ct.a j) (ct.α j) : ℚ) : ℝ) := by
  rw [Finset.sum_congr rfl fun m _ ↦ ct.JEps_toLp_eq_explicit hε hε1 m,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Convert an explicit rational certificate into the analytic `L²` certificate represented by
its monomial-symmetric polynomial. -/
noncomputable def EpsCertificateExplicit.toAbstract {k : ℕ} {ε : ℚ}
    (ct : EpsCertificateExplicit k ε) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    EpsCertificate k (ε : ℝ) := by
  cases k with
  | zero =>
      exfalso
      -- The `I`-form is the squared norm of `ct.toLp`, hence nonnegative, while `cert` at `k = 0`
      -- makes it negative.
      have hi : (0 : ℚ) ≤ ∑ i, ∑ j, ct.coeff i * ct.coeff j *
          IEpsExplicit 0 ε (ct.a i) (ct.α i) (ct.a j) (ct.α j) := by
        have hnorm : (0 : ℝ) ≤ ((∑ i, ∑ j, ct.coeff i * ct.coeff j *
            IEpsExplicit 0 ε (ct.a i) (ct.α i) (ct.a j) (ct.α j) : ℚ) : ℝ) := by
          rw [← ct.norm_sq_eq_explicit (by linarith)]
          positivity
        exact_mod_cast hnorm
      have hc := ct.cert
      simp only [Nat.cast_zero, zero_mul] at hc
      linarith
  | succ n =>
      refine ⟨ct.toLp, ?_⟩
      rw [ct.norm_sq_eq_explicit (by positivity), ct.sum_JEps_toLp_eq_explicit hε hε1]
      exact_mod_cast ct.cert

end PrimeGaps
end

/- PrimeGapsTheory.Gap246.Sieve.Certificate.Witness -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-!
# A Certificate for `M_{50, 1/25} > 4`

This file states the hypothesis that an explicit certificate for `M_{50,ε} > 4` exists, and
gives the analytic realization of the `246` certificate.
-/


open MeasureTheory
open scoped PrimeGaps BigOperators

namespace PrimeGaps

/-- The analytic `L²` certificate represented by an explicit certificate. -/
noncomputable def gaps246Certificate {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ct : EpsCertificateExplicit 50 ε) : EpsCertificate 50 (ε : ℝ) :=
  ct.toAbstract hε0 hε1

/-- The certified Rayleigh quotient. -/
noncomputable def gaps246CertificateRayleigh {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ct : EpsCertificateExplicit 50 ε) : ℝ :=
  (∑ m, JEps (ε : ℝ) m (gaps246Certificate hε0 hε1 ct).F) / ‖(gaps246Certificate hε0 hε1 ct).F‖ ^ 2

theorem gaps246CertificateRayleigh_gt_four {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ct : EpsCertificateExplicit 50 ε) :
    4 < gaps246CertificateRayleigh hε0 hε1 ct := by
  rw [gaps246CertificateRayleigh]
  have hnorm : 0 < ‖(gaps246Certificate hε0 hε1 ct).F‖ ^ 2 := by
    refine (sq_nonneg ‖(gaps246Certificate hε0 hε1 ct).F‖).lt_of_ne fun hz ↦ ?_
    have hnorm_zero : ‖(gaps246Certificate hε0 hε1 ct).F‖ = 0 := by
      nlinarith [norm_nonneg (gaps246Certificate hε0 hε1 ct).F]
    have hF : (gaps246Certificate hε0 hε1 ct).F = 0 := norm_eq_zero.mp hnorm_zero
    simpa [hF] using (gaps246Certificate hε0 hε1 ct).cert
  exact (lt_div_iff₀ hnorm).mpr (gaps246Certificate hε0 hε1 ct).cert

end PrimeGaps
end

/- PrimeGapsTheory.Gap246.Endgame.Mollify -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/



/-!
# Smooth approximation of the numerical witness

The certified enlarged-simplex witness is approximated by a smooth compactly supported
function while preserving a strict Rayleigh-quotient margin.

## Main results

* `lem_mollify`: Produces a smooth enlarged witness with a strict sieve margin.
-/


open MeasureTheory EuclideanSpace
open scoped PrimeGaps Pointwise

namespace Gaps246

/-- Push a standard-simplex approximation forward to the enlarged simplex. -/
noncomputable def enlargeApprox (ε : ℝ) (G : EuclideanSpace ℝ (Fin 50) → ℝ) :
    EuclideanSpace ℝ (Fin 50) → ℝ :=
  fun y ↦ (1 + ε)⁻¹ ^ 25 * G ((1 + ε)⁻¹ • y)

theorem enlargeApprox_contDiff (ε : ℝ)
    {G : EuclideanSpace ℝ (Fin 50) → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ContDiff ℝ (⊤ : ℕ∞) (enlargeApprox ε G) := by
  unfold enlargeApprox
  exact contDiff_const.mul (hG.comp (contDiff_id.const_smul (1 + ε)⁻¹))

theorem enlargeApprox_support
    {ε : ℝ} (hε : 0 ≤ ε)
    {G : EuclideanSpace ℝ (Fin 50) → ℝ}
    (hG : Function.support G ⊆ 𝓡 50) :
    Function.support (enlargeApprox ε G) ⊆ enlargedSimplex 50 ε := by
  intro y hy
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  have hscale : (1 + ε)⁻¹ ^ 25 ≠ 0 := by positivity
  have hGy : G ((1 + ε)⁻¹ • y) ≠ 0 := fun hz ↦ hy (by simp [enlargeApprox, hz])
  have hx : (1 + ε)⁻¹ • y ∈ 𝓡 50 := hG hGy
  rw [← Gaps246.enlargedSimplex_eq_smul 50 hε]
  refine ⟨(1 + ε)⁻¹ • y, hx, ?_⟩
  change (1 + ε) • ((1 + ε)⁻¹ • y) = y
  rw [smul_smul, mul_inv_cancel₀ h1ε.ne', one_smul]

theorem enlargeApprox_smul (ε : ℝ) (h1ε : 1 + ε ≠ 0) (G : EuclideanSpace ℝ (Fin 50) → ℝ)
    (x : EuclideanSpace ℝ (Fin 50)) :
    enlargeApprox ε G ((1 + ε) • x) = (1 + ε)⁻¹ ^ 25 * G x := by
  unfold enlargeApprox
  congr 2
  rw [smul_smul, inv_mul_cancel₀ h1ε, one_smul]

/-- Pull the explicit enlarged-simplex polynomial back to the standard simplex with the
`L²`-normalizing factor. -/
noncomputable def standardCertificate {ε : ℚ} (ct : PrimeGaps.EpsCertificateExplicit 50 ε)
    (x : EuclideanSpace ℝ (Fin 50)) : ℝ :=
  (1 + (ε : ℝ)) ^ 25 * ct.polynomial ((1 + (ε : ℝ)) • x)

theorem standardCertificate_continuous {ε : ℚ}
    (ct : PrimeGaps.EpsCertificateExplicit 50 ε) : Continuous (standardCertificate ct) := by
  exact continuous_const.mul
    (ct.continuous_polynomial.comp (continuous_id.const_smul (1 + (ε : ℝ))))

theorem standardCertificate_memLp {ε : ℚ} (ct : PrimeGaps.EpsCertificateExplicit 50 ε) :
    MemLp (standardCertificate ct) 2 (volume.restrict (𝓡 50)) := by
  haveI : IsFiniteMeasure (volume.restrict (𝓡 50)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (isCompact_scaledStdSimplex (k := 50) (s := 1)).measure_lt_top⟩
  obtain ⟨C, hC⟩ :=
    (isCompact_scaledStdSimplex (k := 50) (s := 1)).exists_bound_of_continuousOn
      (standardCertificate_continuous ct).continuousOn
  refine MemLp.of_bound (standardCertificate_continuous ct).aestronglyMeasurable C ?_
  rw [ae_restrict_iff' (isClosed_scaledStdSimplex (k := 50) (s := 1)).measurableSet]
  exact Filter.Eventually.of_forall hC

/-- Squared `L²` error is preserved by the certificate's dimension-50,
Jacobian-normalised scaling. -/
theorem enlargeApprox_error_integral
    {ε : ℚ} (hε : 0 ≤ ε) (ct : PrimeGaps.EpsCertificateExplicit 50 ε)
    (G : EuclideanSpace ℝ (Fin 50) → ℝ) :
    (∫ y in enlargedSimplex 50 (ε : ℝ), (ct.polynomial y - enlargeApprox (ε : ℝ) G y) ^ 2) =
      ∫ x in 𝓡 50, (standardCertificate ct x - G x) ^ 2 := by
  have hεR : (0 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε
  have h1ε : (0 : ℝ) < 1 + (ε : ℝ) := by linarith
  let H : EuclideanSpace ℝ (Fin 50) → ℝ := fun y ↦ (ct.polynomial y - enlargeApprox (ε : ℝ) G y) ^ 2
  have hset : (1 + (ε : ℝ)) • 𝓡 50 = enlargedSimplex 50 (ε : ℝ) :=
    Gaps246.enlargedSimplex_eq_smul 50 hεR
  have hcov := MeasureTheory.Measure.setIntegral_comp_smul_of_pos
    (volume : Measure (EuclideanSpace ℝ (Fin 50))) H (𝓡 50) h1ε
  rw [finrank_euclideanSpace_fin, hset] at hcov
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin 50), H ((1 + (ε : ℝ)) • x) =
        (1 + (ε : ℝ))⁻¹ ^ 50 * (standardCertificate ct x - G x) ^ 2 := by
    intro x
    rw [show H ((1 + (ε : ℝ)) • x) = (ct.polynomial ((1 + (ε : ℝ)) • x) -
          enlargeApprox (ε : ℝ) G ((1 + (ε : ℝ)) • x)) ^ 2 by rfl,
      enlargeApprox_smul (ε : ℝ) h1ε.ne']
    unfold standardCertificate
    field_simp [h1ε.ne']
  have hlhs : (∫ x in 𝓡 50, H ((1 + (ε : ℝ)) • x)) = (1 + (ε : ℝ))⁻¹ ^ 50 *
        ∫ x in 𝓡 50, (standardCertificate ct x - G x) ^ 2 := by
    simp_rw [hpoint]
    rw [MeasureTheory.integral_const_mul]
  rw [hlhs] at hcov
  change (∫ y in enlargedSimplex 50 (ε : ℝ), (ct.polynomial y - enlargeApprox (ε : ℝ) G y) ^ 2) =
    ∫ x in 𝓡 50, (standardCertificate ct x - G x) ^ 2
  have hc : (1 + (ε : ℝ))⁻¹ ^ 50 ≠ 0 := by positivity
  have hinv : ((1 + (ε : ℝ)) ^ 50)⁻¹ = (1 + (ε : ℝ))⁻¹ ^ 50 := (inv_pow (1 + (ε : ℝ)) 50).symm
  rw [hinv, smul_eq_mul] at hcov
  exact (mul_left_cancel₀ hc hcov).symm

/-- **Exact numerical room for the 246 witness.**  The certificate inequality
`2/θ < C` leaves a positive interval of levels `δ` for which the witness
inequality remains strict. -/
theorem certificate_delta_witness_room (θ C : ℝ) (hθ : 0 < θ) (hcert : 2 / θ < C) :
    ∃ δ : ℝ, δ ∈ Set.Ioo (0 : ℝ) (θ / 2) ∧
      1 < (θ / 2 - δ) * C := by
  have hQ : 0 < C := lt_trans (div_pos (by norm_num) hθ) hcert
  have hθQ : 2 < θ * C := by
    rw [div_lt_iff₀ hθ] at hcert
    simpa [mul_comm] using hcert
  set hi : ℝ := θ / 2 - 1 / C with hhi
  have hhi0 : 0 < hi := by
    rw [hhi, sub_pos, div_lt_iff₀ hQ]
    nlinarith
  have hhiθ : hi < θ / 2 := by
    rw [hhi]
    have : 0 < 1 / C := by positivity
    linarith
  refine ⟨hi / 2, ⟨by linarith, by linarith⟩, ?_⟩
  rw [hhi]
  field_simp [hQ.ne']
  nlinarith

/-- Smooth, enlarged-simplex-supported functions are dense at the certified
enlarged witness, in the exact `L²` metric used by the continuous quotient. -/
theorem exists_smooth_enlarged_close {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ct : PrimeGaps.EpsCertificateExplicit 50 ε) (r : ℝ) (hr : 0 < r) :
    ∃ F : EuclideanSpace ℝ (Fin 50) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      Function.support F ⊆ enlargedSimplex 50 (ε : ℝ) ∧
      ∃ hF : MemLp F 2 (volume.restrict (enlargedSimplex 50 (ε : ℝ))),
        dist (hF.toLp F) (PrimeGaps.gaps246Certificate hε0 hε1 ct).F < r := by
  have hεR : (0 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε0
  obtain ⟨G, hGdiff, hGtsupp, hGclose⟩ :=
    PrimeGaps.smooth_L2_approx_on_simplex 50 (by omega)
      (standardCertificate ct) (standardCertificate_memLp ct) r hr
  let F := enlargeApprox (ε : ℝ) G
  have hFsupp : Function.support F ⊆ enlargedSimplex 50 (ε : ℝ) :=
    enlargeApprox_support hεR (subset_trans (subset_tsupport G) hGtsupp)
  have hFdiff : ContDiff ℝ (⊤ : ℕ∞) F := enlargeApprox_contDiff (ε : ℝ) hGdiff
  have hFmem : MemLp F 2 (volume.restrict (enlargedSimplex 50 (ε : ℝ))) :=
    hFdiff.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
        (isCompact_enlargedSimplex 50 (ε : ℝ)) hFsupp)
  refine ⟨F, hFdiff, hFsupp, hFmem, ?_⟩
  let hpoly : MemLp ct.polynomial 2
      (volume.restrict (enlargedSimplex 50 (ε : ℝ))) := ct.polynomial_memLp
  have hcertificateF : (PrimeGaps.gaps246Certificate hε0 hε1 ct).F = hpoly.toLp ct.polynomial :=
    rfl
  rw [hcertificateF, dist_toLp_toLp_eq_eLpNorm F ct.polynomial hFmem hpoly]
  change (eLpNorm (F - ct.polynomial) 2 (volume.restrict (enlargedSimplex 50 (ε : ℝ)))).toReal < r
  rw [eLpNorm_sub_comm]
  change (eLpNorm (fun x ↦ ct.polynomial x - F x) 2
    (volume.restrict (enlargedSimplex 50 (ε : ℝ)))).toReal < r
  have hErrMem : MemLp (fun x ↦ ct.polynomial x - F x) 2
      (volume.restrict (enlargedSimplex 50 (ε : ℝ))) := hpoly.sub hFmem
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq
      hErrMem.aestronglyMeasurable hErrMem,
    enlargeApprox_error_integral hε0 ct G]
  have hstdmem : MemLp (fun x ↦ standardCertificate ct x - G x) 2
      (volume.restrict (𝓡 50)) := (standardCertificate_memLp ct).sub
    (hGdiff.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
        isCompact_scaledStdSimplex
        (subset_trans (subset_tsupport G) hGtsupp)))
  rw [← eLpNorm_two_eq_ofReal_sqrt_integral_sq
      hstdmem.aestronglyMeasurable hstdmem]
  exact hGclose

/-- **`lem_mollify`** (certificate → smooth witness). Under certificate-admissibility of the
level `θ` for the supplied enlargement `ε`, there is a smooth witness `F` supported on the
enlarged simplex `𝒯_ε` and a level margin `δ ∈ (0, θ/2)` respecting the weak enlargement
room `(1+ε)·θ < 1`, for which the (`ρ = 1`) sieve witness inequality holds:
`∫_{𝒯_ε} F² < (θ/2 − δ)·∑ₘ Jᵐ_ε(F)`.

Bridges the abstract certificate produced by `EpsCertificateExplicit.toAbstract` through the
enlarged mollification; the mollification / numeric-margin step is the isolated analytic node. -/
theorem lem_mollify {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ct : PrimeGaps.EpsCertificateExplicit 50 ε) (θ : ℝ)
    (hθthr : 2 / θ < PrimeGaps.gaps246CertificateRayleigh hε0 hε1 ct)
    (hθε : 1 + (ε : ℝ) < 1 / θ) :
    ∃ F : EuclideanSpace ℝ (Fin 50) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      Function.support F ⊆ enlargedSimplex 50 (ε : ℝ) ∧
      ∃ δ : ℝ, δ ∈ Set.Ioo (0 : ℝ) (θ / 2) ∧ (1 + (ε : ℝ)) * θ < 1 ∧
        (∫ x in enlargedSimplex 50 (ε : ℝ), (F x) ^ 2) <
          (θ / 2 - δ) * (∑ m, jEps 50 (ε : ℝ) m F) := by
  have hεR : (0 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε0
  let Q₀ := PrimeGaps.gaps246CertificateRayleigh hε0 hε1 ct
  let C := (2 / θ + Q₀) / 2
  change 2 / θ < Q₀ at hθthr
  have hCQ : C < Q₀ := by
    dsimp only [C]
    linarith
  have hθC : 2 / θ < C := by
    dsimp only [C]
    linarith
  have hθpos : 0 < θ := by
    have hinvpos : 0 < 1 / θ := lt_of_lt_of_le
      (by linarith : (0 : ℝ) < 1 + (ε : ℝ)) hθε.le
    exact (one_div_pos).mp hinvpos
  have hweak : (1 + (ε : ℝ)) * θ < 1 := by
    rw [lt_div_iff₀ hθpos] at hθε
    simpa [mul_comm] using hθε
  let f₀ : EnlargedLp 50 (ε : ℝ) := (PrimeGaps.gaps246Certificate hε0 hε1 ct).F
  have hf₀den_ne : enlargedDenominator f₀ ≠ 0 := by
    intro hz
    have hnorm_zero : ‖f₀‖ = 0 := by
      rw [enlargedDenominator] at hz
      nlinarith [norm_nonneg f₀]
    have hf₀zero : f₀ = 0 := norm_eq_zero.mp hnorm_zero
    have hcert := (PrimeGaps.gaps246Certificate hε0 hε1 ct).cert
    change 4 * ‖f₀‖ ^ 2 < ∑ m, PrimeGaps.JEps (ε : ℝ) m f₀ at hcert
    have hJEpsZero (m : Fin 50) : PrimeGaps.JEps (ε : ℝ) m
          (0 : Lp ℝ 2 (volume.restrict 𝓡(50, 1 + (ε : ℝ)))) = 0 := by
      rw [PrimeGaps.JEps_apply]
      simp
    rw [hf₀zero] at hcert
    norm_num only [norm_zero, pow_two, zero_mul] at hcert
    change 0 < ∑ m, PrimeGaps.JEps (ε : ℝ) m
      (0 : Lp ℝ 2 (volume.restrict 𝓡(50, 1 + (ε : ℝ)))) at hcert
    simp_rw [hJEpsZero] at hcert
    norm_num at hcert
  have hf₀ray : C < enlargedRayleigh (ε : ℝ) f₀ := by
    rwa [enlargedRayleigh_eq_shared]
  have hcont := continuousAt_enlargedRayleigh (ε : ℝ) f₀ hf₀den_ne
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨r, hr, hstay⟩ := hcont (enlargedRayleigh (ε : ℝ) f₀ - C) (sub_pos.mpr hf₀ray)
  obtain ⟨F, hFdiff, hFsupp, hFmem, hFclose⟩ := exists_smooth_enlarged_close hε0 hε1 ct r hr
  have hFdist : dist (enlargedRayleigh (ε : ℝ) (hFmem.toLp F)) (enlargedRayleigh (ε : ℝ) f₀) <
        enlargedRayleigh (ε : ℝ) f₀ - C :=
    hstay hFclose
  have hFray : C < enlargedRayleigh (ε : ℝ) (hFmem.toLp F) := by
    rw [Real.dist_eq, abs_lt] at hFdist
    linarith [hFdist.1]
  have hqF : C < qEps 50 (ε : ℝ) F := by
    rw [← enlargedRayleigh_toLp_eq_qEps (ε : ℝ)
      F hFmem (fun x hx ↦ by
        by_contra hFx
        exact hx (hFsupp hFx))]
    exact hFray
  obtain ⟨δ, hδ, hδroom⟩ := certificate_delta_witness_room θ C hθpos hθC
  refine ⟨F, hFdiff, hFsupp, δ, hδ, hweak, ?_⟩
  let D : ℝ := ∫ x in enlargedSimplex 50 (ε : ℝ), (F x) ^ 2
  let N : ℝ := ∑ m, jEps 50 (ε : ℝ) m F
  have hCpos : 0 < C := lt_trans (div_pos (by norm_num) hθpos) hθC
  have hDnonneg : 0 ≤ D := integral_nonneg fun x ↦ sq_nonneg (F x)
  have hDne : D ≠ 0 := by
    intro hDz
    rw [qEps,
      show (∫ x in enlargedSimplex 50 (ε : ℝ), F x ^ 2) = D by rfl,
      hDz, div_zero] at hqF
    linarith
  have hDpos : 0 < D := hDnonneg.lt_of_ne hDne.symm
  have hqmul : C * D < N := by
    rw [qEps,
      show (∫ x in enlargedSimplex 50 (ε : ℝ), F x ^ 2) = D by rfl,
      show (∑ m, jEps 50 (ε : ℝ) m F) = N by rfl,
      lt_div_iff₀ hDpos] at hqF
    exact hqF
  have ha : 0 < θ / 2 - δ := sub_pos.mpr hδ.2
  have hfirst : D < ((θ / 2 - δ) * C) * D :=
    by simpa using mul_lt_mul_of_pos_right hδroom hDpos
  have hsecond : ((θ / 2 - δ) * C) * D < (θ / 2 - δ) * N := by
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left hqmul ha
  exact hfirst.trans hsecond

end Gaps246
end

open MeasureTheory Gaps246
set_option maxHeartbeats 3200000 in
theorem solution (hCert : PrimeGaps.ExistsEpsCert 50) :
    ∃ ε θ : ℝ, 0 ≤ ε ∧ ε ≤ 1 ∧ 0 < θ ∧ θ < 1 / 2 ∧ 1 + ε < 1 / θ ∧
    ∃ F : EuclideanSpace ℝ (Fin 50) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      Function.support F ⊆ enlargedSimplex 50 ε ∧
      ∃ δ : ℝ, δ ∈ Set.Ioo (0 : ℝ) (θ / 2) ∧ (1 + ε) * θ < 1 ∧
        (∫ x in enlargedSimplex 50 ε, (F x) ^ 2) <
          (θ / 2 - δ) * (∑ m, jEps 50 ε m F) := by
  obtain @⟨ε, hε0, hε1, ct⟩ := hCert
  have hεR : (0 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε0
  have hε1R : (ε : ℝ) ≤ 1 := by exact_mod_cast hε1
  let Q := PrimeGaps.gaps246CertificateRayleigh hε0 hε1 ct
  have hQ : 4 < Q := PrimeGaps.gaps246CertificateRayleigh_gt_four hε0 hε1 ct
  have hQ0 : 0 < Q := by linarith
  have hlow : 2 / Q < (1 / 2 : ℝ) := by
    rw [div_lt_iff₀ hQ0]
    linarith
  let θ : ℝ := (2 / Q + 1 / 2) / 2
  have hθlow : 2 / Q < θ := by
    dsimp only [θ]
    linarith
  have hθhalf : θ < 1 / 2 := by
    dsimp only [θ]
    linarith
  have hθ0 : 0 < θ := lt_trans (div_pos (by norm_num) hQ0) hθlow
  have hθQ : 2 / θ < Q := by
    rw [div_lt_iff₀ hθ0]
    rw [div_lt_iff₀ hQ0] at hθlow
    nlinarith
  have hθε : 1 + (ε : ℝ) < 1 / θ := by
    rw [lt_div_iff₀ hθ0]
    nlinarith
  exact ⟨ε, θ, hεR, hε1R, hθ0, hθhalf, hθε, lem_mollify hε0 hε1 ct θ hθQ hθε⟩
