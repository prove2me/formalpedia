-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.actualMaskedSmoothFiniteBudget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:58:23.203474+00:00
-- url     : https://prove2.me/submissions/3917bb6e-d3c0-4832-9624-9ad816c990d4

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_36.hex_3c.Thm_Renaud2019_Parisian_Bridges_actualOccupationBandData
import Theorems.hex_cf.hex_82.Thm_Renaud2019_Parisian_Bridges_actualSmoothVerificationBudget
import Theorems.hex_b4.hex_fa.Thm_Renaud2019_Parisian_Bridges_actualMaskDividendGradientLower
import Theorems.hex_05.hex_de.Thm_Renaud2019_Parisian_Bridges_maskedFiniteCashIntegrable
import Theorems.hex_e5.hex_fc.Thm_Renaud2019_Parisian_Bridges_initialDividendExpectationBudget
import Theorems.hex_f1.hex_b7.Thm_Renaud2019_Parisian_Bridges_initialDividendFundedByReserve
import Theorems.hex_9d.hex_9c.Thm_Renaud2019_Parisian_Bridges_nestedBandLeftMeasurable
import Theorems.hex_76.hex_6b.Thm_AvramDividend_Classical_dividendMeasure_global_sfinite_kernel_exists
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x p q T R A α : ℝ) (hD : IsParisianPolicy L x D)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hT : 0 < T) (hR : |x| < R) (hRA : R ≤ A)
    (hα : 0 < α) (hDi : Integrable (D (T+1).toNNReal) P)
    (hDi₂ : Integrable (D (T+1+1).toNNReal) P)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hfB : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    (hleft : ∀ y ≤ -A, f y = 0) (hright : ∀ y ≥ A, f y = 0)
    (hHJB : ∀ y ∈ Icc (-R) R, L.generator f y ≤ (q+(if y < 0 then p else 0))*f y)
    (hGrad : ∀ y ∈ Icc (0:ℝ) R, α ≤ deriv f y)
    (M : ℝ) (hM : 0 ≤ M) (hdb : ∀ y, ‖deriv f y‖ ≤ M)
    (hLip : ∀ u v, |f u-f v| ≤ M*|u-v|) :
    let U := riskProcess L x D
    let B (s : ℝ) (ω : Ω) := Real.exp (-q*(max 0 s)-p*(negativeOccupation U s.toNNReal ω).toReal)
    let S (s : ℝ) : Set Ω := {ω | U s.toNNReal ω ∈ Icc (-R) R ∧
        ∀ a : ℚ, (a : ℝ).toNNReal ≤ s.toNNReal → U (a : ℝ).toNNReal ω ∈ Icc (-R) R}
    let C (ω : Ω) := {(0:ℝ)} ∪ {t : ℝ | t ∈ Ioc 0 T ∧ ∀ s<t, ω ∈ S s}
    (∫⁻ ω, ∫⁻ t in C ω, ENNReal.ofReal (B t ω) ∂dividendMeasure D ω ∂P) ≤
      ENNReal.ofReal (f x/α) := by
  classical
  dsimp only
  letI : IsProbabilityMeasure P := L.isProbability
  let U := riskProcess L x D
  let B (s : ℝ) (ω : Ω) := Real.exp (-q*(max 0 s)-p*(negativeOccupation U s.toNNReal ω).toReal)
  let S (s : ℝ) : Set Ω := {ω | U s.toNNReal ω ∈ Icc (-R) R ∧
      ∀ a : ℚ, (a : ℝ).toNNReal ≤ s.toNNReal → U (a : ℝ).toNNReal ω ∈ Icc (-R) R}
  let Ui (ω : Ω) := x-rightLimit D 0 ω
  let H : Set (ℝ × Ω) := {z | z.1 ∈ Ioc 0 T ∧ ∀ s<z.1, z.2 ∈ S s}
  let C (ω : Ω) := {(0:ℝ)} ∪ {t : ℝ | (t,ω) ∈ H}
  let μ (ω : Ω) := (dividendMeasure D ω).restrict (Icc 0 (T+1))
  let V (ω : Ω) := ∫ t in {t : ℝ | (t,ω) ∈ H},B t ω ∂μ ω
  let W (ω : Ω) := ∫⁻ t in {t : ℝ | (t,ω) ∈ H},ENNReal.ofReal (B t ω) ∂μ ω
  let d (ω : Ω) := rightLimit D 0 ω
  obtain ⟨⟨hS,hSa,hmS⟩,⟨hmB,hB,hBa,hBc,hBL,hBD⟩,hInit,hCap⟩ :=
    Renaud2019.Parisian.Bridges.actualOccupationBandData L D x p q R hD hp hq hR
  have hSm (s : ℝ) : MeasurableSet (S s) := (𝓕.le _) _ (hSa s)
  have hSm' := Renaud2019.Parisian.Bridges.nestedBandLeftMeasurable S hS hSm
  have hH : MeasurableSet H := (measurable_fst measurableSet_Ioc).inter hSm'
  have hHS (ω : Ω) : MeasurableSet {t : ℝ | (t,ω) ∈ H} :=
    (measurable_id.prodMk measurable_const) hH
  obtain ⟨hV,hVi,hmW,hWint⟩ := Renaud2019.Parisian.Bridges.maskedFiniteCashIntegrable D hD.1
    (T+1) (by linarith) hDi₂ B hmB hB H hH
  have hUB (s : ℝ) (ω : Ω) (h : ω ∈ S s) : U s.toNNReal ω ∈ Icc (-R) R := h.1
  have hGradA (ω : Ω) := Renaud2019.Parisian.Bridges.actualMaskDividendGradientLower L D x hD ω
    T R α M hT.le hα.le hM (deriv f) (fun s => B s ω) (hf.continuous_deriv (by norm_num)) hdb
    (hmB.comp (measurable_id.prodMk measurable_const)) (fun s => hB s ω) hGrad S
    ((measurable_id.prodMk measurable_const) hSm') (hCap ω)
  have hVC := Renaud2019.Parisian.Bridges.actualSmoothVerificationBudget L D hD.1 hD.2.1
    x T R A p q hT (lt_of_le_of_lt (abs_nonneg x) hR) hRA hp hq hDi
    f hf hleft hright hfB M hM hdb hLip hHJB B hmB hB hBa hBc hBL
    S hS hmS hSa Ui (fun ω => α*V ω) (hVi.const_mul α)
    hUB hBD (Eventually.of_forall hInit) hGradA
  have hInitD (ω : Ω) := Renaud2019.Parisian.Bridges.initialDividendFundedByReserve L D x hD ω
  have hFund (ω : Ω) : 0 ≤ d ω ∧ d ω ≤ max 0 x := ⟨(hInitD ω).2.1,(hInitD ω).2.2.1⟩
  have hdMass (ω : Ω) : dividendMeasure D ω {(0:ℝ)} = ENNReal.ofReal (d ω) :=
    (hInitD ω).2.2.2.2
  obtain ⟨κ,hκ,hKd⟩ := dividendMeasure_global_sfinite_kernel_exists D hD.1
  letI : IsSFiniteKernel κ := hκ
  have hdm : Measurable d := by
    have H₀ : Measurable (fun ω => κ ω {(0:ℝ)}) := κ.measurable_coe (measurableSet_singleton (0:ℝ))
    have e : d = fun ω => (κ ω {(0:ℝ)}).toReal := funext (fun ω => by
      rw [hKd,hdMass,ENNReal.toReal_ofReal (hFund ω).1])
    rw [e]; exact H₀.ennreal_toReal
  have hdi : Integrable d P := by
    apply (integrable_const (max 0 x)).mono' hdm.aestronglyMeasurable
    exact Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hFund ω).1]; exact (hFund ω).2)
  have hF := Renaud2019.Parisian.Bridges.initialDividendExpectationBudget P f x R α
    (hf.differentiable (by norm_num)) ((le_abs_self x).trans hR.le) hGrad hfB d V hdi hVi hFund hVC
  have hB₀ (ω : Ω) : B 0 ω = 1 := by
    have he : negativeOccupation U 0 ω = 0 := by
      have hEmpty : {t : ℝ | 0 < t ∧ t ≤ (0:ℝ) ∧ U t.toNNReal ω < 0} = ∅ := by
        ext t; simp only [mem_ofPred_eq,mem_empty_iff_false]
        exact ⟨fun h => h.1.not_ge h.2.1,False.elim⟩
      unfold negativeOccupation
      rw [NNReal.coe_zero,hEmpty,measure_empty]
    simp only [B,max_self,mul_zero,Real.toNNReal_zero,he,ENNReal.toReal_zero,sub_zero,neg_zero,Real.exp_zero]
  have hsplit (ω : Ω) : (∫⁻ t in C ω,ENNReal.ofReal (B t ω) ∂dividendMeasure D ω) =
      ENNReal.ofReal (d ω)+W ω := by
    let Hω : Set ℝ := {t : ℝ | (t,ω) ∈ H}
    have hdj : Disjoint ({(0:ℝ)} : Set ℝ) Hω := by
      rw [disjoint_singleton_left]
      exact fun h => lt_irrefl (0:ℝ) h.1.1
    have hm : (dividendMeasure D ω).restrict Hω = (μ ω).restrict Hω := by
      rw [Measure.restrict_restrict (hHS ω),inter_eq_left.mpr]
      exact fun t ht => ⟨ht.1.1.le,by linarith [ht.1.2]⟩
    rw [show C ω = {(0:ℝ)} ∪ Hω from rfl,lintegral_union (hHS ω) hdj,
      lintegral_singleton, hB₀,ENNReal.ofReal_one,one_mul,hdMass,hm]
  change (∫⁻ ω, ∫⁻ t in C ω, ENNReal.ofReal (B t ω) ∂dividendMeasure D ω ∂P) ≤ _
  simp_rw [hsplit]
  rw [lintegral_add_left hdm.ennreal_ofReal, hWint,
    ← ofReal_integral_eq_lintegral_ofReal hdi (Eventually.of_forall (fun ω => (hFund ω).1)),
    ← ENNReal.ofReal_add (integral_nonneg (fun ω => (hFund ω).1))
      (integral_nonneg (fun ω => (hV ω).1)),← integral_add hdi hVi]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ hα).2
  rw [mul_comm,integral_add hdi hVi,add_comm,← integral_add hVi hdi]
  exact hF
