-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim.fibre_avg_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T19:06:15.462818+00:00
-- url     : https://prove2.me/submissions/fbbcd07b-e23d-4657-a766-34708f2cfe12

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_05.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationAlongContinuousQuotientMap
import Theorems.hex_c3.hex_2b.Thm_P2M_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Lim_integrable_mul_bdd__dcfeb31d3063
import Theorems.hex_88.hex_17.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Lim_fibre_tail
import Theorems.hex_b4.hex_b4.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Lim_fibre_cut
import Theorems.hex_a7.hex_3e.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Lim_fibre_integrable
import Theorems.hex_c6.hex_c1.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Lim_fibre_diff
import Theorems.hex_c5.hex_23.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Lim_cplx_identity
import Theorems.hex_11.hex_21.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Lim_tail_mu
import Theorems.hex_a9.hex_67.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Lim_avg_tendsto
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.AvgInf GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim
open Filter Topology
namespace GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim
theorem _root_.solution : ∀ (V H Z : Type) [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] [TopologicalSpace H] [T2Space H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H] (μ : Measure V) (ν : Measure H) [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν] (f : V → Z) (ι : H → Z) (q : V → H) (U : Set V) (m : H → Measure V), IsOpen U → Continuous q → Function.Injective ι → (∀ X, ι (q X) = f X) → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsFibreFamily μ f ι U ν Set.univ m → ∀ φ : V → ℂ, Continuous φ → Integrable φ μ → (∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ A : Set V, IsCompact A ∧ A ⊆ U ∧ ∀ Y, MeasurableSet Y → ∫⁻ X in Aᶜ ∩ q ⁻¹' Y, ‖φ X‖ₑ ∂μ ≤ ε * ν Y) → ∀ c : H, Integrable φ (m c) ∧ ∀ r : ℕ → H → ℝ, (∀ k, Continuous (r k) ∧ HasCompactSupport (r k) ∧ (∀ y, 0 ≤ r k y) ∧ 0 < ∫ y, r k y ∂ν) → Filter.Tendsto (fun k => tsupport (r k)) Filter.atTop (nhds c).smallSets → Filter.Tendsto (fun k => (∫ X, φ X * (r k (q X) : ℂ) ∂μ) / ((∫ y, r k y ∂ν : ℝ) : ℂ)) Filter.atTop (nhds (∫ X, φ X ∂(m c))) := by
  intro V H Z _ _ _ _ _ _ _ _ _ _ _ μ ν _ _ f ι q U m hU hq hι hf h φ hφ hφμ hD c
  have get : ∀ ε : ℝ, 0 < ε → ∃ (A : Set V) (χ : V → ℝ), MeasurableSet A ∧
      (∀ Y, MeasurableSet Y → ∫⁻ X in Aᶜ ∩ q ⁻¹' Y, ‖φ X‖ₑ ∂μ ≤ ENNReal.ofReal ε * ν Y) ∧
      Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ (∀ X, 0 ≤ χ X ∧ χ X ≤ 1) ∧
      ∀ X ∈ A, χ X = 1 := by
    intro ε hε
    obtain ⟨A, hAc, hAU, hY⟩ := hD (ENNReal.ofReal ε) (ENNReal.ofReal_ne_zero_iff.2 hε)
    obtain ⟨χ, h1, h2, h3, h4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hAc hU hAU
    exact ⟨A, χ, hAc.isClosed.measurableSet, hY, χ.continuous, h2, h3, fun X => h4 X, fun X hX => h1 hX⟩
  have hint : Integrable φ (m c) := by
    obtain ⟨A, χ, hAm, hY, hχ, hχs, hχU, hχ01, hχA⟩ := get 1 one_pos
    exact fibre_integrable hφ h hχ hχs hχU hχ01
      ((fibre_tail hU hι hf h hq.measurable hφ hAm hY hχ hχ01 hχA c).trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hint, fun r hr hsh => ?_⟩
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hδ4 : 0 < δ / 4 := by positivity
  obtain ⟨A, χ, hAm, hY, hχ, hχs, hχU, hχ01, hχA⟩ := get (δ / 4) hδ4
  obtain ⟨hfi, hFc⟩ := fibre_cut hφ h hχ hχs hχU
  have hd := fibre_diff hint (hfi c) hχ01 hδ4.le
    (fibre_tail hU hι hf h hq.measurable hφ hAm hY hχ hχ01 hχA c)
  filter_upwards [(Metric.tendsto_nhds.1 (avg_tendsto hFc c r hr hsh)) (δ / 4) hδ4] with k hk
  obtain ⟨hc, hcs, h0, hpos⟩ := hr k
  have hri : Integrable (r k) ν := hc.integrable_of_hasCompactSupport hcs
  obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hc
  have hrq : AEStronglyMeasurable (fun X => (r k (q X) : ℂ)) μ :=
    (Complex.continuous_ofReal.comp (hc.comp hq)).aestronglyMeasurable
  have hrqb : ∀ X, ‖(r k (q X) : ℂ)‖ ≤ C := fun X => by rw [Complex.norm_real]; exact hC _
  have i1 : Integrable (fun X => φ X * (χ X : ℂ) * (r k (q X) : ℂ)) μ :=
    integrable_mul_bdd' (integrable_mul_bdd' hφμ
      (Complex.continuous_ofReal.comp hχ).aestronglyMeasurable (C := 1) (fun X => by
        rw [Complex.norm_real, Real.norm_of_nonneg (hχ01 X).1]; exact (hχ01 X).2)) hrq hrqb
  have i2 : Integrable (fun X => φ X * ((1 - χ X : ℝ) : ℂ) * (r k (q X) : ℂ)) μ :=
    integrable_mul_bdd' (integrable_mul_bdd' hφμ
      (Complex.continuous_ofReal.comp (continuous_const.sub hχ)).aestronglyMeasurable (C := 1)
      (fun X => by
        rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 (hχ01 X).2)]
        linarith [(hχ01 X).1])) hrq hrqb
  have hsplit : ∫ X, φ X * (r k (q X) : ℂ) ∂μ =
      (∫ y, (r k y : ℂ) * ∫ X, φ X * (χ X : ℂ) ∂(m y) ∂ν) +
        ∫ X, φ X * ((1 - χ X : ℝ) : ℂ) * (r k (q X) : ℂ) ∂μ := by
    rw [← cplx_identity hU.measurableSet hι hf h hq hφ hφμ hχ hχs hχU hχ01 hc hcs h0,
      ← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    show φ X * (r k (q X) : ℂ) = _
    push_cast
    ring
  have ht := tail_mu hφ hq hAm hδ4.le hY hχ01 hχA hc hri h0
  have ht' : ‖(∫ X, φ X * ((1 - χ X : ℝ) : ℂ) * (r k (q X) : ℂ) ∂μ) / ((∫ y, r k y ∂ν : ℝ) : ℂ)‖ ≤ δ / 4 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact (div_le_iff₀ hpos).2 ht
  rw [dist_eq_norm] at hk ⊢
  rw [hsplit, add_div]
  set a := (∫ y, (r k y : ℂ) * ∫ X, φ X * (χ X : ℂ) ∂(m y) ∂ν) / ((∫ y, r k y ∂ν : ℝ) : ℂ)
  set b := (∫ X, φ X * ((1 - χ X : ℝ) : ℂ) * (r k (q X) : ℂ) ∂μ) / ((∫ y, r k y ∂ν : ℝ) : ℂ)
  set Fc := ∫ X, φ X * (χ X : ℂ) ∂(m c)
  set d := ∫ X, φ X ∂(m c)
  have hfin : a + b - d = (a - Fc) + b - (d - Fc) := by ring
  rw [hfin]
  calc ‖(a - Fc) + b - (d - Fc)‖ ≤ ‖(a - Fc) + b‖ + ‖d - Fc‖ := norm_sub_le _ _
    _ ≤ ‖a - Fc‖ + ‖b‖ + ‖d - Fc‖ := by gcongr; exact norm_add_le _ _
    _ < δ := by linarith
end GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim
