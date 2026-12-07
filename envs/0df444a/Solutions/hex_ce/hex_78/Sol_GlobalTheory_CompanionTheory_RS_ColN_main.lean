-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RS.ColN.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:11:22.926161+00:00
-- url     : https://prove2.me/submissions/d9a6b6f9-9195-4b28-a9f3-ec5b6aee5d2b

import Mathlib
import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e1.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableInnerIBlkU
import Theorems.hex_a4.hex_13.Thm_GlobalTheory_CompanionTheory_RS_ColN_unfold_vec
import Theorems.hex_5a.hex_3b.Thm_GlobalTheory_CompanionTheory_RS_ColN_countable_GL
import Theorems.hex_ff.hex_1c.Thm_GlobalTheory_CompanionTheory_RS_ColN_measurable_innerI_blkU
import Theorems.hex_c5.hex_56.Thm_GlobalTheory_CompanionTheory_RS_ColN_left_side
import Theorems.hex_84.hex_1b.Thm_GlobalTheory_CompanionTheory_RS_ColN_right_inner
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b4.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_countable_GL
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_e8.hex_10.Thm_UpperTheory_MUQ_add_const
import Theorems.hex_ff.hex_da.Thm_UpperTheory_MU_add_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RS GlobalTheory.CompanionTheory.RS.ColN
open PositivityTheory.AdelicQuotientData
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
namespace GlobalTheory.CompanionTheory.RS.ColN
theorem _root_.solution (m d : ℕ) (hm : m = k - (d + 1)) (hd : d + 1 ≤ k) (sf : SFinite (nuD E k d))
    (dt1 : ∀ γ : GL (Fin k) E, Dt (ratGL E k γ) = 1)
    (mod : ∀ g : GA E k, GlobalTheory m g → ∀ F : GA E k → ℝ≥0∞, Measurable F →
      ∫⁻ x : UnipotentBlockColumnIndex k m m → Ad E, F (g * blkU x * g⁻¹) ∂vecMeasure E _ =
        ENNReal.ofReal (Dt g)⁻¹ * ∫⁻ x : UnipotentBlockColumnIndex k m m → Ad E, F (blkU x) ∂vecMeasure E _)
    {F : GA E k → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F h ∂nuB E k m =
      ∫⁻ x in vecDomain E (UnipotentBlockColumnIndex k m m), ∫⁻ h, F ((blkU x)⁻¹ * h) ∂nuP E k m ∂vecMeasure E (UnipotentBlockColumnIndex k m m) := by
  haveI := GroundTheory.Global.countable_numberField E
  haveI : Countable (GL (Fin k) E) := countable_GL
  have hmeas : ∀ (γ : ({γ | GlobalTheory m γ} : Set (GL (Fin k) E))) (c : UnipotentBlockColumnIndex k m m → E),
      Measurable fun x : UnipotentBlockColumnIndex k m m → Ad E =>
        innerI d F (ratGL E k γ.1) (blkU (-x + fun t => algebraMap E (Ad E) (c t))) := fun γ c =>
    (measurable_innerI_blkU m d hF _).comp (measurable_neg.add_const _)
  rw [left_side m d hm hd sf dt1 mod hF, lintegral_congr (right_inner m d hm hd hF),
    lintegral_tsum fun γ => (Measurable.ennreal_tsum fun c => hmeas γ c).aemeasurable]
  refine tsum_congr fun γ => ?_
  rw [lintegral_tsum fun c => (hmeas γ c).aemeasurable]
  exact unfold_vec _ _
end GlobalTheory.CompanionTheory.RS.ColN
