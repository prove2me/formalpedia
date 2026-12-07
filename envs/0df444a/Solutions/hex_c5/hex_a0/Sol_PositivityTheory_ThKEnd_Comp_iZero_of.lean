-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Comp.iZero_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:36:16.232108+00:00
-- url     : https://prove2.me/submissions/ad613d59-e9b0-438c-a7e7-d54a88b1d5cf

import Definitions.hex_3d.hex_69.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_ConeIntegralFactorisation
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight
import Definitions.hex_8f.hex_9f.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoStatement
import Definitions.hex_b2.hex_99.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ContinuousFinId
import Definitions.hex_12.hex_dd.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_SubMemKer
import Theorems.hex_21.hex_fa.Thm_PositivityTheory_ThKEnd_Comp_I_left
import Theorems.hex_eb.hex_18.Thm_PositivityTheory_ThKEnd_Comp_dom_conv
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_3b.hex_5e.Thm_PositivityTheory_ThKG_pureA_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Comp
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG PositivityTheory.ThKEst PositivityTheory.ThKF PositivityTheory.ThKG.Loc GlobalTheory.CompanionTheory.Ar.RT.Move
open scoped Classical
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {B : Base F E} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
  {r s r' s' : ℕ}
namespace PositivityTheory.ThKEnd.Comp
theorem _root_.solution (hT : ThetaBasic) (hU : Unimod) (hW : DomWeil) (hD : DomSoU) (hF : SoFin) (hR : RealVanish) : IZero := by
  intro F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hp m hm hd hr
  have key : ∀ 𝓕, Dom M om 𝓕 → ∀ φ ∈ 𝓕, φ ∈ SB _ → ∀ f : SInf F (Fin n × Fin d), pureA F f φ ∈ kerS hp := fun 𝓕 h𝓕 φ hφ hs f => by
    obtain ⟨h1, h2⟩ := dom_conv hT hp h𝓕 hφ hs
    refine ⟨h1 f, funext fun h => ?_⟩
    obtain ⟨L, hL⟩ := h2 h
    rw [← hL, hR F E σ B n d X W M χX χW om r s r' s' hp m hm hd hr L fun g _ T hT' f => by
      rw [hL, hL, ← hT'.1 f φ hs, I_left hU hT hp (pureA_mem f hs)]]
    rfl
  obtain ⟨k, hk⟩ := hD F E σ B n d X W M χX χW om r s r' s' hp
  obtain ⟨s1, s2, -⟩ := hF F E σ B n d X W M χX χW om r s r' s' hp
  refine ⟨fun hw Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · obtain ⟨m, f, φ, h1, rfl⟩ := s2 Φ hΦ
    exact (Submodule.sum_mem (kerS hp) fun i _ =>
      key _ (hW F E σ B n d X W M χX χW om r s r' s' hp (Or.inl hw)) _ (h1 i) (h1 i) _).2
  · obtain ⟨m, f, φ, h1, rfl⟩ := s1 Φ hΦ
    exact (Submodule.sum_mem (kerS hp) fun i _ =>
      key _ (fun φ hφ => let ⟨p, G, h⟩ := hk φ hφ; ⟨p, k, G, h⟩) _ (h1 i) (h1 i).1 _).2
end PositivityTheory.ThKEnd.Comp
