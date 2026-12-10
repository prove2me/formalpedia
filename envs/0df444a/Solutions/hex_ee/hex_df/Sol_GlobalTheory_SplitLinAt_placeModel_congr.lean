-- Prove2me | solution 1 for GlobalTheory.SplitLinAt.placeModel_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T05:44:53.496974+00:00
-- url     : https://prove2.me/submissions/0714d34f-8cfa-4803-b346-c2a75d562f88

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceSectionAddComplementMul
import Definitions.hex_1d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFramePropertiesStatement
import Definitions.hex_f8.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseVacuumDatumExistsUniqueStatement
import Definitions.hex_ea.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLinearLawHalfVacuumStatement
import Definitions.hex_59.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunSplitPlaceSchroedingerModelStatement
import Definitions.hex_3d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatHalfSplitDatumCompletedLatticeStatement
import Definitions.hex_8d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilHomActionFixOfTrivialAtSplitPlaceStatement
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalCharacterIsUnramifiedOfHeckeUnramStatement
import Definitions.hex_68.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLinearModelLatticeVacuumBase
import Theorems.hex_9d.hex_5c.Thm_GlobalTheory_SplitLinAt_sbHalf_congr
import Theorems.hex_96.hex_f4.Thm_GlobalTheory_SplitLinAt_halfInd_congr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.SplitWeil ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitLinAt
open GlobalTheory.SplitLinear
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.SplitLinAt
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {e : AE D} {Λ Λ' : AddSubgroup (WO S T)}
    (h1 : ∀ u ∈ Λ', IsHalf e u → u ∈ Λ) (h2 : Λ ≤ Λ') {c : ℂ} {f₀ : WO S T → ℂ} {Tm : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)} :
    IsPlaceModel ψ (symplO S T) (heisO ψ S T) e Λ c f₀ Tm ↔ IsPlaceModel ψ (symplO S T) (heisO ψ S T) e Λ' c f₀ Tm := by
  constructor
  · intro H
    exact ⟨fun Φ hΦ => H.trans Φ ((sbHalf_congr h1 h2).2 hΦ), fun Φ hΦ => H.modul Φ ((sbHalf_congr h1 h2).2 hΦ),
      by rw [← halfInd_congr h1 h2]; exact H.vac⟩
  · intro H
    exact ⟨fun Φ hΦ => H.trans Φ ((sbHalf_congr h1 h2).1 hΦ), fun Φ hΦ => H.modul Φ ((sbHalf_congr h1 h2).1 hΦ),
      by rw [halfInd_congr h1 h2]; exact H.vac⟩
end GlobalTheory.SplitLinAt
