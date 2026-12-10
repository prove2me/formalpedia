-- Prove2me | solution 1 for GlobalTheory.ShFam.Descent.Chart.move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T06:07:09.534914+00:00
-- url     : https://prove2.me/submissions/0d856241-fd4a-497a-b3a6-d4da9902dc70

import Mathlib
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_ab.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegers
import Definitions.hex_cf.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromTestAndValLaws
import Definitions.hex_6a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PointsDetectFrobeniusSections
import Definitions.hex_f3.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyAlgHomAlgebraicClosure
import Definitions.hex_1c.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqOfLocallyFractionOnGenerisations
import Definitions.hex_46.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegrallyClosedMvPolynomialOfFinite
import Definitions.hex_90.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueRuleOfRegular
import Theorems.hex_c6.hex_8a.Thm_GlobalTheory_ShFam_Descent_exists_spec
import Theorems.hex_c8.hex_23.Thm_GlobalTheory_ArcUnique_IsFibre_cancel
import Theorems.hex_b0.hex_4b.Thm_GlobalTheory_FamRep_IsTM_cancel
import Theorems.hex_9a.hex_79.Thm_GlobalTheory_FlagTan_exists_frMap
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_25.hex_f3.Thm_GlobalTheory_FramedBaseChange_cancel
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_Frames_FramedBaseChange_exists_frMap
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_LevelCover_exists_spec
import Theorems.hex_11.hex_38.Thm_GlobalTheory_MorAlg_IsPull_cancel
import Theorems.hex_13.hex_d6.Thm_GlobalTheory_ParameterRoot_cancel
import Theorems.hex_51.hex_6f.Thm_GlobalTheory_PolFibre_cancel
import Theorems.hex_d2.hex_fe.Thm_GlobalTheory_RepUniq_NoZero_cancel
import Theorems.hex_50.hex_82.Thm_GlobalTheory_ShFam_Descent_BM_cancel
import Theorems.hex_3c.hex_81.Thm_GlobalTheory_ShFam_Descent_ptF_map
import Theorems.hex_42.hex_00.Thm_GlobalTheory_SqZero_IsAway_cancel
import Theorems.hex_56.hex_6d.Thm_GlobalTheory_ThetaAffineGlue_IsMap_cancel
import Theorems.hex_e0.hex_8c.Thm_GlobalTheory_ThetaCocycle_PullsBack_cancel
import Theorems.hex_44.hex_8e.Thm_GlobalTheory_ThetaSpecialise_PSec_cancel
import Theorems.hex_3f.hex_7f.Thm_GlobalTheory_UU_IsCPMap_cancel
import Theorems.hex_97.hex_ff.Thm_GlobalTheory_ZH_CrdIso_cancel
import Theorems.hex_89.hex_d6.Thm_GlobalTheory_ZM_TMap_cancel
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.FlagTan
open GlobalTheory GlobalTheory.ShFam
open GlobalTheory.ShFam.Descent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {F : Type} [Field F] {e : F ≃+* c.F}
variable (C : FlagCpt Z e)
variable {C}
namespace GlobalTheory.ShFam.Descent
namespace Chart
theorem _root_.solution {y y' : C.Y.X} {P : FrPt Xo c (St C y)} {t : Ix Dw → (Fk C)ˣ} (h : Chart C y P t) (hy : y' ⤳ y) :
    ∃ (sp : St C y →ₐ[c.F] St C y') (P' : FrPt Xo c (St C y')), FrMap sp P P' ∧ Chart C y' P' t ∧
      spMap sp.toRingHom ≫ pt C y = pt C y' ∧ ∀ a, toFk C y' (sp a) = toFk C y a := by
  obtain ⟨sp, h1, h2⟩ := exists_spec hy
  obtain ⟨P', hP⟩ := exists_frMap sp P
  exact ⟨sp, P', hP, ⟨by rw [ptF_map hP.1, Category.assoc, h.ov, ← Category.assoc, h1], BM.cancel hP h.bm h2⟩, h1, h2⟩
end Chart
end GlobalTheory.ShFam.Descent
