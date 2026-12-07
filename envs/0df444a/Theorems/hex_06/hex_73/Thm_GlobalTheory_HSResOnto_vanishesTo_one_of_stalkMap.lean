-- Prove2me | Theorems.hex_06.hex_73.Thm_GlobalTheory_HSResOnto_vanishesTo_one_of_stalkMap
-- name    : GlobalTheory.HSResOnto.vanishesTo_one_of_stalkMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:22:40.221342+00:00
-- url     : https://prove2.me/theorems/06735088-ec7e-59ee-b14c-0f3bb1256c89
-- title:
--   HSRes Onto: vanishes To one of stalk Map
-- statement:
--   The HSRes Onto construction uses the vanishes To one of stalk Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishesToOneOfStalkMap.lean#L114-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishesToOneOfStalkMap.lean#L114-L122

import Definitions.hex_1b.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeanLogLeOfBounds
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_ed.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataViehwegVanishingNumberFieldTwist
import Definitions.hex_be.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisRegularSequenceOfCommonZerosStatement
import Definitions.hex_d0.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftSectionsZeroSchemeRegularSequenceLineBStatement
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalLiftSectionsOnClosedSubschemeStatement
import Definitions.hex_5f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesToOneOfStalkMap
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HSResOnto
open GlobalTheory.HSCore.VanishNumberField
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {B : LB Y} {O : Y.Opens} {I : Y.IdealSheafData}

theorem GlobalTheory.HSResOnto.vanishesTo_one_of_stalkMap {f : Vanishing.H0 p B O}
    (h : ∀ (z : I.subscheme) (hz : I.subschemeι z ∈ O) (j : (B.pull I.subschemeι).ι)
      (hj : z ∈ (B.pull I.subschemeι).U j),
      (I.subschemeι.stalkMap z).hom (Vanishing.H0.germ (j PUnit.unit) (I.subschemeι z) hz (mem_pull.1 hj) f) = 0) :
    VanishesTo I 1 f := by sorry
