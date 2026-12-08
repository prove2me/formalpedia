-- Prove2me | Theorems.hex_13.hex_e7.Thm_GlobalTheory_FlatCM_TorsKill_weilIs_one_left
-- name    : GlobalTheory.FlatCM.TorsKill.weilIs_one_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T00:46:34.755753+00:00
-- url     : https://prove2.me/theorems/13e7585a-4b20-5bf5-8d43-61867e8b5c49
-- title:
--   Tors Kill: weil Is one left
-- statement:
--   The Tors Kill construction uses the weil Is one left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearHomKillsTorsionOfWeilPairingDivisible.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearHomKillsTorsionOfWeilPairingDivisible.lean#L38-L45

import Mathlib
import Definitions.hex_46.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearHomProd
import Definitions.hex_70.hex_fd.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PairingIsoPullback
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCmUnitaryShimuraMemClosureLinearHomImagesStatement
import Definitions.hex_1d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearHomKillsTorsionOfWeilPairingDivisible
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.FlatCM GlobalTheory.FlatCM.TorsKill

theorem GlobalTheory.FlatCM.TorsKill.weilIs_one_left (hW : Out.WeilSt) {S : Scheme.{0}} [IsLocallyNoetherian S] (P : Out.PolAV S) {T : Over S}
    (k : ℕ) (y : T ⟶ P.A) (hy : y ^ k = 1) : Out.WeilIs P.A P.L k 1 y 1 := by sorry
