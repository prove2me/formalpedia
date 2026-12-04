-- Prove2me | solution 1 for GlobalTheory.T.kummerReductionChernDefectSection_res
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:04:50.437959+00:00
-- url     : https://prove2.me/submissions/ee7c7c83-909c-44ec-b0d9-cbc8eee40219

import Mathlib
import Definitions.hex_35.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerReductionChernDefectSectionRes
import Definitions.hex_89.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CorrFamAddTwo
import Definitions.hex_75.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientReductionFirstChernClassTateTwistAltI
import Definitions.hex_b4.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerReductionChernDefectRestrictionStatement
import Definitions.hex_67.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerReductionChernDefectRestrictStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKummerTorsorSplittingKummerTorsorSplittingStatement
import Definitions.hex_da.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerReductionChernDefectSectionResStatement
import Theorems.hex_56.hex_81.Thm_GlobalTheory_EtC_RedChern_defectSec_res
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
theorem solution : ∀ (Q q : ℕ) [NeZero Q], q ∣ Q → ∀ (U : Scheme.{0}) (u : (Γ(U, ⊤))ˣ), IsUnit (Q : Γ(U, ⊤)) → ∀ (V : Scheme.{0}) (g : V ⟶ U), Sec.res g (GlobalTheory.EtC.RedChern.defectSec Q q U u) = GlobalTheory.EtC.RedChern.defectSec Q q V (Units.map g.appTop.hom.toMonoidHom u) := by
  first | exact @GlobalTheory.EtC.RedChern.defectSec_res | (intros; apply GlobalTheory.EtC.RedChern.defectSec_res <;> all_goals assumption)
