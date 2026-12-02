-- Prove2me | Theorems.hex_3a.hex_08.Thm_UpperTheory_subsingleton_hypercohomology_free_of_subsingleton_cohomology
-- name    : UpperTheory.subsingleton_hypercohomology_free_of_subsingleton_cohomology
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:44:26.440526+00:00
-- url     : https://prove2.me/theorems/3a08bf6f-15fb-50bd-9c29-6fa69122f5ce
-- title:
--   Upper Theory: subsingleton hypercohomology free of subsingleton cohomology
-- statement:
--   The Upper Theory construction uses the subsingleton hypercohomology free of subsingleton cohomology property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SubsingletonHypercohomologyFreeOfSubsingletonCoh.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SubsingletonHypercohomologyFreeOfSubsingletonCoh.lean#L7-L14

import Definitions.hex_ae.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BconeDefs
import Definitions.hex_cc.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBijectiveOfQuasiIsoStatement
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_e5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNaturalHomotopyEquivChainsConstantPresheafStatement
import Definitions.hex_ef.hex_20.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SubsingletonHypercohomologyFreeOfSubsingletonCoh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Bc

theorem UpperTheory.subsingleton_hypercohomology_free_of_subsingleton_cohomology :
    ∀ (F : Shv ℤ) (P : PSh) (n : ℤ), Subsingleton (H ℤ (disc.obj P) F n) → Subsingleton (HK ℤ (sgl ((free ℤ).obj P)) F n) := by sorry
