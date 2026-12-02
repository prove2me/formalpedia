-- Prove2me | Theorems.hex_45.hex_0f.Thm_UpperTheory_exists_lift_free_to_middle_of_shortExact_acy
-- name    : UpperTheory.exists_lift_free_to_middle_of_shortExact_acy
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:45:34.170958+00:00
-- url     : https://prove2.me/theorems/450f32b8-c8ca-53d4-b1f0-128ad7226a72
-- title:
--   Upper Theory: exists lift free to middle of short Exact acy
-- statement:
--   The Upper Theory construction uses the exists lift free to middle of short Exact acy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsLiftFreeToMiddleOfShortExactAcy.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsLiftFreeToMiddleOfShortExactAcy.lean#L7-L18

import Definitions.hex_ae.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BconeDefs
import Definitions.hex_45.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyCoefficientLongExactSequenceStatement
import Definitions.hex_ed.hex_61.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BijectiveClHypercohomologySingletonZero
import Definitions.hex_b4.hex_ff.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_HypercohomologyPostClEqClComp
import Definitions.hex_50.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsLiftFreeToMiddleOfShortExactAcy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Bc

theorem UpperTheory.exists_lift_free_to_middle_of_shortExact_acy :
    ∀ (Q : Scheme.{0} → Prop) (S : ShortComplex (Shv ℤ)), S.ShortExact → Acy Q S.X₁ → ∀ P : PSh, Supp Q P → ∀ f : (free ℤ).obj P ⟶ S.X₃, ∃ h : (free ℤ).obj P ⟶ S.X₂, h ≫ S.g = f := by sorry
