-- Prove2me | Theorems.hex_0b.hex_5b.Thm_GlobalTheory_FinWeil_AdelicChar_exists_psi
-- name    : GlobalTheory.FinWeil.AdelicChar.exists_psi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:15:02.345247+00:00
-- url     : https://prove2.me/theorems/0b5bfe37-d008-514a-84a6-e355d59c33f0
-- title:
--   Adelic Char: exists psi
-- statement:
--   The Adelic Char construction uses the exists psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFiniteAdeleExtendedCharacterOfCurve.lean#L105-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFiniteAdeleExtendedCharacterOfCurve.lean#L105-L134

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Definitions.hex_18.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteAdeleExtendedCharacterOfCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FinWeil
open scoped BigOperators
open GlobalTheory GlobalTheory.FinWeil GlobalTheory.FinWeil.AdelicChar
variable (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ)

theorem GlobalTheory.FinWeil.AdelicChar.exists_psi : ∀ (D : D7), admG1 D → ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → ∃ ψ : AE D → ℂ, IsPsi D cc δ ψ := by sorry
