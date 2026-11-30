-- Prove2me | Theorems.hex_15.hex_2c.Thm_GlobalTheory_SW_Vac_exists_lift
-- name    : GlobalTheory.SW.Vac.exists_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T21:42:15.957664+00:00
-- url     : https://prove2.me/theorems/152c3451-84f9-4141-846a-e91a5dd94b3a
-- title:
--   Vac: exists lift
-- statement:
--   The Vac construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsExOfPow.lean#L252-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsExOfPow.lean#L252-L277

import Mathlib
import Definitions.hex_05.hex_98.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IMemSiegel
import Definitions.hex_6c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SchwartzBruhatInnerProductSelfNonnegBoundsStatement
import Definitions.hex_99.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsExOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex GlobalTheory.SW
open scoped ComplexConjugate Real
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Vac
noncomputable section
variable {κ ι : Type} [Fintype κ] [Fintype ι]

theorem GlobalTheory.SW.Vac.exists_lift (A : AddSubgroup (Matrix κ ι ℚ × Matrix κ ι ℚ)) (hA : A.FG)
    (hd : ∀ y, y ∈ A ↔ ∀ y' ∈ A, ∃ m : ℤ, pr y.1 y'.2 - pr y'.1 y.2 = m) (b : Matrix κ ι ℚ)
    (hb : ∀ a, (a, 0) ∈ A → ∃ m : ℤ, pr b a = m) : ∃ a, (a, b) ∈ A := by sorry
