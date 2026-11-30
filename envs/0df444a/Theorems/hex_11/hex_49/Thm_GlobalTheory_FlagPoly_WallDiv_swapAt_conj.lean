-- Prove2me | Theorems.hex_11.hex_49.Thm_GlobalTheory_FlagPoly_WallDiv_swapAt_conj
-- name    : GlobalTheory.FlagPoly.WallDiv.swapAt_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:42:57.814055+00:00
-- url     : https://prove2.me/theorems/1149c65b-cd7a-41da-88fa-5c3ad7b2a6a9
-- title:
--   Wall Div: swap At conj
-- statement:
--   The Wall Div construction uses the swap At conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingOnWallsDivisible.lean#L63-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingOnWallsDivisible.lean#L63-L71

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XSubXDvdOfVanishOnOpenHyperplane
import Definitions.hex_57.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.WallDiv
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagPoly.WallDiv.swapAt_conj (τ : ι) (a c b : Fin N) (hac : a ≠ c) (hab : a ≠ b) :
    swapAt τ a b = swapAt τ c b ∘ swapAt τ a c ∘ swapAt τ c b := by sorry
