-- Prove2me | Theorems.hex_25.hex_b6.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_posc
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Col.PH.posc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:04:56.942774+00:00
-- url     : https://prove2.me/theorems/25b6307c-7bc5-5f38-9855-6fc2edefe912
-- title:
--   PH: posc
-- statement:
--   The PH construction uses the posc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NotCostlyZero.lean#L317-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NotCostlyZero.lean#L317-L331

import Definitions.hex_22.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_KGShift
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_b9.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NotCostlyZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.Col
variable {N K : ℕ}
variable {vecc : Fin N → Bool} {B : Fin N → ℕ} {ka : Fin (N + 1) → Fin K → ℤ} {nu : ℕ → ℤ}

theorem Formalism.MainNotions.ColumnSystems.Pf.Col.PH.posc (h : PH vecc B ka nu) (LL : LiftLetters (Fin (N + 1))) (hvs : ∀ i : Fin N, LL.vec i.succ = vecc i)
    (hpos : ∀ i i' : Fin (N + 1), i < i' → LL.vec i' = true → LL.pos i < LL.pos i') (c : ℤ) :
    ∀ i i' : Fin (N + 1), i < i' → IsUsed (muP nu ka) c i → IsCostly (muP nu ka) c i' → LL.pos i < LL.pos i' := by sorry
