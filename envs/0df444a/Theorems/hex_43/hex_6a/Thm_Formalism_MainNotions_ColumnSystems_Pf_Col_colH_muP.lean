-- Prove2me | Theorems.hex_43.hex_6a.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_colH_muP
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Col.colH_muP
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:04:52.99913+00:00
-- url     : https://prove2.me/theorems/436a89e9-0fc1-528d-82b6-594281fd67ec
-- title:
--   Col: col H mu P
-- statement:
--   The Col construction uses the col H mu P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NotCostlyZero.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NotCostlyZero.lean#L27-L31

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

theorem Formalism.MainNotions.ColumnSystems.Pf.Col.colH_muP (nu : ℕ → ℤ) (ka : Fin (N + 1) → Fin K → ℤ) (t : Fin (N + 1 + 1)) (c : ℤ) :
    colH (muP nu ka t) c = (if c ≤ nu t.val then 1 else 0) + colH (kaS ka t) c := by sorry
