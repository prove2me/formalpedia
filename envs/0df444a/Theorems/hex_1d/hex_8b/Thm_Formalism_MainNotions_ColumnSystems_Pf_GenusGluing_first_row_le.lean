-- Prove2me | Theorems.hex_1d.hex_8b.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_first_row_le
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.first_row_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T04:51:08.179223+00:00
-- url     : https://prove2.me/theorems/1d8bbe5a-e985-5246-b191-0dfed8754360
-- title:
--   Genus Gluing: first row le
-- statement:
--   The Genus Gluing construction uses the first row le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXPH.lean#L49-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXPH.lean#L49-L84

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_3d.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXCnt
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_5f.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXPH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.ColumnSystems.Pf.Col

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.first_row_le {n N : ℕ} [NeZero n] {Lt : Letters (Fin N)} {B : Fin N → ℕ} (P : PPath n N Lt B)
    (t : Fin (N + 1)) :
    P.mu t 0 ≤ ∑ a : Fin N, if a.val < t.val ∧ Lt.vec a = true then (B a : ℤ) else 0 := by sorry
