-- Prove2me | Theorems.hex_28.hex_b7.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_colH_above
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.colH_above
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T04:51:27.804407+00:00
-- url     : https://prove2.me/theorems/28b7d2a0-ec11-54d6-8fd4-6130a9ce40ff
-- title:
--   Genus Gluing: col H above
-- statement:
--   The Genus Gluing construction uses the col H above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXSum.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXSum.lean#L80-L86

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_3d.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXCnt
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_91.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSum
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
variable {N K : ℕ}
variable {vecc : Fin N → Bool} {B : Fin N → ℕ} {ka : Fin (N + 1) → Fin K → ℤ} {nu : ℕ → ℤ}

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.colH_above (ka : Fin (N + 1) → Fin K → ℤ) (c : ℤ) (hc : ∑ i, ∑ m, |ka i m| < c) (i : Fin (N + 1)) :
    colH (ka i) c = 0 := by sorry
