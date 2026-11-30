-- Prove2me | Theorems.hex_3a.hex_47.Thm_Formalism_MainNotions_ColumnSystems_Pf_brk_hat
-- name    : Formalism.MainNotions.ColumnSystems.Pf.brk_hat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:33:49.922077+00:00
-- url     : https://prove2.me/theorems/3a47f517-9575-5ffb-a755-bd7107fb365f
-- title:
--   Pf: brk hat
-- statement:
--   The Pf construction uses the brk hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/Bracket.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/Bracket.lean#L14-L24

import Definitions.hex_dc.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NkExponent
import Definitions.hex_a9.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeBeyond
import Definitions.hex_7d.hex_e6.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Bracket
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.brk_hat (m : ℕ) (η δ a : ℝ) (hη0 : 0 ≤ η) (hδη : δ ≤ η) (hδ0 : 0 ≤ δ) (hA0 : 0 ≤ a)
    (hm : (m : ℝ) ≤ η * a) : (a + m) * (1 + δ) ≤ Real.exp (2 * η) * a := by sorry
