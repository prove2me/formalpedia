-- Prove2me | Theorems.hex_3c.hex_94.Thm_Formalism_MainNotions_G_symbolGeneratorData_le_untopD_of_coe_le
-- name    : Formalism.MainNotions.G.symbolGeneratorData.le_untopD_of_coe_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:56:12.880132+00:00
-- url     : https://prove2.me/theorems/3c945ddc-c99e-5aee-8123-64a3ac8b8e61
-- title:
--   symbol Generator Data: le untop D of coe le
-- statement:
--   The symbol Generator Data construction uses the le untop D of coe le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/CoeUntopDLeAlt.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/CoeUntopDLeAlt.lean#L16-L19

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_c0.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_CoeUntopDLeAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.symbolGeneratorData.le_untopD_of_coe_le {x : WithTop ℤ} {c d : ℤ} (h : ((c : ℤ) : WithTop ℤ) ≤ x) (hd : c ≤ d) : c ≤ x.untopD d := by sorry
