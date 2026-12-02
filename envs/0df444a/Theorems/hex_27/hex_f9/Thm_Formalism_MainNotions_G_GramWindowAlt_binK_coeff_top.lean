-- Prove2me | Theorems.hex_27.hex_f9.Thm_Formalism_MainNotions_G_GramWindowAlt_binK_coeff_top
-- name    : Formalism.MainNotions.G.GramWindowAlt.binK_coeff_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T12:19:17.102373+00:00
-- url     : https://prove2.me/theorems/27f98dae-c5b1-5f45-ad24-71c8ba3ca13f
-- title:
--   Gram Window Alt: bin K coeff top
-- statement:
--   The Gram Window Alt construction uses the bin K coeff top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/BinMatNatDegreeLe.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/BinMatNatDegreeLe.lean#L17-L22

import Definitions.hex_a5.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_PhiPair
import Definitions.hex_9a.hex_8d.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_BinMatNatDegreeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open Polynomial Finset Formalism.GM
variable (K : Type) [Field K] [CharZero K]

theorem Formalism.MainNotions.G.GramWindowAlt.binK_coeff_top (k : ℕ) : (binK K k).coeff k = ((k.factorial : K))⁻¹ := by sorry
