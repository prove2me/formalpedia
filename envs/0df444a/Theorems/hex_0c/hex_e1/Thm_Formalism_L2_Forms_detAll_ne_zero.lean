-- Prove2me | Theorems.hex_0c.hex_e1.Thm_Formalism_L2_Forms_detAll_ne_zero
-- name    : Formalism.L2.Forms.detAll_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:57:42.968906+00:00
-- url     : https://prove2.me/theorems/0ce16ce1-8a5a-4a82-aa58-b8b7fbb031e9
-- title:
--   Forms: det All ne zero
-- statement:
--   The Forms construction uses the det All ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrInj.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrInj.lean#L24-L33

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_99.hex_f7.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open MvPolynomial
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Forms.detAll_ne_zero : detAll ι n ≠ 0 := by sorry
