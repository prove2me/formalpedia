-- Prove2me | Theorems.hex_00.hex_35.Thm_Formalism_L2_Col_chiW_ne_zero
-- name    : Formalism.L2.Col.chiW_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:03:26.607191+00:00
-- url     : https://prove2.me/theorems/00352d76-06fc-5bbc-8844-8b3e86abe77a
-- title:
--   Col: chi W ne zero
-- statement:
--   The Col construction uses the chi W ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpAevalScaleMonomial.lean#L121-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpAevalScaleMonomial.lean#L121-L121

import Mathlib
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable (K : Type) [Field K] {n : ℕ}

theorem Formalism.L2.Col.chiW_ne_zero (lam : DomWeight n) (g : GL (Fin n) K) : chiW K lam g ≠ 0 := by sorry
