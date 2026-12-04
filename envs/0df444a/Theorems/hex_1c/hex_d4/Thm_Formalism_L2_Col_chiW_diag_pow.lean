-- Prove2me | Theorems.hex_1c.hex_d4.Thm_Formalism_L2_Col_chiW_diag_pow
-- name    : Formalism.L2.Col.chiW_diag_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:53:58.876148+00:00
-- url     : https://prove2.me/theorems/1cd4d33e-7a59-5c73-9209-235b36091962
-- title:
--   Col: chi W diag pow
-- statement:
--   The Col construction uses the chi W diag pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpAevalScaleMonomial.lean#L258-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpAevalScaleMonomial.lean#L258-L277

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
variable (K : Type) [Field K] [CharZero K] {n : ℕ}

theorem Formalism.L2.Col.chiW_diag_pow (lam : DomWeight n) (d : Fin n → Kˣ) :
    chiW K lam (brpDiag K d) ^ n = (∏ a, (d a : K)) ^ (wsum lam * (dimW K lam : ℤ)) := by sorry
