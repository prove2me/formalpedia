-- Prove2me | Theorems.hex_2d.hex_c5.Thm_P2M_PI_SzEatI_W_w___nonneg_efe6af59b9df
-- name    : P2M_PI_SzEatI_W_w___nonneg_efe6af59b9df
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:44.779034+00:00
-- url     : https://prove2.me/theorems/2dc578f5-f193-5967-8719-8f75faaf2d91
-- title:
--   P2 M PI Sz Eat I W w   nonneg efe6af59b9df: P2 M PI Sz Eat I W w   nonneg efe6af59b9df
-- statement:
--   The P2 M PI Sz Eat I W w   nonneg efe6af59b9df construction uses the P2 M PI Sz Eat I W w   nonneg efe6af59b9df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/BDivXNonneg.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/BDivXNonneg.lean#L31-L32

import Definitions.hex_b7.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_Development
import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SzEatI PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G
variable {D : D7} (L : SizeData₂ D)

theorem P2M_PI_SzEatI_W_w___nonneg_efe6af59b9df : 0 ≤ L.sc.w'' D.R.n := by sorry

alias «PI».«SzEatI».«W».«w''_nonneg» := P2M_PI_SzEatI_W_w___nonneg_efe6af59b9df
