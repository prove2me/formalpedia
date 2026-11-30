-- Prove2me | Theorems.hex_2e.hex_3e.Thm_P2M_PI_SzEatI_W_w___le_b__96b7a606f600
-- name    : P2M_PI_SzEatI_W_w___le_b__96b7a606f600
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:51.719383+00:00
-- url     : https://prove2.me/theorems/2e3ea6a6-8ace-5c92-a423-8d6199e94524
-- title:
--   P2 M PI Sz Eat I W w   le b  96b7a606f600: P2 M PI Sz Eat I W w   le b  96b7a606f600
-- statement:
--   The P2 M PI Sz Eat I W w   le b  96b7a606f600 construction uses the P2 M PI Sz Eat I W w   le b  96b7a606f600 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/BDivXNonneg.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/BDivXNonneg.lean#L34-L35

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

theorem P2M_PI_SzEatI_W_w___le_b__96b7a606f600 : L.sc.w'' D.R.n ≤ L.sc.b' := by sorry

alias «PI».«SzEatI».«W».«w''_le_b'» := P2M_PI_SzEatI_W_w___le_b__96b7a606f600
