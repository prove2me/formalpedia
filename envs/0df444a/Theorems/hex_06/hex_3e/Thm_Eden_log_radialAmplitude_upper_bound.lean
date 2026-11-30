-- Prove2me | Theorems.hex_06.hex_3e.Thm_Eden_log_radialAmplitude_upper_bound
-- name    : Eden.log_radialAmplitude_upper_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:37:59.095882+00:00
-- url     : https://prove2.me/theorems/063e6a87-d140-5a7c-b919-58c4e90dd0b7
-- title:
--   Eden: log radial Amplitude upper bound
-- statement:
--   The Eden construction uses the log radial Amplitude upper bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/IntegerGrowthBounds.lean#L30-L36
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/IntegerGrowthBounds.lean#L30-L36

import Definitions.hex_ea.hex_b4.Def_Eden_ExteriorCocycle
import Definitions.hex_38.hex_fd.Def_Eden_FactorBounds
import Definitions.hex_b9.hex_ca.Def_Eden_IntegerGrowthBounds
set_option autoImplicit true
noncomputable section
open Set
open Eden

theorem Eden.log_radialAmplitude_upper_bound {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Real.log (radialAmplitude t s) ≤ 3 * t := by sorry
