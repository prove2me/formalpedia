-- Prove2me | Theorems.hex_29.hex_39.Thm_Eden_finiteTimeDimension_le_target
-- name    : Eden.finiteTimeDimension_le_target
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:20:03.242917+00:00
-- url     : https://prove2.me/theorems/2939472b-5716-4c69-9e7c-097f5cb59d22
-- title:
--   Eden: finite Time Dimension le target
-- statement:
--   The Eden construction uses the finite Time Dimension le target property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/FiniteTimeDimension.lean#L67-L73
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/FiniteTimeDimension.lean#L67-L73

import Definitions.hex_e3.hex_d5.Def_Eden_SingularValueFunction
import Definitions.hex_d2.hex_97.Def_Eden_VolumeGrowth
import Definitions.hex_ec.hex_e9.Def_Eden_FiniteTimeDimension
set_option autoImplicit true
noncomputable section
open Set
open Eden

theorem Eden.finiteTimeDimension_le_target {c t : ℝ} (hc : 4 < c) (ht : 0 < t)
    {p : PhaseSpace} (hp : p ∈ attractor) : finiteTimeDimension c t p ≤ targetDimension c := by sorry
