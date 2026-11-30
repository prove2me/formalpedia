-- Prove2me | Theorems.hex_03.hex_90.Thm_Eden_globalLogGrowth_index_zero
-- name    : Eden.globalLogGrowth_index_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:41:09.434892+00:00
-- url     : https://prove2.me/theorems/03907f7e-f6e0-58ac-bafd-398157fd6c4f
-- title:
--   Eden: global Log Growth index zero
-- statement:
--   The Eden construction uses the global Log Growth index zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/ExactGlobalGrowth.lean#L65-L69
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/ExactGlobalGrowth.lean#L65-L69

import Definitions.hex_75.hex_89.Def_Eden_GlobalGrowthLimits
import Definitions.hex_ec.hex_e9.Def_Eden_FiniteTimeDimension
import Definitions.hex_7d.hex_85.Def_Eden_OrderedStationarySpectrum
import Definitions.hex_a5.hex_7a.Def_Eden_ExactGlobalGrowth
set_option autoImplicit true
noncomputable section
open Set Filter Topology
open Eden

theorem Eden.globalLogGrowth_index_zero {c t : ℝ} (hc : 4 ≤ c) (ht : 0 ≤ t) :
    globalLogGrowth c 0 t = 0 := by sorry
