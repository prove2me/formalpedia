-- Prove2me | Theorems.hex_03.hex_df.Thm_Eden_attractor_isGlobalAttractor
-- name    : Eden.attractor_isGlobalAttractor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:39:22.623214+00:00
-- url     : https://prove2.me/theorems/03dfc3d1-9790-5c6b-b35e-50d2c6326261
-- title:
--   Eden: attractor is Global Attractor
-- statement:
--   The product of discs is the compact global attractor for every `c > 0`.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/UniformAttraction.lean#L155-L157
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/UniformAttraction.lean#L155-L157

import Definitions.hex_15.hex_f2.Def_Eden_PhysicalRadius
import Definitions.hex_d1.hex_f2.Def_Eden_AttractorDistance
import Definitions.hex_6e.hex_23.Def_Eden_StrictInvariance
import Definitions.hex_ef.hex_60.Def_Eden_UniformAttraction
set_option autoImplicit true
noncomputable section
open Set Filter
open scoped Topology
open Eden

theorem Eden.attractor_isGlobalAttractor {c : ℝ} (hc : 0 < c) : IsGlobalAttractor c attractor := by sorry
