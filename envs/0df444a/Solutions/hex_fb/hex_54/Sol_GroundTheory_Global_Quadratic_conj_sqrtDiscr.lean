-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.conj_sqrtDiscr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:04.439353+00:00
-- url     : https://prove2.me/submissions/867395cf-34fd-4c3f-a0a7-6c13a1c48fb3

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Theorems.hex_4f.hex_e8.Thm_GroundTheory_Global_Quadratic_conj_conj
import Theorems.hex_b6.hex_f4.Thm_GroundTheory_Global_Quadratic_coe_conjRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution : conjRing K (sqrtDiscr K) = -sqrtDiscr K := by
  apply RingOfIntegers.coe_injective
  have hc := conj_conj K
  rw [sqrtDiscr, map_sub, map_mul, map_mul]
  push_cast [coe_conjRing, hc]
  ring
end GroundTheory.Global.Quadratic
