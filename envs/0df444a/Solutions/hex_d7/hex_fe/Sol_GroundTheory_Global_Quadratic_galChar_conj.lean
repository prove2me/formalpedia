-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.galChar_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:05.844588+00:00
-- url     : https://prove2.me/submissions/62286118-2212-42ff-8d07-36e2a1c2caa3

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Theorems.hex_27.hex_0a.Thm_GroundTheory_Global_Quadratic_conj_ne_one
import Theorems.hex_ab.hex_87.Thm_GroundTheory_Global_Quadratic_galChar_apply_of_ne_one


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
theorem _root_.solution : galChar K (conj K) = -1 :=
  galChar_apply_of_ne_one K (conj_ne_one K)
end GroundTheory.Global.Quadratic
