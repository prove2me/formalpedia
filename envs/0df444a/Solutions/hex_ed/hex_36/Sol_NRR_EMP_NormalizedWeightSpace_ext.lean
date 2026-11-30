-- Prove2me | solution 1 for NRR.EMP.NormalizedWeightSpace.ext
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:18:58.75816+00:00
-- url     : https://prove2.me/submissions/13ca5036-7762-4169-8442-b2dfadbc834c

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
attribute [local ext] NRR.Geometry.ConvexBody.ext



set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP
open NRR.EMP.NormalizedWeightSpace
namespace NRR.EMP.NormalizedWeightSpace
theorem _root_.solution {u v : EMP.NormalizedWeightSpace n}
    (h : (u : Fin n → ℝ) = (v : Fin n → ℝ)) :
    u = v :=
  Subtype.ext h
end NRR.EMP.NormalizedWeightSpace
