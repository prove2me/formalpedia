-- Prove2me | solution 2 for NRR.EMP.NormalizedWeightSpace.ext
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:49:22.167511+00:00
-- url     : https://prove2.me/submissions/a9f9964b-f7bb-4e98-a02a-e3fc19f4fdc3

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
theorem solution {u v : EMP.NormalizedWeightSpace n}
    (h : (u : Fin n → ℝ) = (v : Fin n → ℝ)) :
    u = v := by 
  first | (apply Subtype.ext; assumption) | (ext; simp_all) | (ext _; simp_all) | (ext _ _; simp_all) | (apply Subtype.ext; ext; simp_all)
