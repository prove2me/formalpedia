-- Prove2me | Theorems.hex_2d.hex_ee.Thm_DeletionCode_RandomHash_real_joint_uniform
-- name    : DeletionCode.RandomHash.real_joint_uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T05:36:26.904864+00:00
-- url     : https://prove2.me/theorems/2dee3c92-86a8-4c00-b376-f217eb11e8d0
-- title:
--   Random Hash: real joint uniform
-- statement:
--   The manuscript uses independent real weights on [0,1). Their coordinate
--   reduction gives precisely the joint circle law established above.
--
--   Source: https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/RandomHash.lean#L82-L85
-- source:
--   https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/RandomHash.lean#L82-L85

import Definitions.hex_1a.hex_c4.Def_DeletionCode_IntegerTorusMap
import Definitions.hex_75.hex_62.Def_DeletionCode_TorusHaar
import Definitions.hex_50.hex_9a.Def_DeletionCode_CircleUniform
import Definitions.hex_c2.hex_d2.Def_DeletionCode_RandomHash
set_option autoImplicit true
open DeletionCode DeletionCode.RandomHash
open MeasureTheory ProbabilityTheory CircleHash IntegerTorusMap CircleUniform
open scoped BigOperators
variable {I J : Type*} [Fintype I] [Fintype J]

theorem DeletionCode.RandomHash.real_joint_uniform (w : J → I → ℤ)
    (h : LinearIndependent ℚ (fun j i => (w j i : ℚ))) :
    MeasurePreserving (fun weights j => realWeightedHash weights (w j)) (realWeights I) volume := by sorry
