-- Prove2me | solution 1 for DeletionCode.RandomHash.coordinate_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T06:21:17.074532+00:00
-- url     : https://prove2.me/submissions/bc355193-9d28-4807-8b42-51195107ef4d

import Definitions.hex_1a.hex_c4.Def_DeletionCode_IntegerTorusMap
import Definitions.hex_75.hex_62.Def_DeletionCode_TorusHaar
import Definitions.hex_50.hex_9a.Def_DeletionCode_CircleUniform
import Definitions.hex_c2.hex_d2.Def_DeletionCode_RandomHash
import Theorems.hex_bd.hex_a3.Thm_DeletionCode_IntegerTorusMap_continuous_jointHash
import Theorems.hex_7f.hex_50.Thm_DeletionCode_IntegerTorusMap_jointHash_surjective
import Theorems.hex_9a.hex_dd.Thm_DeletionCode_TorusHaar_coordinate_measurePreserving


set_option autoImplicit true
open DeletionCode DeletionCode.RandomHash
open MeasureTheory ProbabilityTheory CircleHash IntegerTorusMap CircleUniform
open scoped BigOperators
variable {I J : Type*} [Fintype I] [Fintype J]
namespace DeletionCode.RandomHash
theorem _root_.solution (w : J → I → ℤ)
    (h : LinearIndependent ℚ (fun j i => (w j i : ℚ))) (j : J) :
    MeasurePreserving (fun weights => weightedHash weights (w j)) volume volume :=
  TorusHaar.coordinate_measurePreserving (jointHash w)
    (continuous_jointHash w) (jointHash_surjective w h) j
end DeletionCode.RandomHash
