-- Prove2me | solution 1 for GroundTheory.Global.toIdele_mul_diagonalToNormOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:59:15.984616+00:00
-- url     : https://prove2.me/submissions/f2c8c1e0-47a0-439b-8d76-9268b143dd2b

import Mathlib
import Definitions.hex_3c.hex_7b.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaSplit
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal



set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution (χ : HeckeCharacter K) (ξ : Kˣ) (u : normOneSubgroup K) :
    (χ.toIdele ((u * diagonalToNormOne K ξ : normOneSubgroup K) : IdeleGroup K) : ℂ) =
      χ.toIdele (u : IdeleGroup K) := by
  rw [Subgroup.coe_mul, coe_diagonalToNormOne, map_mul, HeckeCharacter.toIdele_diagonal, mul_one]
end GroundTheory.Global
