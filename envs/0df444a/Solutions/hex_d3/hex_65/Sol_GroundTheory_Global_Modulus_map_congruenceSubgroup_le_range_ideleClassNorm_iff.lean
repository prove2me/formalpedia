-- Prove2me | solution 1 for GroundTheory.Global.Modulus.map_congruenceSubgroup_le_range_ideleClassNorm_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:18.127886+00:00
-- url     : https://prove2.me/submissions/c1d64edb-d578-4a8a-bc2e-f0dad450c5ce

import Mathlib
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
import Definitions.hex_63.hex_53.Def_GroundTheory_GlobalFields_ClassFieldConsequences_Conductor
import Theorems.hex_71.hex_61.Thm_GroundTheory_Global_Modulus_congruenceSubgroup_le_ker_ideleSymbol_iff
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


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
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup SemiLocal WithZero Function
open scoped NumberField.LiesOver
noncomputable section
universe u
variable {K : Type*} [Field K] [NumberField K]
variable (K) (L : Type*) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  [IsMulCommutative (L ≃ₐ[K] L)]
variable {K}
open GroundTheory.Global.Modulus
namespace GroundTheory.Global.Modulus
theorem _root_.solution (𝔪 : Modulus K) :
    𝔪.congruenceSubgroup.map (IdeleClassGroup.mk K) ≤ (ideleClassNorm K L).range ↔
      conductor K L ∣ 𝔪 := by
  rw [← congruenceSubgroup_le_ker_ideleSymbol_iff, ← ker_reciprocityMap,
    Subgroup.map_le_iff_le_comap]
  exact Iff.rfl
end GroundTheory.Global.Modulus
