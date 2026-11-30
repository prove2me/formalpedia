-- Prove2me | solution 1 for GroundTheory.LocalField.abelianRestrict_localReciprocityLimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:39:02.780358+00:00
-- url     : https://prove2.me/submissions/6e789763-b7a4-47bf-849d-945896d01e60

import Mathlib
import Definitions.hex_ea.hex_7c.Def_GroundTheory_LocalFields_LocalReciprocityFinite
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Theorems.hex_b9.hex_a8.Thm_GroundTheory_LocalField_of_abelianRestrict_localReciprocityLimit
import Theorems.hex_17.hex_9d.Thm_GroundTheory_LocalField_of_localReciprocityAbelian_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
variable (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
  [IsMulCommutative (L ≃ₐ[K] L)]
namespace GroundTheory.LocalField
theorem _root_.solution (x : Kˣ) :
    abelianRestrict L (localReciprocityLimit K Ω x) =
      (localReciprocityAbelian L).symm (x : Kˣ ⧸ (normUnits K L).range) := by
  apply (bijective_abelianizationOf L).1
  rw [of_abelianRestrict_localReciprocityLimit, of_localReciprocityAbelian_symm]
end GroundTheory.LocalField
