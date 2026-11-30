-- Prove2me | solution 1 for GroundTheory.LocalField.isCyclic_of_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T01:44:38.824771+00:00
-- url     : https://prove2.me/submissions/92742bd7-39da-4c8f-8568-c1b7a180522a

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_25.hex_26.Def_GroundTheory_LocalFields_UnramifiedRootsOfUnity
import Definitions.hex_38.hex_fa.Def_GroundTheory_LocalFields_UnramifiedGalois

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial IntermediateField
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable (K L)
namespace GroundTheory.LocalField
theorem _root_.solution (h : ramificationIndex K L = 1) : IsCyclic (L ≃ₐ[K] L) :=
  isCyclic_of_surjective (galoisEquivResidue K L h).symm.toMonoidHom
    (galoisEquivResidue K L h).symm.surjective
end GroundTheory.LocalField
