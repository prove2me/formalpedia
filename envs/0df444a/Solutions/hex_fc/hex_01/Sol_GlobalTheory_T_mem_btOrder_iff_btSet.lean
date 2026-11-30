-- Prove2me | solution 1 for GlobalTheory.T.mem_btOrder_iff_btSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:31:20.530656+00:00
-- url     : https://prove2.me/submissions/26bfdebf-46ca-4908-97f7-d3fc4e2c9818

import Mathlib
import Definitions.hex_42.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemBtOrderIffBtSet
import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_8b.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemBtOrderIffBtSetStatement
import Theorems.hex_6e.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_BT_mem_btOrder_iff_mem_btSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (U : Γ.G.left.Opens) (f : T → R), f ∈ Γ.btOrder U ↔ f ∈ Γ.btSet U := by
  first | exact @GlobalTheory.CompanionTheory.Ar.BT.mem_btOrder_iff_mem_btSet | exact GlobalTheory.CompanionTheory.Ar.BT.mem_btOrder_iff_mem_btSet | (intros; apply GlobalTheory.CompanionTheory.Ar.BT.mem_btOrder_iff_mem_btSet <;> assumption)
end _root_.GlobalTheory.T
