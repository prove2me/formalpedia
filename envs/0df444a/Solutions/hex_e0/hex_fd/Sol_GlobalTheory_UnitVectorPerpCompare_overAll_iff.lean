-- Prove2me | solution 1 for GlobalTheory.UnitVectorPerpCompare.overAll_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:11:06.165554+00:00
-- url     : https://prove2.me/submissions/9fb6aec8-377f-4b4a-b4ca-5c1e7288a20f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_8a.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_UnitVectorOrthogonal
import Definitions.hex_10.hex_ee.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeComplements
import Definitions.hex_0a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitVectorPerpAllIff
import Theorems.hex_45.hex_82.Thm_GlobalTheory_UnitVectorPerpCompare_ofKind_iff
import Theorems.hex_07.hex_66.Thm_GlobalTheory_UnitVectorPerpCompare_conclusionAll_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitVectorPerpCompare
open NumberField Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.UnitVectorPerpCompare
theorem _root_.solution : UnitVectorOrthogonal.UnitVectorPerpEveryOver E ↔ SelfDualLatticeComplements.ForallPerpOver E := by
  refine forall_congr' fun W => forall_congr' fun M => forall_congr' fun P =>
    forall_congr' fun Q => imp_congr (ofKind_iff W M P Q) (imp_congr Iff.rfl ?_)
  exact conclusionAll_iff W M P Q
end GlobalTheory.UnitVectorPerpCompare
