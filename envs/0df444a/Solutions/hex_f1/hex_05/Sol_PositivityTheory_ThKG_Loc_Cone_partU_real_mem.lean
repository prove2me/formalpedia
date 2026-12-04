-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.partU_real_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:10:20.265151+00:00
-- url     : https://prove2.me/submissions/39213273-a703-42d2-9264-8f85cdc7048c

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_88.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqSumWeilComponentsAddTwoSmulLattice
import Definitions.hex_f1.hex_20.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_EvFinIdemSelf
import Theorems.hex_56.hex_0c.Thm_PositivityTheory_ThKG_Loc_Cone_at_real
import Theorems.hex_3a.hex_c2.Thm_PositivityTheory_ThKG_Loc_Cone_partU_sub_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {X : Spc F E n}
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution (g : UA σ X.J) : partU real_mul_self g ∈ UAt σ X (evI F) := by
  show At _ _
  rw [partU_sub_one]; exact at_real _
end PositivityTheory.ThKG.Loc.Cone
