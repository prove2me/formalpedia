-- Prove2me | solution 1 for GlobalTheory.LoopC.RowSplit.StarStable.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:02:09.696224+00:00
-- url     : https://prove2.me/submissions/61904c0b-920d-4fff-9cc0-a777a5f9c784

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_e8.hex_1f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusBasic
import Definitions.hex_09.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameFixingIsometrySplitRowLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowSplit
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
namespace GlobalTheory.LoopC.RowSplit
namespace StarStable
theorem _root_.solution {I J : FI E} (hI : StarStable I) (hJ : StarStable J) : StarStable (I * J) := by
  intro x hx
  refine FractionalIdeal.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · rw [star_mul']
    exact FractionalIdeal.mul_mem_mul (hI a ha) (hJ b hb)
  · rw [star_add]
    exact Submodule.add_mem (I * J : FI E).1 ha hb
end StarStable
end GlobalTheory.LoopC.RowSplit
