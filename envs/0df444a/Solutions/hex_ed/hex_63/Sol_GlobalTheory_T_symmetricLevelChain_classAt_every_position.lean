-- Prove2me | solution 1 for GlobalTheory.T.symmetricLevelChain_classAt_every_position
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T18:26:52.799895+00:00
-- url     : https://prove2.me/submissions/71a46033-cb62-42c2-aa26-60080092d08c

import Mathlib
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainClassAtEveryPosition
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_8b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainClassAtEveryPositionStatement
import Theorems.hex_95.hex_f4.Thm_GlobalTheory_SymChain_classAt_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (ν : Measure k), IsUnitVol ν → ∀ (s κ : ℕ) (S : SymData k s κ) (t : Type) [Fintype t] [DecidableEq t], S.ClassAt t ν := by
  first | exact @GlobalTheory.SymChain.classAt_all | exact GlobalTheory.SymChain.classAt_all | (intros; apply GlobalTheory.SymChain.classAt_all <;> assumption)
end _root_.GlobalTheory.T
