-- Prove2me | solution 1 for GlobalTheory.LoopC.FixedLift.move_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:27:15.712207+00:00
-- url     : https://prove2.me/submissions/b4b44f2c-d502-459b-b0d0-9c6d78b05962

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralOfUnimodular
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CentralMapMemIntegralUnipotentFixingFrame
import Definitions.hex_c4.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpendicularRankIdealBoundStatement
import Definitions.hex_11.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFramesPerpendicularVectorsStatement
import Definitions.hex_07.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramesSameGramDifferBySkewSolutionStatement
import Definitions.hex_2d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MinorSmulEqRowSpaceOfCofVecOrth
import Definitions.hex_f2.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_XClassesDenom
import Definitions.hex_4b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeNormMulAbsNormSq
import Definitions.hex_2d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardIntegralFramesFixedLiftLe
import Theorems.hex_c8.hex_82.Thm_GlobalTheory_LoopC_FixedLift_gmap_iff
import Theorems.hex_7a.hex_cc.Thm_GlobalTheory_LoopC_FixedLift_frame_move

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
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FixedLift
variable {D : D7}
namespace GlobalTheory.LoopC.FixedLift
theorem _root_.solution {Λ : LatV D} {T T' : D.host.E} {F : Fg D T} {P : LatW D}
    {φ : P →ₗ[𝓞 D.host.E] (hS D).V} {Z : GramM D} {n : (hS D).V ≃ₗ[D.host.E] (hS D).V}
    (hn : FixGr Λ F P φ n) {F' : Fg D T'} (h : F' ∈ FixSet D Λ F T' Z P φ) :
    move n hn.1.1.1 F' ∈ FixSet D Λ F T' Z P φ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hL := (gmap_iff n).1 hn.1.1.2
  refine ⟨⟨(hL _).2 h1.1, rfl⟩, fun a => (hL _).2 (h2 a), ?_, fun p b => ?_⟩
  · rw [← h3]
    funext a b
    change (hS D).hT (frame F a) (frame (move n hn.1.1.1 F') b) = (hS D).hT (frame F a) (frame F' b)
    rw [frame_move]
    conv_lhs => rw [← hn.2.1 a]
    exact hn.1.1.1 _ _
  · rw [frame_move, ← h4 p b]
    conv_lhs => rw [← hn.2.2 p]
    exact hn.1.1.1 _ _
end GlobalTheory.LoopC.FixedLift
