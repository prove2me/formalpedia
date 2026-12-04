-- Prove2me | solution 1 for GlobalTheory.StdFrame.exists_reframe_vStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:31:44.34532+00:00
-- url     : https://prove2.me/submissions/586bad05-67d5-439d-8603-b3eadfde1a5d

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_76.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReframeVStdOfPosDef
import Theorems.hex_3e.hex_a8.Thm_GlobalTheory_StdFrame_exists_orthFrame
import Theorems.hex_32.hex_34.Thm_GlobalTheory_StdFrame_vStd_of_frameChoice
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.StdFrame
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR
  Formalism.IndefR.Links Formalism.IndefR.FWT
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.StdFrame
theorem _root_.solution (D : D7) (hpos : ∀ i : Fin D.R.m, D.sp.Vneg ((i : ℕ) + 1) = false) :
    ∃ b, ∀ i : Fin D.R.m, VStd (reframeV D b) i := by
  have key : ∀ j, ∃ b, 1 ≤ j → j ≤ D.R.m → OrthFrame (reframe (D.sp.V j) b) := by
    intro j
    by_cases hj : 1 ≤ j ∧ j ≤ D.R.m
    · have h := D.sp.V_std j hj.1 hj.2
      have hn : D.sp.Vneg j = false := by
        have := hpos ⟨j - 1, by omega⟩
        rwa [show j - 1 + 1 = j by omega] at this
      rw [hn, if_neg Bool.false_ne_true] at h
      obtain ⟨b, hb⟩ := exists_orthFrame _ (D.sp.V_rank j hj.1 hj.2) h
      exact ⟨b, fun _ _ => hb⟩
    · exact ⟨(D.sp.V j).frame, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose b hb using key
  exact ⟨b, fun i => vStd_of_frameChoice (reframeV D b) i (hb _ (by omega) i.2)⟩
end GlobalTheory.StdFrame
