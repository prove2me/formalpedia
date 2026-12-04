-- Prove2me | solution 1 for GlobalTheory.StdFrame.exists_reframe_not_vStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:40:04.194031+00:00
-- url     : https://prove2.me/submissions/c95c00ca-686f-4a62-b1a7-d8147689849a

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_76.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReframeVStdOfPosDef
import Theorems.hex_72.hex_52.Thm_GlobalTheory_StdFrame_exists_gram_ne_one
import Theorems.hex_18.hex_0e.Thm_GlobalTheory_StdFrame_nV_pos
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_a4.Thm_Formalism_L2_Col_nV_pos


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
theorem _root_.solution (D : D7) : ∃ b, ∀ i : Fin D.R.m, ¬ VStd (reframeV D b) i := by
  have key : ∀ j, ∃ b, 1 ≤ j → j ≤ D.R.m → (reframe (D.sp.V j) b).gram ≠ 1 := by
    intro j
    by_cases hj : 1 ≤ j ∧ j ≤ D.R.m
    · obtain ⟨b, hb⟩ := exists_gram_ne_one (D.sp.V j) (by rw [D.sp.V_rank j hj.1 hj.2]; exact nV_pos D.R)
      exact ⟨b, fun _ _ => hb⟩
    · exact ⟨(D.sp.V j).frame, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose b hb using key
  exact ⟨b, fun i h => hb _ (by omega) i.2 h.1⟩
end GlobalTheory.StdFrame
