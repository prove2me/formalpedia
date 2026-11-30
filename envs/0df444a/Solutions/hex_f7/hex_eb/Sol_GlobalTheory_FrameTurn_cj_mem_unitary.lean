-- Prove2me | solution 1 for GlobalTheory.FrameTurn.cj_mem_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:23:06.91427+00:00
-- url     : https://prove2.me/submissions/b1064ae7-3494-4abe-b5db-3eb02b4df554

import Mathlib
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_38.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormSqLeadMinorTurnP
import Theorems.hex_2a.hex_bb.Thm_GlobalTheory_FrameTurn_cj_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open Formalism.QuantumDeterminants Formalism.MainNotions.S.ThB MeasureTheory Matrix
noncomputable section
open GlobalTheory GlobalTheory.FrameTurn
variable {m : ℕ}
namespace GlobalTheory.FrameTurn
theorem _root_.solution {d : Fin m → ℂ} (h : Uni d) {g : Matrix (Fin m) (Fin m) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin m) ℂ) : cj d g ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hg ⊢
  rw [star_eq_conjTranspose] at hg ⊢
  rw [cj_conjTranspose, ← cj_mul h, hg, cj_one h]
end GlobalTheory.FrameTurn
