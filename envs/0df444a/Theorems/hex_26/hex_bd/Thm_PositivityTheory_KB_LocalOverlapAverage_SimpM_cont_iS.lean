-- Prove2me | Theorems.hex_26.hex_bd.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_cont_iS
-- name    : PositivityTheory.KB.LocalOverlapAverage.SimpM.cont_iS
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:28:06.22+00:00
-- url     : https://prove2.me/theorems/26bd5e09-3034-4e7a-a751-d8baf40dad3c
-- title:
--   Simp M: cont i S
-- statement:
--   The Simp M construction uses the cont i S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/SimpBdM.lean#L118-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/SimpBdM.lean#L118-L158

import Mathlib
import Definitions.hex_70.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage PositivityTheory.KB.LocalOverlapAverage.SimpM
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem PositivityTheory.KB.LocalOverlapAverage.SimpM.cont_iS {q : ℕ} (A : Fin (q + 1) → V →L[ℝ] V) {B : Set V} (hB : IsCompact B)
    (ω : V → V [⋀^Fin q]→L[ℝ] ℝ) (hω : ContinuousOn ω (KS A B)) :
    ContinuousOn (fun y : Fin (q + 1) → V => iS ω fun j => A j (y j)) (Set.univ.pi fun _ => B) ∧
      ∃ M : ℝ, ∀ y ∈ Set.univ.pi (fun _ : Fin (q + 1) => B), |iS ω fun j => A j (y j)| ≤ M := by sorry
