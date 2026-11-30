-- Prove2me | Theorems.hex_3d.hex_20.Thm_P2M_PositivityTheory_KB_WhittakerCocycle_intS__sum_ccc701a58268
-- name    : P2M_PositivityTheory_KB_WhittakerCocycle_intS__sum_ccc701a58268
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:53:20.923365+00:00
-- url     : https://prove2.me/theorems/3d2066ab-8c7d-5cbd-b26b-1b55a4cb9776
-- title:
--   P2 M Positivity Theory KB Whittaker Cocycle int S  sum ccc701a58268: P2 M Positivity Theory KB Whittaker Cocycle int S  sum ccc701a58268
-- statement:
--   The P2 M Positivity Theory KB Whittaker Cocycle int S  sum ccc701a58268 construction uses the P2 M Positivity Theory KB Whittaker Cocycle int S  sum ccc701a58268 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/WhittakerSmoothForms/IntegrableOnSimp.lean#L60-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/WhittakerSmoothForms/IntegrableOnSimp.lean#L60-L74

import Definitions.hex_dd.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_SimplexMem
import Definitions.hex_1b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_IntegrableOnSimp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.WhittakerCocycle
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem P2M_PositivityTheory_KB_WhittakerCocycle_intS__sum_ccc701a58268 {U : Set V} (hU : Convex ℝ U) {q : ℕ} {ι : Type} (s : Finset ι) (a : ι → ℝ)
    (ω : ι → V → V [⋀^Fin q]→L[ℝ] ℝ) (hω : ∀ i ∈ s, ContinuousOn (ω i) U) {y : Fin (q + 1) → V}
    (hy : ∀ j, y j ∈ U) :
    intS' (∑ i ∈ s, a i • ω i) y = ∑ i ∈ s, a i * intS' (ω i) y := by sorry

alias «PositivityTheory».«KB».«WhittakerCocycle».«intS'_sum» := P2M_PositivityTheory_KB_WhittakerCocycle_intS__sum_ccc701a58268
