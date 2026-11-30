-- Prove2me | Theorems.hex_11.hex_c1.Thm_PositivityTheory_KB_WhittakerCocycle_pos_open_convex
-- name    : PositivityTheory.KB.WhittakerCocycle.pos_open_convex
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:55:28.985509+00:00
-- url     : https://prove2.me/theorems/11c1685a-ff4f-58be-b5e2-ecb8d2e2c881
-- title:
--   Whittaker Cocycle: pos open convex
-- statement:
--   The Whittaker Cocycle construction uses the pos open convex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/WhittakerSmoothForms/PosDefOfSphere.lean#L51-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/WhittakerSmoothForms/PosDefOfSphere.lean#L51-L66

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_b7.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_PosDefOfSphere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL Filter Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.WhittakerCocycle

theorem PositivityTheory.KB.WhittakerCocycle.pos_open_convex (L : Type) [Field L] [NumberField L] (N : ℕ) :
    IsOpen (Pos L N) ∧ Convex ℝ (Pos L N) := by sorry
