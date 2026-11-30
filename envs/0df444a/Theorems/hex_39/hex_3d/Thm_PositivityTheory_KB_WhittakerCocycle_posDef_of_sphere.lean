-- Prove2me | Theorems.hex_39.hex_3d.Thm_PositivityTheory_KB_WhittakerCocycle_posDef_of_sphere
-- name    : PositivityTheory.KB.WhittakerCocycle.posDef_of_sphere
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:01:18.252316+00:00
-- url     : https://prove2.me/theorems/393d2294-8e92-5b96-a468-010b1c804595
-- title:
--   Whittaker Cocycle: pos Def of sphere
-- statement:
--   The Whittaker Cocycle construction uses the pos Def of sphere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/WhittakerSmoothForms/PosDefOfSphere.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/WhittakerSmoothForms/PosDefOfSphere.lean#L10-L27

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

theorem PositivityTheory.KB.WhittakerCocycle.posDef_of_sphere {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian)
    (h : ∀ v : Fin N → ℂ, ‖v‖ = 1 → 0 < (star v ⬝ᵥ (M *ᵥ v)).re) : M.PosDef := by sorry
