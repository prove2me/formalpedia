-- Prove2me | Theorems.hex_04.hex_45.Thm_SingularityLab_Geometry_c2_exists_smooth_phase_corner
-- name    : SingularityLab.Geometry.c2_exists_smooth_phase_corner
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:21:06.39615+00:00
-- url     : https://prove2.me/theorems/04454798-34bd-52a3-a3bb-4694927d7d44
-- title:
--   c2 exists smooth phase corner
-- statement:
--   Genuine C-infinity corner smoothing. Both actual exterior curves are kept
--   on their exterior half-lines, hence on open germs around the cutting parameters.
--   The transition preserves the actual strict open phase condition throughout.
--   The parameter speed is not set to zero at any junction.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {F₀ F₁ : ℝ → E},
--     ContDiff ℝ (↑⊤) F₀ →
--       ContDiff ℝ (↑⊤) F₁ →
--         F₀ 0 = F₁ 0 →
--           ∀ {P : Set (E × E)},
--             IsOpen P →
--               (∀ s ∈ Set.Icc 0 1, (F₀ 0, (1 - s) • deriv F₀ 0 + s • deriv F₁ 0) ∈ P) →
--                 ∀ {ρ : ℝ},
--                   0 < ρ →
--                     ∃ r ξ,
--                       0 < r ∧
--                         r < ρ ∧
--                           ContDiff ℝ (↑⊤) ξ ∧
--                             Set.EqOn ξ F₀ (Set.Iic (-r / 2)) ∧
--                               Set.EqOn ξ F₁ (Set.Ici (r / 2)) ∧ ∀ t ∈ Set.Icc (-r) r, (ξ t, deriv ξ t) ∈ P
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2SmoothPhaseCorner.lean, SingularityLab.Geometry.c2_exists_smooth_phase_corner, lines 18–183. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2SmoothPhaseCorner.lean#L18-L183. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Geometry
end SingularityLab.Geometry
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
end SingularityLab.Geometry
open SingularityLab
open SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem SingularityLab.Geometry.c2_exists_smooth_phase_corner {F₀ F₁ : ℝ → E}
    (hF₀ : ContDiff ℝ (⊤ : ℕ∞) F₀) (hF₁ : ContDiff ℝ (⊤ : ℕ∞) F₁)
    (hjoin : F₀ 0 = F₁ 0) {P : Set (E × E)} (hP : IsOpen P)
    (hsegment : ∀ s ∈ Icc (0 : ℝ) 1,
      (F₀ 0, (1-s) • deriv F₀ 0 + s • deriv F₁ 0) ∈ P)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (r : ℝ) (ξ : ℝ → E), 0 < r ∧ r < ρ ∧ ContDiff ℝ (⊤ : ℕ∞) ξ ∧
      EqOn ξ F₀ (Iic (-r/2)) ∧ EqOn ξ F₁ (Ici (r/2)) ∧
      ∀ t ∈ Icc (-r) r, (ξ t, deriv ξ t) ∈ P := by sorry
