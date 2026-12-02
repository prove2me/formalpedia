-- Prove2me | solution 1 for DynPrincipalAgent.HJB.barrier_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:06:05.313158+00:00
-- url     : https://prove2.me/submissions/1073b97c-12ad-419c-9f7e-83de6e53922e

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
namespace LG

variable {Θ : Type} (M : Model Θ)

theorem gap (h31 : M.A31) (θ : Θ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) M.T) :
    M.Lund θ t + 1 / M.Λ₀ ≤ M.Lbar θ t := by
  have h1 := (h31.a27.R_bounds θ t ht).2
  have h2 := h31.c_ge θ t ht
  unfold Model.Lund
  linarith

theorem gap_D (hΛ : 0 < M.Λ₀) (h31 : M.A31) (θ : Θ) {t : ℝ} (h0 : 0 ≤ t) (hT : t < M.T) :
    M.Lund θ t + 1 / M.Λ₀ ≤ M.Lbar θ t ∧ (t, M.Lbar θ t) ∈ M.D θ := by
  have g := gap M h31 θ ⟨h0, hT.le⟩
  have : 0 < 1 / M.Λ₀ := by positivity
  exact ⟨g, h0, hT, by linarith, le_rfl⟩

end LG
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.A22) (h31 : M.A31) (θ : Θ) {t : ℝ}
    (h0 : 0 ≤ t) (hT : t < M.T) :
    M.Lund θ t + 1 / M.Λ₀ ≤ M.Lbar θ t ∧ (t, M.Lbar θ t) ∈ M.D θ :=
  DynPrincipalAgent.HJB.LG.gap_D M (lt_of_lt_of_le one_pos hM.Λ₀_ge_one) h31 θ h0 hT
