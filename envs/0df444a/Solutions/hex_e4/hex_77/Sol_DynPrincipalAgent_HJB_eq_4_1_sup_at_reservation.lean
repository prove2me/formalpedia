-- Prove2me | solution 1 for DynPrincipalAgent.HJB.eq_4_1_sup_at_reservation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T14:03:11.94311+00:00
-- url     : https://prove2.me/submissions/4b9806a0-4e9a-4b79-9699-9c08502ec4f0

import Mathlib
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing
import Theorems.hex_06.hex_31.Thm_DynPrincipalAgent_HJB_proposition_4_1_monotone

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q41g

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- **(4.1) from Proposition 3.8 and the monotonicity of Proposition 4.1**: the supremum of the
one-quit value over the admissible promised utilities `x ∈ [R^θ_t, L̄^θ_t]` is attained at the
individual reservation `x = R^θ_t`. -/
theorem sup_at_R (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (g : ℝ → ℝ) (hgm : Measurable g) (K : ℝ) (hK : ∀ s, |g s| ≤ K)
    (t : ℝ) (ht0 : 0 ≤ t) (htT : t < M.T)
    (hne : ∀ x ∈ Ioc (M.R θ t) (M.Lbar θ t), (M.valSetWith S g θ t.toNNReal x).Nonempty)
    (hbdd : BddAbove (M.valSetWith S g θ t.toNNReal (M.R θ t))) :
    sSup ((fun x => M.uWith S g θ t x) '' Icc (M.R θ t) (M.Lbar θ t)) =
      M.uWith S g θ t (M.R θ t) := by
  have htm : t ∈ Icc (0:ℝ) M.T := ⟨ht0, htT.le⟩
  have hRL := (hM.a31.a27.R_bounds θ t htm).2
  have hΛ : 0 < M.Λ₀ := lt_of_lt_of_le one_pos hM.a22.Λ₀_ge_one
  have hc : 0 < M.c θ t := lt_of_lt_of_le (by positivity) (hM.a31.c_ge θ t htm)
  have hLR : M.Lund θ t < M.R θ t := by unfold Model.Lund; linarith
  refine IsGreatest.csSup_eq ⟨⟨M.R θ t, ⟨le_rfl, hRL⟩, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h]
  · have h1 := proposition_4_1_monotone M θ hM S g hgm K hK t ht0 htT (M.R θ t)
      (x - M.R θ t) hLR (by linarith) (by linarith [hx.2])
      (by rw [add_sub_cancel]; exact hne x ⟨h, hx.2⟩) hbdd
    rw [add_sub_cancel] at h1
    exact h1

end Q41g
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (g : ℝ → ℝ) (hgm : Measurable g) (K : ℝ) (hK : ∀ s, |g s| ≤ K)
    (t : ℝ) (ht0 : 0 ≤ t) (htT : t < M.T)
    (hne : ∀ x ∈ Ioc (M.R θ t) (M.Lbar θ t), (M.valSetWith S g θ t.toNNReal x).Nonempty)
    (hbdd : BddAbove (M.valSetWith S g θ t.toNNReal (M.R θ t))) :
    sSup ((fun x => M.uWith S g θ t x) '' Icc (M.R θ t) (M.Lbar θ t)) =
      M.uWith S g θ t (M.R θ t) :=
  DynPrincipalAgent.HJB.Q41g.sup_at_R M θ hM S g hgm K hK t ht0 htT hne hbdd
