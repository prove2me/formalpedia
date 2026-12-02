-- Prove2me | solution 1 for DynPrincipalAgent.HJB.theorem_5_1_terminal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:30:55.121832+00:00
-- url     : https://prove2.me/submissions/ebcf760b-808c-4cdb-902b-207dba67519e

import Mathlib
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q51b

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

/-- At the horizon, the problem with quitting has value `0` for every new-hire value `g`. -/
lemma uWith_T {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (g : ℝ → ℝ) (θ : Θ) (x : ℝ) :
    M.uWith S g θ M.T x = 0 := by
  have h0 : ∀ v ∈ M.valSetWith S g θ M.T x, v = 0 := by
    rintro v ⟨η, Z, J, I, _, _, _, _, rfl⟩
    have hF : ∀ ω, ((∫ r in Icc ((M.T : ℝ≥0) : ℝ) (M.hitTime θ M.T x η Z J ω),
          (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
        + (if M.hitTime θ M.T x η Z J ω < M.T then g (M.hitTime θ M.T x η Z J ω) else 0)) = 0 := by
      intro ω
      have hle : M.hitTime θ M.T x η Z J ω ≤ M.T := hittingBtwn_le ω
      have hge : M.T ≤ M.hitTime θ M.T x η Z J ω := le_hittingBtwn le_rfl ω
      have heq : M.hitTime θ M.T x η Z J ω = M.T := le_antisymm hle hge
      rw [heq, if_neg (lt_irrefl _), add_zero]
      exact setIntegral_measure_zero _ (by simp)
    simp [hF]
  show sSup (M.valSetWith S g θ (M.T : ℝ).toNNReal x) = 0
  rw [Real.toNNReal_coe]
  rcases (M.valSetWith S g θ M.T x).eq_empty_or_nonempty with he | hne
  · rw [he, Real.sSup_empty]
  · have : M.valSetWith S g θ M.T x = {0} :=
      (Set.eq_singleton_iff_nonempty_unique_mem).2 ⟨hne, h0⟩
    rw [this, csSup_singleton]

/-- `V^P_0(θ; T) = 0`. -/
lemma V0P_T {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) : M.V0P S θ M.T = 0 := by
  unfold Model.V0P
  rw [Real.toNNReal_coe]
  have h0 : ∀ v ∈ M.valSet0 S θ M.T, v = 0 := by
    rintro v ⟨x, η, Z, J, I, _, _, _, _, _, rfl⟩
    have : ∀ ω, (∫ r in Icc ((M.T : ℝ≥0) : ℝ) M.T,
        (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω)) = 0 := fun ω =>
      setIntegral_measure_zero _ (by simp)
    simp [this]
  rcases (M.valSet0 S θ M.T).eq_empty_or_nonempty with he | hne
  · rw [he, Real.sSup_empty]
  · have : M.valSet0 S θ M.T = {0} :=
      (Set.eq_singleton_iff_nonempty_unique_mem).2 ⟨hne, h0⟩
    rw [this, csSup_singleton]

/-- Theorem 5.1 (i), terminal value: `ū_n(T) = −c^P_T` for every `n ≥ 0`, and `u_n(θ; T, x) = 0`. -/
theorem ubarN_T {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) :
    (∀ n : ℕ, M.ubarN S n M.T = -M.cP M.T) ∧
    (∀ n : ℕ, ∀ θ : Θ, ∀ x : ℝ, M.uN S n θ M.T x = 0) := by
  refine ⟨fun n => ?_, fun n θ x => uWith_T M S _ θ x⟩
  cases n with
  | zero =>
    show M.u0bar S M.T = _
    unfold Model.u0bar
    simp only [V0P_T M S, Real.iSup_const_zero, zero_sub]
  | succ n =>
    show (⨆ θ : Θ, M.uWith S (M.ubarN S n) θ M.T (M.R θ M.T)) - M.cP M.T = _
    simp only [uWith_T M S, Real.iSup_const_zero, zero_sub]

end Q51b
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) :
    (∀ n : ℕ, M.ubarN S n M.T = -M.cP M.T) ∧
    (∀ n : ℕ, ∀ θ : Θ, ∀ x : ℝ, M.uN S n θ M.T x = 0) :=
  DynPrincipalAgent.HJB.Q51b.ubarN_T M S
