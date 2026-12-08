-- Prove2me | solution 1 for LossyGBS.eq_S23
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T08:07:03.382752+00:00
-- url     : https://prove2.me/submissions/3ab5bf84-a5b6-4d35-941d-4dc99c306381

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_ef.hex_4b.Def_LossyGBS_Setup
import Definitions.hex_ce.hex_e1.Def_LossyGBS_Sampler
import Definitions.hex_31.hex_d6.Def_LossyGBS_Reset
import Definitions.hex_28.hex_9d.Def_LossyGBS_Pair
open scoped ENNReal Matrix
open MeasureTheory Filter Topology Asymptotics
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

/-! Solution to `LossyGBS.eq_S23` (Lim, arXiv:2610.06526v1, Eq. (S23)).
With `S = 2Y - Δ ⪰ 0`, both differences expand into the traces `Tr(ΔSΔ)` and `Tr(SΔS)`,
which are nonnegative because `Δ ⪰ 0` and `S ⪰ 0`. No reused code. -/

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (Y Δ : Matrix ι ι ℝ)
    (hΔ : Δ.PosSemidef) (hΔY : ((2 : ℝ) • Y - Δ).PosSemidef) :
    (Y * Δ * Δ).trace ≤ 2 * (Y * Y * Δ).trace ∧ (Δ * Δ * Δ).trace ≤ 4 * (Y * Y * Δ).trace := by
  obtain ⟨S, hSdef⟩ : ∃ S, S = (2 : ℝ) • Y - Δ := ⟨_, rfl⟩
  rw [← hSdef] at hΔY
  have hY : Y = (1/2 : ℝ) • (Δ + S) := by
    rw [hSdef, add_sub_cancel, smul_smul]; norm_num
  have hΔh : Δᴴ = Δ := hΔ.1
  have hSh : Sᴴ = S := hΔY.1
  -- nonnegativity of the two mixed traces
  have h1 : 0 ≤ (Δ * S * Δ).trace := by
    have := (hΔY.conjTranspose_mul_mul_same Δ).trace_nonneg
    rwa [hΔh] at this
  have h2 : 0 ≤ (S * Δ * S).trace := by
    have := (hΔ.conjTranspose_mul_mul_same S).trace_nonneg
    rwa [hSh] at this
  -- cyclic identities
  have c1 : (S * Δ * Δ).trace = (Δ * S * Δ).trace := by
    rw [Matrix.trace_mul_cycle]
  have c2 : (Δ * Δ * S).trace = (Δ * S * Δ).trace := by
    rw [Matrix.trace_mul_comm (Δ * Δ) S, ← Matrix.mul_assoc, c1]
  have c3 : (Δ * S * S).trace = (S * Δ * S).trace := by
    rw [Matrix.trace_mul_cycle]
  have c4 : (S * S * Δ).trace = (S * Δ * S).trace := by
    rw [Matrix.trace_mul_comm (S * S) Δ, ← Matrix.mul_assoc, c3]
  rw [hY]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, smul_add]
  constructor <;> linarith [c1, c2, c3, c4, h1, h2]
