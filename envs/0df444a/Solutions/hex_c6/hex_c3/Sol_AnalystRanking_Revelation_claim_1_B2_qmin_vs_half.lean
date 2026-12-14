-- Prove2me | solution 1 for AnalystRanking.Revelation.claim_1_B2_qmin_vs_half
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:34:23.626868+00:00
-- url     : https://prove2.me/submissions/33e0ac66-2642-4e28-be35-9b19dfddc210

import Mathlib
import Definitions.hex_d5.hex_2f.Def_AnalystRanking_Revelation_qminCheck
import Definitions.hex_53.hex_77.Def_AnalystRanking_Revelation_rhoBar
import Definitions.hex_50.hex_fb.Def_AnalystRanking_Revelation_phiBar

open AnalystRanking.Revelation

theorem solution (γ ρ φ : ℝ) (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hφ : 1 < φ) :
    0 < rhoBar γ ∧ (rhoBar γ < ρ → 1 < phiBar γ ρ) ∧
      ((ρ ≤ rhoBar γ ∨ (rhoBar γ < ρ ∧ φ < phiBar γ ρ)) → 1 / 2 < qminCheck γ ρ φ) ∧
      (rhoBar γ < ρ → phiBar γ ρ ≤ φ → qminCheck γ ρ φ ≤ 1 / 2) := by
  clear hρ1 -- The comparison holds for every positive ρ.
  let χ := ρ * γ * (1 - γ)
  let A := χ + γ * (γ - 1 / 2)
  let B := χ - (1 - γ) * (γ - 1 / 2)
  have hg : 0 < γ := by linarith only [hγ1]
  have hgc : 0 < 1 - γ := sub_pos.mpr hγ2
  have hp : 0 < φ := by linarith only [hφ]
  have hD : 0 < (1 - γ) * φ + γ := by positivity
  have hA : 0 < A :=
    add_pos (mul_pos (mul_pos hρ hg) hgc) (mul_pos hg (sub_pos.mpr hγ1))
  have hBA : B < A := by
    dsimp [B, A]
    linarith only [hγ1]
  have hB : B = (ρ - rhoBar γ) * (γ * (1 - γ)) := by
    dsimp [B, χ, rhoBar]
    field_simp
  have hBpos (hr : rhoBar γ < ρ) : 0 < B := by
    rw [hB]
    exact mul_pos (sub_pos.mpr hr) (mul_pos hg hgc)
  -- Clearing the positive denominator gives an affine comparison in φ.
  have hq : 1 / 2 < qminCheck γ ρ φ ↔ φ * B < A := by
    unfold qminCheck
    rw [lt_sub_comm, ← mul_div_assoc, div_lt_iff₀ hD]
    dsimp [A, B, χ]
    constructor <;> intro h <;> linarith only [h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rhoBar
    apply sub_pos.mpr
    rw [div_lt_iff₀ (by positivity : 0 < 2 * γ)]
    linarith only [hγ1]
  · intro hr
    change 1 < A / B
    rw [lt_div_iff₀ (hBpos hr), one_mul]
    exact hBA
  · intro h
    apply hq.mpr
    rcases h with hr | ⟨hr, hlt⟩
    · have hb : B ≤ 0 := by
        rw [hB]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (mul_pos hg hgc).le
      exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hp.le hb) hA
    · change φ < A / B at hlt
      exact (lt_div_iff₀ (hBpos hr)).mp hlt
  · intro hr hle
    change A / B ≤ φ at hle
    exact le_of_not_gt fun h => (not_lt_of_ge ((div_le_iff₀ (hBpos hr)).mp hle)) (hq.mp h)
