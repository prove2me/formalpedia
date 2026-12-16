-- Prove2me | solution 1 for HopfieldPSpin.Shattering.theorem_2_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T20:19:24.544688+00:00
-- url     : https://prove2.me/submissions/c05737f3-341f-435b-8513-478f4dd49580
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_9e.hex_8c.Def_HopfieldPSpin_Shattering_Model
import Definitions.hex_0c.hex_97.Def_HopfieldPSpin_Shattering_Entropy
import Definitions.hex_36.hex_14.Def_HopfieldPSpin_Shattering_Shattered
import Theorems.hex_25.hex_83.Thm_HopfieldPSpin_Shattering_proposition_4_15
import Theorems.hex_ae.hex_11.Thm_HopfieldPSpin_Shattering_lemma_4_13
import Theorems.hex_3f.hex_2a.Thm_HopfieldPSpin_ShatteringAux_analytic_inputs

set_option autoImplicit false
open MeasureTheory Filter Topology
open HopfieldPSpin.Shattering

/-- Theorem 2.2: Proposition 4.15 turns the analytic inputs plus the proved soft-gap
estimate (Lemma 4.13) into shattering. The analytic inputs are the Open child. -/
theorem solution (α : ℝ) (hα : 0 < α) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∀ M : ℕ → ℕ, StorageCondition p M α →
      ∀ law : PatternLaw, ∀ β : ℝ,
        (1 + ε) * Real.sqrt (2 * Real.log p / p) ≤ β →
        β ≤ (1 - ε) * Real.sqrt (2 * Real.log 2) →
        ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
          Tendsto (fun n : ℕ => disorderLaw n (M n) law
              {η | ¬ IsShattered n (radiusR ε p) (radiusBigR ε p) c₁ c₂ c₃ (gibbs n (M n) p β η)})
            atTop (𝓝 0) := by
  rcases HopfieldPSpin.ShatteringAux.analytic_inputs α hα ε hε0 hε1 with ⟨pa, hpa⟩
  rcases HopfieldPSpin.Shattering.lemma_4_13 ε hε0 hε1 with ⟨pg, hpg⟩
  refine ⟨max (max pa pg) 5, ?_⟩
  intro p hp M hM law β hβlo hβhi
  have hpa' : pa ≤ p := le_trans (le_max_left pa pg) (le_trans (le_max_left (max pa pg) 5) hp)
  have hpg' : pg ≤ p := le_trans (le_max_right pa pg) (le_trans (le_max_left (max pa pg) 5) hp)
  have hp5 : 5 ≤ p := le_trans (le_max_right (max pa pg) 5) hp
  rcases hpa p hpa' M hM law β hβlo hβhi with ⟨hF, hL1, hL2, hh⟩
  rcases hpg p hpg' with ⟨hrR, hRhalf, hgap⟩
  rcases hgap β hβlo with ⟨hgle, hglpos⟩
  have hgpos : 0 < gapG p β (radiusR ε p) (radiusBigR ε p) := lt_of_lt_of_le hglpos hgle
  have hp_pos_nat : 0 < p := by omega
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp_pos_nat
  have hrpow : 0 < (p : ℝ) ^ (1 + ε / 4) := Real.rpow_pos_of_pos hp_pos _
  have hrpos : 0 < radiusR ε p := by
    rw [radiusR]
    exact one_div_pos.mpr (mul_pos (by norm_num) hrpow)
  have hr2 : 0 < 2 * radiusR ε p := mul_pos (by norm_num) hrpos
  have hp2 : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp2
  have hinner : 0 < 2 * Real.log (p : ℝ) / (p : ℝ) :=
    div_pos (mul_pos (by norm_num) hlogp) hp_pos
  have hsqrt : 0 < Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) := Real.sqrt_pos.2 hinner
  have hcoef : 0 < 1 + ε := by linarith
  have hlowpos : 0 < (1 + ε) * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) :=
    mul_pos hcoef hsqrt
  have hβpos : 0 < β := lt_of_lt_of_le hlowpos hβlo
  exact HopfieldPSpin.Shattering.proposition_4_15 α hα p hp5 β hβpos M hM law
    hF hL1 hL2 (radiusR ε p) (radiusBigR ε p) hr2 hrR hRhalf hgpos hh
