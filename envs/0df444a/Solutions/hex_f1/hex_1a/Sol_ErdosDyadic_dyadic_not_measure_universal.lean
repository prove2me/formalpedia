-- Prove2me | solution 1 for ErdosDyadic.dyadic_not_measure_universal
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Jhon Lenin Acuna
-- created : 2026-12-01T07:16:52.444153+00:00
-- url     : https://prove2.me/submissions/f32e335f-fe8d-4977-bc93-7981d3a27efe
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e6.hex_34.Def_erdos_dyadic_D
import Definitions.hex_35.hex_7f.Def_erdos_dyadic_IsPeriodic1
import Definitions.hex_2c.hex_e7.Def_erdos_dyadic_rho
import Theorems.hex_0f.hex_19.Thm_ErdosDyadic_periodic_hitting
import Theorems.hex_9e.hex_58.Thm_ErdosDyadic_dilate_density
import Theorems.hex_2b.hex_a6.Thm_ErdosDyadic_copies_meet_C
import Theorems.hex_5c.hex_81.Thm_ErdosDyadic_measure_C_le

open MeasureTheory Set

theorem solution (η : ℝ) (hη : η ∈ Ioo (0 : ℝ) 1) :
    ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc 0 1 ∧ volume E > ENNReal.ofReal (1 - η) ∧
      ∀ x s : ℝ, s ≠ 0 → ¬ ((fun d : ℝ => x + s * d) '' ErdosDyadic.D ⊆ E) := by
  obtain ⟨hη0, hη1⟩ := hη
  -- hitting sets with p_j = η/24 · 2^{-j}
  have hp : ∀ j : ℕ, (η / 24 * (1 / 2) ^ j) ∈ Ioo (0 : ℝ) 1 := by
    intro j
    refine ⟨by positivity, ?_⟩
    have h1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : 0 < (1 / 2 : ℝ) ^ j := by positivity
    nlinarith
  choose H hHo hHper hHrho hHhit using fun j : ℕ => ErdosDyadic.periodic_hitting _ (hp j)
  set C : Set ℝ := ⋃ j ∈ {j : ℕ | 1 ≤ j},
      (((fun y : ℝ => (2 : ℝ) ^ (-(j : ℤ)) * y) '' H j) ∪
       ((fun y : ℝ => -((2 : ℝ) ^ (-(j : ℤ)) * y)) '' H j)) with hC
  have hCopen : IsOpen C := by
    refine isOpen_biUnion fun j _ => ?_
    have hne : (2 : ℝ) ^ (-(j : ℤ)) ≠ 0 := zpow_ne_zero _ (by norm_num)
    have e1 : (fun y : ℝ => (2 : ℝ) ^ (-(j : ℤ)) * y) '' H j
        = (fun z : ℝ => ((2 : ℝ) ^ (-(j : ℤ)))⁻¹ * z) ⁻¹' H j := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; simpa [hne] using hy
      · intro hz; exact ⟨_, hz, by field_simp⟩
    have e2 : (fun y : ℝ => -((2 : ℝ) ^ (-(j : ℤ)) * y)) '' H j
        = (fun z : ℝ => -(((2 : ℝ) ^ (-(j : ℤ)))⁻¹ * z)) ⁻¹' H j := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; simpa [hne] using hy
      · intro hz; exact ⟨_, hz, by field_simp⟩
    rw [e1, e2]
    exact (hHo j).preimage (by fun_prop) |>.union ((hHo j).preimage (by fun_prop))
  have hmeas : ∀ j, MeasurableSet (H j) := fun j => (hHo j).measurableSet
  have hCle := ErdosDyadic.measure_C_le η ⟨hη0, hη1⟩ H hHper hmeas
    (fun j _ => hHrho j)
  have hcopies := ErdosDyadic.copies_meet_C H
    (fun j _ y t ht => hHhit j y t ht)
  refine ⟨Icc 0 1 \ C, ?_, sdiff_subset, ?_, ?_⟩
  · exact isCompact_Icc.diff hCopen
  · have hsplit : volume (Icc (0:ℝ) 1) ≤ volume (Icc (0:ℝ) 1 \ C) + volume (C ∩ Icc 0 1) := by
      calc volume (Icc (0:ℝ) 1) ≤ volume ((Icc (0:ℝ) 1 \ C) ∪ (C ∩ Icc 0 1)) := by
            apply measure_mono
            intro x hx
            by_cases h : x ∈ C
            · exact Or.inr ⟨h, hx⟩
            · exact Or.inl ⟨hx, h⟩
        _ ≤ _ := measure_union_le _ _
    have hfin : volume (C ∩ Icc 0 1) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (measure_mono inter_subset_right)
    have h1 : ENNReal.ofReal (1 - η) < volume (Icc (0:ℝ) 1 \ C) := by
      have hv : volume (Icc (0:ℝ) 1) = 1 := by simp
      rw [hv] at hsplit
      have hlt : ENNReal.ofReal (η / 2) < ENNReal.ofReal η :=
        (ENNReal.ofReal_lt_ofReal_iff hη0).2 (by linarith)
      have : (1 : ENNReal) ≤ volume (Icc (0:ℝ) 1 \ C) + ENNReal.ofReal (η / 2) :=
        hsplit.trans (by gcongr)
      have h2 : ENNReal.ofReal (1 - η) + ENNReal.ofReal η = 1 := by
        rw [← ENNReal.ofReal_add (by linarith) hη0.le]; simp
      by_contra hcon
      rw [not_lt] at hcon
      have : (1 : ENNReal) < ENNReal.ofReal (1 - η) + ENNReal.ofReal η := by
        calc (1 : ENNReal) ≤ volume (Icc (0:ℝ) 1 \ C) + ENNReal.ofReal (η / 2) := this
          _ ≤ ENNReal.ofReal (1 - η) + ENNReal.ofReal (η / 2) := by gcongr
          _ < ENNReal.ofReal (1 - η) + ENNReal.ofReal η := by
              exact ENNReal.add_lt_add_left (by simp) hlt
      rw [h2] at this; exact lt_irrefl _ this
    exact h1
  · intro x s hs hsub
    obtain ⟨N, hN, hmem⟩ := hcopies x s hs
    have hD : (2 : ℝ) ^ (-(N : ℤ)) ∈ ErdosDyadic.D := by
      refine ⟨N - 1, ?_⟩
      have h : (((N - 1 : ℕ) : ℤ) + 1) = (N : ℤ) := by omega
      show (2 : ℝ) ^ (-(((N - 1 : ℕ) : ℤ) + 1)) = _
      rw [h]
    have := hsub ⟨_, hD, rfl⟩
    exact this.2 hmem
