-- Prove2me | solution 1 for AutobidInapprox.gap_needs_large_spread
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:55:35.436922+00:00
-- url     : https://prove2.me/submissions/77fbae93-9850-4c99-b175-38759811b6ed

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_d9.hex_d3.Thm_AutobidInapprox_poa_multiplier_spread

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (ε : ℝ) (hε : 0 < ε)
    (hW : 0 < I.welfare x) (hgap : (2 - ε) * I.welfare x ≤ I.optAllocWelfare) :
    ∃ i i', m i' ≤ ε * m i := by
  -- a largest and a smallest multiplier
  obtain ⟨imax, -, himax⟩ := Finset.exists_max_image Finset.univ m Finset.univ_nonempty
  obtain ⟨imin, -, himin⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
  have hm1 : ∀ i, 1 ≤ m i := fun i => (heq.1 i).1
  have hmin0 : 0 < m imin := by linarith [hm1 imin]
  set κ : ℝ := m imax / m imin with hκdef
  have hκ : ∀ i i', m i ≤ κ * m i' := by
    intro i i'
    have h1 : m i ≤ m imax := himax i (Finset.mem_univ _)
    have h2 : m imin ≤ m i' := himin i' (Finset.mem_univ _)
    have hk0 : 0 ≤ κ := div_nonneg (by linarith [hm1 imax]) hmin0.le
    calc m i ≤ m imax := h1
      _ = κ * m imin := by rw [hκdef]; field_simp
      _ ≤ κ * m i' := mul_le_mul_of_nonneg_left h2 hk0
  have hpoa := poa_multiplier_spread I hv hNR m x heq κ hκ
  have hκ0 : 0 ≤ κ := div_nonneg (by linarith [hm1 imax]) hmin0.le
  -- κ (2 - ε) W ≤ κ OPT ≤ (2κ - 1) W, so 1 ≤ ε κ
  have h1 : κ * ((2 - ε) * I.welfare x) ≤ (2 * κ - 1) * I.welfare x :=
    le_trans (mul_le_mul_of_nonneg_left hgap hκ0) hpoa
  have h3 : 1 - ε * κ ≤ 0 := by
    by_contra hcon; push Not at hcon
    have := mul_pos hcon hW; nlinarith
  refine ⟨imax, imin, ?_⟩
  have : 1 ≤ ε * (m imax / m imin) := by rw [← hκdef]; linarith
  rw [mul_div_assoc', le_div_iff₀ hmin0] at this
  linarith
