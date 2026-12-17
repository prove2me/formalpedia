-- Prove2me | solution 1 for QStab.Sec9.Cells.cellsCover
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T01:13:08.204206+00:00
-- url     : https://prove2.me/submissions/b3eaff35-5ccd-4678-a9db-103e2ad3e66a

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Definitions.hex_ba.hex_ab.Def_QStab_Sec9_Cell_Interface
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace QStab.Sec9.Cells

open SymQStab.Spec (D)
open SymQStab.Structure (R_old)

theorem D_antitone {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hab : a ≤ b) : D b ≤ D a := by
  unfold D
  apply Real.sqrt_le_sqrt
  have h : Real.sqrt (1 - b ^ 2) ≤ Real.sqrt (1 - a ^ 2) := by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (add_nonneg ha0 hb0)]
  linarith

/-- `D R_old = 11139 / 10000 = (cell 0).r0`.

Upstream `QStab/Cert/Linkage.lean:146` (`D_R_old`).  The upstream proof uses
`push_cast` to coerce the rational cell endpoint to the reals; here the coercion is
spelled out. -/
theorem D_R_old : D R_old = (cell0.r0 : ℝ) := by
  have h : D R_old = (11139 : ℝ) / 10000 := by
    unfold D R_old
    have h1 : 0 ≤ 1 - ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2 := by norm_num
    have h2 : 0 ≤ (11139 / 10000 : ℝ) ^ 2 - 1 := by norm_num
    rw [Real.sq_sqrt h1, show 1 - (1 - ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2) =
      ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2 by ring, Real.sqrt_sq h2,
      show 1 + ((11139 / 10000 : ℝ) ^ 2 - 1) = (11139 / 10000 : ℝ) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  have h2 : (cell0.r0 : ℝ) = (11139 : ℝ) / 10000 := by norm_num [cell0]
  rw [h2]
  exact h

/-- `D (13/25) <= 13635 / 10000 = (cell 9).r1`.

Upstream `QStab/Cert/Linkage.lean:157` (`D_13_25_le`). -/
theorem D_13_25_le : D (13 / 25) ≤ (cell9.r1 : ℝ) := by
  have h : D (13 / 25) ≤ (13635 : ℝ) / 10000 := by
    unfold D
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have h2 : Real.sqrt (1 - (13 / 25 : ℝ) ^ 2) ≤ (13635 / 10000 : ℝ) ^ 2 - 1 := by
      rw [Real.sqrt_le_iff]
      constructor <;> norm_num
    linarith
  have h2 : (cell9.r1 : ℝ) = (13635 : ℝ) / 10000 := by norm_num [cell9]
  rw [h2]
  exact h

/-- Any `r` between the bottom of cell 0 and the top of cell 9 lies in one of the ten
cells (upstream `QStab/Cert/Linkage.lean:168`, `exists_cell_of_r_mem`).  The proof is a
finite rational case split on the ten right endpoints. -/
theorem exists_cell_of_r_mem {r : ℝ} (hlo : (cell0.r0 : ℝ) ≤ r) (hhi : r ≤ (cell9.r1 : ℝ)) :
    ∃ k : Fin 10, ((cell k).r0 : ℝ) ≤ r ∧ r ≤ ((cell k).r1 : ℝ) := by
  by_cases h0 : r ≤ (cell0.r1 : ℝ)
  · exact ⟨0, hlo, h0⟩
  by_cases h1 : r ≤ (cell1.r1 : ℝ)
  · exact ⟨1, le_of_not_ge h0, h1⟩
  by_cases h2 : r ≤ (cell2.r1 : ℝ)
  · exact ⟨2, le_of_not_ge h1, h2⟩
  by_cases h3 : r ≤ (cell3.r1 : ℝ)
  · exact ⟨3, le_of_not_ge h2, h3⟩
  by_cases h4 : r ≤ (cell4.r1 : ℝ)
  · exact ⟨4, le_of_not_ge h3, h4⟩
  by_cases h5 : r ≤ (cell5.r1 : ℝ)
  · exact ⟨5, le_of_not_ge h4, h5⟩
  by_cases h6 : r ≤ (cell6.r1 : ℝ)
  · exact ⟨6, le_of_not_ge h5, h6⟩
  by_cases h7 : r ≤ (cell7.r1 : ℝ)
  · exact ⟨7, le_of_not_ge h6, h7⟩
  by_cases h8 : r ≤ (cell8.r1 : ℝ)
  · exact ⟨8, le_of_not_ge h7, h8⟩
  exact ⟨9, le_of_not_ge h8, hhi⟩


end QStab.Sec9.Cells

open SymQStab.Spec (D)
open SymQStab.Structure (R_old)

/-- **The cell cover of the regime-3 band.**

Every `rho` with `13/25 <= rho <= R_old` lies in one of the ten Section-9 cells, i.e.
`r = D rho` lies in one of the ten intervals `[r0, r1]`.

Upstream `QStab/Cert/Linkage.lean:192` (`cells_cover`), the `(S6)` coverage
condition of manuscript Lemma 9.5 (l. 2416-2419) and Lemma 9.13 (l. 3156-3160). -/

theorem solution :
∀ (ρ : ℝ), 13 / 25 ≤ ρ → ρ ≤ SymQStab.Structure.R_old →
    ∃ k : Fin 10, QStab.Sec9.Cells.InCell (QStab.Sec9.Cells.cell k) ρ := by
  intro ρ hlo hhi
  have hR_lt_one : R_old < 1 := by
    unfold R_old
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hR0 : 0 ≤ R_old := by
    unfold R_old
    exact Real.sqrt_nonneg _
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ < 1 := hhi.trans_lt hR_lt_one
  have hDr_lo : (QStab.Sec9.Cells.cell0.r0 : ℝ) ≤ D ρ := by
    rw [← QStab.Sec9.Cells.D_R_old]
    exact QStab.Sec9.Cells.D_antitone hρ0.le hρ1.le hR0 hR_lt_one.le hhi
  have hDr_hi : D ρ ≤ (QStab.Sec9.Cells.cell9.r1 : ℝ) := by
    refine (QStab.Sec9.Cells.D_antitone (by norm_num) (by norm_num) hρ0.le hρ1.le hlo).trans QStab.Sec9.Cells.D_13_25_le
  obtain ⟨k, hk0, hk1⟩ := QStab.Sec9.Cells.exists_cell_of_r_mem hDr_lo hDr_hi
  exact ⟨k, hρ0, hρ1, hk0, hk1⟩