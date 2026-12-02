-- Prove2me | solution 1 for UnitaryProducts.PaperProof.transfer_hull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:16:03.103117+00:00
-- url     : https://prove2.me/submissions/4fe09426-d39b-4844-b26f-903ac3234419

module
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_1a.hex_06.Def_UnitaryProducts_PaperProof_ThmTransfer
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (ev : Fin d → ℝ) {S : Finset (Fin d)} (hS : S.Nonempty)
    {m r : ℝ} (hmem : ∀ i, i ∈ S ↔ |ev i - m| ≤ r) :
    let a := S.inf' hS ev
    let b := S.sup' hS ev
    0 ≤ (b - a) / 2 ∧
      (∀ i, i ∈ S ↔ |ev i - (a + b) / 2| ≤ (b - a) / 2) ∧
      (∃ i ∈ S, ev i = (a + b) / 2 - (b - a) / 2) ∧
      (∃ i ∈ S, ev i = (a + b) / 2 + (b - a) / 2) := by
  dsimp only
  obtain ⟨ia, ha, hea⟩ := S.exists_mem_eq_inf' hS ev
  obtain ⟨ib, hb, heb⟩ := S.exists_mem_eq_sup' hS ev
  have hab : S.inf' hS ev ≤ S.sup' hS ev := (S.inf'_le ev ha).trans (S.le_sup' ev ha)
  refine ⟨div_nonneg (sub_nonneg.mpr hab) zero_le_two, fun i ↦ ?_,
    ⟨ia, ha, by rw [← hea]; ring⟩, ⟨ib, hb, by rw [← heb]; ring⟩⟩
  rw [abs_le]
  constructor
  · intro hi
    have h₁ := S.inf'_le ev hi
    have h₂ := S.le_sup' ev hi
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    have hA := (hmem ia).mp ha
    have hB := (hmem ib).mp hb
    rw [abs_le] at hA hB
    rw [hmem i, abs_le]
    constructor <;> linarith
end UnitaryProducts.PaperProof
