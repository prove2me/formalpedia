-- Prove2me | solution 1 for UnitaryProducts.PaperProof.exists_oscillation_partition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:51:48.183311+00:00
-- url     : https://prove2.me/submissions/a652210d-fd99-4565-9677-329fee985822

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_cb.hex_53.Def_UnitaryProducts_PaperProof_OscillationFineSteps
public import Theorems.hex_69.hex_34.Thm_UnitaryProducts_exists_pieces_of_regulated
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_72.hex_4f.Thm_UnitaryProducts_switchTime_mono
public import Theorems.hex_0e.hex_05.Thm_UnitaryProducts_switchTime_succ
public import Theorems.hex_c7.hex_4f.Thm_UnitaryProducts_switchTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H : ℝ → 𝕄} (hreg : IsRegulated H 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (s : ℕ → ℝ), IsCheckpointPartition n s ∧
      (∀ j < n, s j < s (j + 1)) ∧
      (∀ j < n, ∀ x ∈ Ioo (s j) (s (j + 1)),
        ∀ y ∈ Ioo (s j) (s (j + 1)), ‖H x - H y‖ ≤ ε) ∧
      (∀ j < n, ∀ x ∈ Ioo (s j) (s (j + 1)),
        ‖H x - H ((s j + s (j + 1)) / 2)‖ ≤ ε) := by
  obtain ⟨n, τ, c, hτ, hsw, _, hb⟩ := exists_pieces_of_regulated
    zero_le_one hreg (half_pos hε)
  let s := switchTime τ
  have hs : IsCheckpointPartition n s :=
    ⟨switchTime_mono fun j ↦ (hτ j).le, switchTime_zero τ, hsw⟩
  have hpair : ∀ j < n, ∀ x ∈ Ioo (s j) (s (j + 1)),
      ∀ y ∈ Ioo (s j) (s (j + 1)), ‖H x - H y‖ ≤ ε := by
    intro j hj x hx y hy
    -- Each point is within ε/2 of the cell value H(c j).
    calc
      ‖H x - H y‖ ≤ ‖H x - H (c j)‖ + ‖H (c j) - H y‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖H x - H (c j)‖ + ‖H y - H (c j)‖ := by rw [norm_sub_rev (H (c j))]
      _ ≤ ε / 2 + ε / 2 := add_le_add (hb j hj x hx) (hb j hj y hy)
      _ = ε := add_halves ε
  -- Positive cell durations make consecutive checkpoints strictly increasing.
  have hstrict : ∀ j < n, s j < s (j + 1) := by
    intro j _
    dsimp [s]
    rw [switchTime_succ]
    exact lt_add_of_pos_right _ (hτ j)
  -- The midpoint belongs to its open cell, so the pairwise bound applies.
  exact ⟨n, s, hs, hstrict, hpair, fun j hj x hx ↦
    hpair j hj x hx _ ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩⟩
end UnitaryProducts.PaperProof
