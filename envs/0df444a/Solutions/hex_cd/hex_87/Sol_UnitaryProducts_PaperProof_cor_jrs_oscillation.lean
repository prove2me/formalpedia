-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cor_jrs_oscillation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:47:09.436558+00:00
-- url     : https://prove2.me/submissions/4ad32b43-c6f4-4ca7-86fe-7415ac4f00e7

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
public import Theorems.hex_7a.hex_6d.Thm_UnitaryProducts_PaperProof_fine_bits_oscillation
public import Theorems.hex_d8.hex_4f.Thm_UnitaryProducts_PaperProof_oscillation_jrs_allocations
public import Theorems.hex_25.hex_00.Thm_UnitaryProducts_PaperProof_transfer_same_projectors
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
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
theorem _root_.solution {H U : ℝ → 𝕄}
    (hreg : IsRegulated H 0 1) (hH : IsTimeDepHamiltonian H)
    (P Q : 𝕄) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hU : IsEvolution (fun t ↦ H (t / (2 * C / δ))) U 0 (2 * C / δ))
    (hcont : ‖(1 - Q) * U (2 * C / δ) * P‖ ≤ C / (2 * C / δ))
    (n : ℕ) (s : ℕ → ℝ) (hs : IsCheckpointPartition n s)
    (hosc : ∀ j < n, ∀ x ∈ Ioo (s j) (s (j + 1)),
      ‖H x - H ((s j + s (j + 1)) / 2)‖ ≤ δ ^ 2 / (8 * C))
    (k σ : ℕ)
    (hsp : ∀ x ∈ Icc (0 : ℝ) 1, RowSparse σ (H x - (truncation k).2.2.1 (H x)))
    (hk : Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹ ≤ δ ^ 2 / (8 * C)) :
    let T := 2 * C / δ
    let W := midpointProductOver ((truncation k).2.2.2 H) T n s
    ‖(1 - Q) * W * P‖ ≤ C / T +
      T * (δ ^ 2 / (8 * C) + Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹) ∧
    C / T + T * (δ ^ 2 / (8 * C) + Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹) ≤
      δ / 2 + δ / 4 + δ / 4 ∧
    ‖(1 - Q) * W * P‖ ≤ δ := by
  intro T W
  have hT : 0 < T := div_pos (mul_pos two_pos hC) hδ
  have hb := fine_bits_oscillation hT hreg hH hU n s hs
    (by positivity : 0 ≤ δ ^ 2 / (8 * C)) hosc k σ hsp
  have htransfer := transfer_same_projectors hP hQ (U T) W
  have hl := (le_abs_self _).trans (htransfer.trans hb)
  have ha := oscillation_jrs_allocations hC hδ
  have hfirst : ‖(1 - Q) * W * P‖ ≤ C / T +
      T * (δ ^ 2 / (8 * C) + Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹) := by
    dsimp only [W, T] at *
    linarith
  have hsecond : C / T + T * (δ ^ 2 / (8 * C) +
      Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹) ≤ δ / 2 + δ / 4 + δ / 4 := by
    calc
      _ ≤ C / T + T * (δ ^ 2 / (8 * C) + δ ^ 2 / (8 * C)) := by gcongr
      _ = _ := by rw [mul_add, ha.1, ha.2.1]; ring
  exact ⟨hfirst, hsecond, (hfirst.trans hsecond).trans_eq ha.2.2⟩
end UnitaryProducts.PaperProof
