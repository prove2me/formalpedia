-- Prove2me | solution 1 for UnitaryProducts.PaperProof.rem_truncated_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:46:27.127038+00:00
-- url     : https://prove2.me/submissions/57666983-8f81-4c99-b4d6-95c620eff7aa

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_1a.hex_06.Def_UnitaryProducts_PaperProof_ThmTransfer
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_3e.hex_ba.Def_UnitaryProducts_PaperProof_RemTruncatedEndpoints
public import Theorems.hex_ab.hex_b2.Thm_UnitaryProducts_PaperProof_truncated_endpoint_equal_rank
public import Theorems.hex_0f.hex_8b.Thm_UnitaryProducts_PaperProof_truncated_endpoint_weyl_separation
public import Theorems.hex_d4.hex_85.Thm_UnitaryProducts_PaperProof_truncated_endpoint_norm_identity
public import Theorems.hex_83.hex_05.Thm_UnitaryProducts_PaperProof_ex_truncation_bits
public import Theorems.hex_3d.hex_2c.Thm_UnitaryProducts_PaperProof_prop_transfer
public import Theorems.hex_da.hex_0d.Thm_UnitaryProducts_PaperProof_scalarEntryMap_and_error_isHermitian
public import Theorems.hex_12.hex_41.Thm_UnitaryProducts_abs_eigenvalues_sub_le
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_2d.hex_d5.Thm_UnitaryProducts_isStarProjection_windowProj
public import Theorems.hex_71.hex_01.Thm_UnitaryProducts_norm_le_one_of_star_mul_self
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
open Set UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H U : ℝ → 𝕄} {T : ℝ}
    (hT : 0 < T) (hH : IsTimeDepHamiltonian H)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    {S₀ S₁ : Finset (Fin d)}
    (hS₀ : IsBand (hH 0 ⟨le_rfl, zero_le_one⟩) S₀)
    (hS₁ : IsBand (hH 1 ⟨zero_le_one, le_rfl⟩) S₁)
    (k : ℕ)
    (he₀ : ‖H 0 - (truncation k).2.2.1 (H 0)‖ < bandGap _ hS₀ / 2)
    (he₁ : ‖H 1 - (truncation k).2.2.1 (H 1)‖ < bandGap _ hS₁ / 2) (W : 𝕄) :
    let ε₀ := ‖H 0 - ((truncation k).2.2.1 (H 0))‖
    let ε₁ := ‖H 1 - ((truncation k).2.2.1 (H 1))‖
    let Γ₀ := bandGap _ hS₀
    let Γ₁ := bandGap _ hS₁
    let a₀ := S₀.inf' hS₀.1 (hH 0 ⟨le_rfl, zero_le_one⟩).eigenvalues
    let b₀ := S₀.sup' hS₀.1 (hH 0 ⟨le_rfl, zero_le_one⟩).eigenvalues
    let a₁ := S₁.inf' hS₁.1 (hH 1 ⟨zero_le_one, le_rfl⟩).eigenvalues
    let b₁ := S₁.sup' hS₁.1 (hH 1 ⟨zero_le_one, le_rfl⟩).eigenvalues
    let P₀ := UnitaryProducts.windowProj ((a₀ + b₀) / 2) ((b₀ - a₀) / 2) (H 0)
    let P₁ := UnitaryProducts.windowProj ((a₁ + b₁) / 2) ((b₁ - a₁) / 2) (H 1)
    let P'₀ := UnitaryProducts.windowProj ((a₀ + b₀) / 2) ((b₀ - a₀) / 2 + ε₀)
      ((truncation k).2.2.1 (H 0))
    let P'₁ := UnitaryProducts.windowProj ((a₁ + b₁) / 2) ((b₁ - a₁) / 2 + ε₁)
      ((truncation k).2.2.1 (H 1))
    let hD₀ := (scalarEntryMap_and_error_isHermitian _ (ex_truncation_bits (d := d) k).1
      (hH 0 ⟨le_rfl, zero_le_one⟩)).1
    let hD₁ := (scalarEntryMap_and_error_isHermitian _ (ex_truncation_bits (d := d) k).1
      (hH 1 ⟨zero_le_one, le_rfl⟩)).1
    ‖P₀ - P'₀‖ ≤ ε₀ / (Γ₀ - ε₀) ∧
    ‖P₁ - P'₁‖ ≤ ε₁ / (Γ₁ - ε₁) ∧
    (∀ i, i ∈ S₀ ↔ hD₀.eigenvalues i ∈ Icc (a₀ - ε₀) (b₀ + ε₀)) ∧
    (∀ i, i ∈ S₁ ↔ hD₁.eigenvalues i ∈ Icc (a₁ - ε₁) (b₁ + ε₁)) ∧
    (∀ i, i ∉ S₀ → ∀ x ∈ Icc a₀ b₀,
      Γ₀ ≤ |(hH 0 ⟨le_rfl, zero_le_one⟩).eigenvalues i - x| ∧
      Γ₀ - ε₀ ≤ |hD₀.eigenvalues i - x|) ∧
    (∀ i, i ∉ S₁ → ∀ x ∈ Icc a₁ b₁,
      Γ₁ ≤ |(hH 1 ⟨zero_le_one, le_rfl⟩).eigenvalues i - x| ∧
      Γ₁ - ε₁ ≤ |hD₁.eigenvalues i - x|) ∧
    ε₀ < Γ₀ - ε₀ ∧ ε₁ < Γ₁ - ε₁ ∧
    (∀ i, |(hH 0 ⟨le_rfl, zero_le_one⟩).eigenvalues i - hD₀.eigenvalues i| ≤ ε₀) ∧
    (∀ i, |(hH 1 ⟨zero_le_one, le_rfl⟩).eigenvalues i - hD₁.eigenvalues i| ≤ ε₁) ∧
    Module.finrank ℂ ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) P₀).toLinearMap.range =
      Module.finrank ℂ ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) P'₀).toLinearMap.range ∧
    Module.finrank ℂ ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) P₁).toLinearMap.range =
      Module.finrank ℂ ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) P'₁).toLinearMap.range ∧
    (‖P₀ - P'₀‖ = ‖(1 - P'₀) * P₀‖ ∧ ‖(1 - P'₀) * P₀‖ ≤ ε₀ / (Γ₀ - ε₀)) ∧
    (‖P₁ - P'₁‖ = ‖(1 - P'₁) * P₁‖ ∧ ‖(1 - P'₁) * P₁‖ ≤ ε₁ / (Γ₁ - ε₁)) ∧
    |‖(1 - P'₁) * W * P'₀‖ - ‖(1 - P₁) * U T * P₀‖| ≤
      ‖W - U T‖ + ε₀ / (Γ₀ - ε₀) + ε₁ / (Γ₁ - ε₁) := by
  intro ε₀ ε₁ Γ₀ Γ₁ a₀ b₀ a₁ b₁ P₀ P₁ P'₀ P'₁ hD₀ hD₁
  have hsep₀ := truncated_endpoint_weyl_separation (hH 0 ⟨le_rfl, zero_le_one⟩) hD₀ hS₀ he₀
  have hsep₁ := truncated_endpoint_weyl_separation (hH 1 ⟨zero_le_one, le_rfl⟩) hD₁ hS₁ he₁
  have hrank₀ := truncated_endpoint_equal_rank (hH 0 ⟨le_rfl, zero_le_one⟩) hD₀ hS₀ he₀
  have hrank₁ := truncated_endpoint_equal_rank (hH 1 ⟨zero_le_one, le_rfl⟩) hD₁ hS₁ he₁
  have hnorm₀ := truncated_endpoint_norm_identity (hH 0 ⟨le_rfl, zero_le_one⟩) hD₀ hS₀ he₀
  have hnorm₁ := truncated_endpoint_norm_identity (hH 1 ⟨zero_le_one, le_rfl⟩) hD₁ hS₁ he₁
  have hbound₀ : ‖P₀ - P'₀‖ ≤ ε₀ / (Γ₀ - ε₀) := hnorm₀.1.trans_le hnorm₀.2
  have hbound₁ : ‖P₁ - P'₁‖ ≤ ε₁ / (Γ₁ - ε₁) := hnorm₁.1.trans_le hnorm₁.2
  have htransfer := prop_transfer (P := P₀) (Q := P₁) (Pt := P'₀) (Qt := P'₁)
    (U := U T) (W := W)
    (isStarProjection_windowProj _ _ _) (isStarProjection_windowProj _ _ _)
    (isStarProjection_windowProj _ _ _) (isStarProjection_windowProj _ _ _)
    (show (1 : 𝕄) ∈ unitary 𝕄 from one_mem _) (one_mem _)
    (Commute.one_left P'₁) (Commute.one_left P'₀)
  have hUT : ‖U T‖ ≤ 1 :=
    norm_le_one_of_star_mul_self (hU.2.2.1 T ⟨hT.le, le_rfl⟩)
  have hleft : ‖P'₀ - P₀‖ ≤ ε₀ / (Γ₀ - ε₀) := by
    rw [norm_sub_rev]
    exact hbound₀
  have hright : ‖P'₁ - P₁‖ ≤ ε₁ / (Γ₁ - ε₁) := by
    rw [norm_sub_rev]
    exact hbound₁
  refine ⟨hbound₀, hbound₁, hsep₀.1, hsep₁.1, hsep₀.2.1, hsep₁.2.1,
    hsep₀.2.2, hsep₁.2.2, ?_, ?_, hrank₀.1.trans hrank₀.2.symm,
    hrank₁.1.trans hrank₁.2.symm, hnorm₀, hnorm₁, ?_⟩
  · exact fun i ↦ UnitaryProducts.abs_eigenvalues_sub_le
      (hH 0 ⟨le_rfl, zero_le_one⟩) hD₀ i
  · exact fun i ↦ UnitaryProducts.abs_eigenvalues_sub_le
      (hH 1 ⟨zero_le_one, le_rfl⟩) hD₁ i
  · calc
      _ ≤ ‖W - U T‖ + ‖U T‖ * (‖P'₀ - P₀‖ + ‖P'₁ - P₁‖) := by
        simpa only [one_mul, mul_one] using htransfer
      _ ≤ ‖W - U T‖ + 1 * (‖P'₀ - P₀‖ + ‖P'₁ - P₁‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hUT
          (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ ≤ ‖W - U T‖ + ε₀ / (Γ₀ - ε₀) + ε₁ / (Γ₁ - ε₁) := by
        rw [one_mul]
        linarith
end UnitaryProducts.PaperProof
