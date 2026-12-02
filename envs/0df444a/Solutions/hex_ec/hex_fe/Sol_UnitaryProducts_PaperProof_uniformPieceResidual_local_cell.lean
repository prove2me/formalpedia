-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniformPieceResidual_local_cell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:05:43.770995+00:00
-- url     : https://prove2.me/submissions/4f17f1c3-9164-44ac-9fdd-de74da8f7477

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Definitions.hex_ba.hex_0f.Def_UnitaryProducts_Prose_ResidualPointwise
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
public import Theorems.hex_67.hex_e5.Thm_UnitaryProducts_PaperProof_allSampleCorrectorFamily_ode
public import Theorems.hex_b1.hex_ce.Thm_UnitaryProducts_PaperProof_uniformCorrectionPiece_derivative
public import Theorems.hex_4d.hex_81.Thm_UnitaryProducts_PaperProof_canonical_cell_residual
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_20.hex_e3.Thm_UnitaryProducts_Paper_UnitStepsProse_clock_bounds
public import Theorems.hex_1b.hex_e8.Thm_UnitaryProducts_Paper_UnitStepsProse_hasDerivWithinAt_local_hamiltonian
public import Theorems.hex_a5.hex_c6.Thm_UnitaryProducts_Paper_UnitStepsProse_sample_mem
public import Theorems.hex_81.hex_9c.Thm_UnitaryProducts_Separation_isHermitian_real_smul
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
attribute [local instance] UnitaryProducts.PaperProof.uniformMeasurableSpace
attribute [local instance] UnitaryProducts.PaperProof.uniformBorelSpace
namespace UnitaryProducts.PaperProof
theorem _root_.solution (T : ℝ) {N : ℕ} (hN : 0 < N)
    (H Hd : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hc : ContinuousOn Hd (Icc (0 : ℝ) 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    :
    let Y := uniformCorrectionPiece T N H Hd hH
    let r : ℝ := clock (N * s)
    let K := fun σ : ℝ ↦ (T / N) • H ((r + σ) / N)
    let Kd := fun σ : ℝ ↦ (T / (N : ℝ) ^ 2) • Hd ((r + σ) / N)
    uniformPieceResidual T N H Y s = (N : ℝ) •
      ((∫ σ in (0 : ℝ)..((N : ℝ) * s - clock (N * s)), Kd σ - Kd 0) -
        I • ((K (((N : ℝ) * s - clock (N * s))) - K 0) * Y (clock (N * s)) s)) := by
  intro Y r K Kd
  let τ := (N : ℝ) * s - clock (N * s)
  let Z := allSampleCorrectorFamily T N H Hd hH (clock (N * s))
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr := clock_bounds (N := N) hs
  have he : (r + τ) / N = s := by dsimp [r, τ]; field_simp; ring
  have hsample : r / N ∈ Icc (0 : ℝ) 1 := sample_mem (N := N) hs
  let f := fun σ : ℝ ↦ (r + σ) / N
  have hf : Monotone f := fun a b hab ↦
    div_le_div_of_nonneg_right (by simpa only [add_comm] using add_le_add_left hab r) hn.le
  have hmap : MapsTo f (uIcc (0 : ℝ) τ) (Icc (0 : ℝ) 1) := by
    intro σ hσ
    apply uIcc_subset_Icc hsample (he.symm ▸ hs)
    simpa only [f, add_zero] using hf.image_uIcc_subset ⟨σ, hσ, rfl⟩
  have hK : ∀ σ ∈ uIcc (0 : ℝ) τ, (K σ).IsHermitian := fun σ hσ ↦
    Separation.isHermitian_real_smul (hH _ (hmap hσ)) (T / N)
  have hKd : ∀ σ ∈ uIcc (0 : ℝ) τ,
      HasDerivWithinAt K (Kd σ) (uIcc 0 τ) σ := fun σ hσ ↦
    hasDerivWithinAt_local_hamiltonian T N r σ (hd _ (hmap hσ)) hmap
  have hcont : ContinuousOn Kd (uIcc (0 : ℝ) τ) :=
    (((hc.comp ((continuous_const.add continuous_id).div_const (N : ℝ)).continuousOn
      hmap).const_smul (T / (N : ℝ) ^ 2)).congr fun _ _ ↦ rfl)
  let hΩ := hK 0 left_mem_uIcc
  have hres := canonical_cell_residual hΩ (Kd 0)
    (uIcc 0 τ) ordConnected_uIcc left_mem_uIcc K Kd hKd hcont rfl rfl
    right_mem_uIcc
  have hsame : (periodicCorrectorData (K 0) hΩ (Kd 0)).2.2 = Z := by
    simp only [Z, allSampleCorrectorFamily, dif_pos hr, K, Kd, add_zero, r]
  rw [hsame] at hres
  have hZd := (allSampleCorrectorFamily_ode T N H Hd hH hr τ).deriv
  change deriv Z τ = _ at hZd
  calc
    uniformPieceResidual T N H Y s =
        (N : ℝ) • (K τ - K 0 - deriv Z τ - I • (K τ * Z τ - Z τ * K 0)) := by
      unfold uniformPieceResidual globalResidual
      rw [(uniformCorrectionPiece_derivative T H Hd hH hr s).deriv, hZd]
      simp only [K, he, add_zero, Y, uniformCorrectionPiece, Z, r, τ,
        smul_sub, smul_mul_assoc, mul_smul_comm, smul_comm (N : ℝ) I,
        smul_smul, pow_two, div_mul_eq_div_div, mul_div_cancel₀ _ hn.ne',
        mul_left_comm (N : ℝ), sample]
    _ = _ := by rw [hres]; rfl
end UnitaryProducts.PaperProof
