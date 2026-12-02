-- Prove2me | solution 1 for UnitaryProducts.Prose.adjacent_corrector_jump_le_inclusive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:44:53.401606+00:00
-- url     : https://prove2.me/submissions/c47bfbf4-4016-415f-83fa-d189cf3b7f0f

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
public import Definitions.hex_01.hex_cb.Def_UnitaryProducts_Prose_Fidelity
public import Theorems.hex_4c.hex_16.Thm_UnitaryProducts_Corrector_frameBound_nonneg
public import Theorems.hex_ab.hex_46.Thm_UnitaryProducts_Corrector_frameLip_nonneg
public import Theorems.hex_7f.hex_07.Thm_UnitaryProducts_Paper_eigen_interval
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_f6.hex_d5.Thm_UnitaryProducts_norm_frameOp_sub_le
public import Theorems.hex_f7.hex_5c.Thm_UnitaryProducts_norm_sub_le_of_derivWithin_le
public import Theorems.hex_fd.hex_1a.Thm_UnitaryProducts_norm_sub_smul_one_le_of_eigenvalues
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution [NeZero d] {H Hd : ℝ → 𝕄} {N : ℕ}
    (hN : 2 ≤ N) {w h : ℝ} (hw : w < 2 * π) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ h) (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Hd t - Hd s‖ ≤ h * |t - s|) (hdiff : ∀ j : ℕ, ∀ hj : j ≤ N, ∀ p q,
      |(hH _ (unit_sample_mem_le hj)).eigenvalues p -
        (hH _ (unit_sample_mem_le hj)).eigenvalues q| ≤ w) (j : ℕ) (hjN : j < N) :
    ‖frameOp (H ((j + 1 : ℕ) / N)) ((1 / N : ℝ) • Hd ((j + 1 : ℕ) / N)) -
      frameOp (H ((j : ℝ) / N)) ((1 / N : ℝ) • Hd ((j : ℝ) / N))‖ ≤
      (frameBound w * h + 2 * frameLip w * h ^ 2) / (N : ℝ) ^ 2 := by
  -- Taking equal eigenvalue indices in the width hypothesis gives 0 ≤ w.
  have hw0 : 0 ≤ w := by simpa using hdiff j (by omega) (0 : Fin d) (0 : Fin d)
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hs := unit_sample_mem_le (show j ≤ N by omega)
  have ht := unit_sample_mem_le (show j + 1 ≤ N by omega)
  have hh : 0 ≤ h := (norm_nonneg _).trans (hbd _ hs)
  have hwidth (k : ℕ) (hkN : k ≤ N) :
      ∃ z : ℝ, ‖H ((k : ℝ) / N) - (z : ℂ) • 1‖ ≤ w / 2 :=
    ⟨_, norm_sub_smul_one_le_of_eigenvalues (hH _ (unit_sample_mem_le hkN)) hw0
      (eigen_interval _ (hdiff k hkN))⟩
  obtain ⟨z, hz⟩ := hwidth j (by omega)
  obtain ⟨z', hz'⟩ := hwidth (j + 1) (by omega)
  have hstep : |((j + 1 : ℕ) : ℝ) / N - (j : ℝ) / N| = 1 / N := by
    rw [← sub_div, abs_div, abs_of_pos hNR]; push_cast; simp
  have hδ := norm_sub_le_of_derivWithin_le hd hbd _ hs _ ht
  have hD := hlip _ hs _ ht
  rw [hstep] at hδ hD
  have hb := norm_frameOp_sub_le
    (D := (1 / N : ℝ) • Hd ((j + 1 : ℕ) / N))
    (D' := (1 / N : ℝ) • Hd ((j : ℝ) / N)) hw hz' hz
  rw [← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hNR)] at hb
  have hB := frameBound_nonneg hw0
  have hL := frameLip_nonneg hw0
  calc _ ≤ frameBound w * ((1 / N) * ‖Hd ((j + 1 : ℕ) / N) - Hd ((j : ℝ) / N)‖) +
        2 * frameLip w * ((1 / N) * ‖Hd ((j : ℝ) / N)‖) *
          ‖H ((j + 1 : ℕ) / N) - H ((j : ℝ) / N)‖ := hb
    _ ≤ frameBound w * ((1 / N) * (h * (1 / N))) +
        2 * frameLip w * ((1 / N) * h) * (h * (1 / N)) := by
      gcongr
      exact hbd _ hs
    _ = _ := by ring
end UnitaryProducts.Prose
