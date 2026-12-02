-- Prove2me | solution 1 for UnitaryProducts.PaperProof.thm_unit_steps
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:18:37.817306+00:00
-- url     : https://prove2.me/submissions/fb0b2078-42c8-4a17-9d95-00c87e5ca056

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_ec.hex_e5.Def_UnitaryProducts_PaperProof_UnitRounded
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_51.hex_d0.Def_UnitaryProducts_PaperProof_FrameUnitSteps
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Theorems.hex_4c.hex_62.Thm_UnitaryProducts_PaperProof_thm_unit_steps_endpoint_max
public import Theorems.hex_94.hex_ff.Thm_UnitaryProducts_PaperProof_frame_unit
public import Theorems.hex_ac.hex_5c.Thm_UnitaryProducts_PaperProof_uniform_phase_error_norm
public import Theorems.hex_db.hex_26.Thm_UnitaryProducts_PaperProof_unitProduct_truncation_comparison
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample
public import Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_82.hex_39.Thm_UnitaryProducts_scalarEntryMap_isHermitian
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (H U V : ℝ → 𝕄) (T : ℕ) (hT : 0 < T)
    (hH : IsTimeDepHamiltonian H)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (hV : IsEvolution (fun t ↦ H (sample T (t / T))) V 0 T) :
    ∀ (w : ℝ) (_ : w < 2 * π)
      (_ : ContDiffOn ℝ 1 H (Icc (0 : ℝ) 1))
      (_ : ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖derivWithin H (Icc (0 : ℝ) 1) t - derivWithin H (Icc (0 : ℝ) 1) s‖ ≤ M * |t - s|)
      (_ : ∀ j : ℕ, ∀ hj : j ≤ T, ∀ p q,
        |(hH _ (walkCubic_sample hj)).eigenvalues p -
          (hH _ (walkCubic_sample hj)).eigenvalues q| ≤ w)
      (F : ℝ → ℝ) (_ : ∀ x, F (-x) = -F x),
      let Nf : ℝ → ℝ := fun x ↦ ∑' n : ℕ+, 2 / (4 * π ^ 2 * (n : ℝ) ^ 2 - x ^ 2)
      let c₀ := Nf w - Nf (w / 2) / 2
      let c₁ := c₀ / 4 + 1 / 64
      let A := fun s ↦ scalarEntryMap F (H s)
      let ε := ∑ j ∈ Finset.range T, ‖H ((j : ℝ) / T) - A ((j : ℝ) / T)‖
      let Hd := derivWithin H (Icc (0 : ℝ) 1)
      let Φ := fun s ↦ frameOp (H s) (Hd s)
      let J := ∑ j ∈ Finset.range T, ‖Φ (((j : ℝ) + 1) / T) - Φ ((j : ℝ) / T)‖
      let L := unitCenteredNorm Hd
      let M := unitLip Hd
      ∀ bstar : ℝ, unitSupNorm (fun s ↦ Hd s - bstar • (1 : 𝕄)) = L →
      let Lbar := (‖Hd 0 - bstar • (1 : 𝕄)‖ + ‖Hd 1 - bstar • (1 : 𝕄)‖) / 2
      ∀ b : ℝ,
        let B := ‖centeredUnitFrameIntegral H V T b T‖ +
          ∫ t in (0 : ℝ)..T,
            ‖deriv (centeredUnitFrameIntegral H V T b) t * centeredUnitFrameIntegral H V T b t‖
        ‖evol (H 1) (1 / 2) * (unitProduct A T).1 * evol (H 0) (-(1 / 2)) - U T‖ ≤
          ε + min B ((1 / T : ℝ) * (2 * c₀ * Lbar + M / 24 + c₁ * L ^ 2 + J)) ∧
        ε + min B ((1 / T : ℝ) * (2 * c₀ * Lbar + M / 24 + c₁ * L ^ 2 + J)) ≤
          ε + (1 / T : ℝ) * (2 * c₀ * Lbar + (1 / 24 + Nf w) * M +
            (c₁ + 2 * deriv Nf w) * L ^ 2) := by
  intro w hw hc hlip hwidth F hF Nf c₀ c₁ A ε Hd Φ J L M
  have hHr := Prose.regulated_of_continuousOn hc.continuousOn
  have hframe := fun b ↦ frame_unit hT hHr hH hU hV b
  intro bstar hbstar Lbar
  obtain ⟨a₀, a₁, hcs, hclosed⟩ := thm_unit_steps_endpoint_max (d := d) w hw
  obtain ⟨hbound, hchain⟩ := hclosed H U T hT hH hc hlip hwidth hU F hF bstar hbstar
  have ha₀ : a₀ = c₀ := hcs.1
  have ha₁ : a₁ = c₁ := by rw [hcs.2, ha₀]
  rw [ha₀, ha₁] at hbound hchain
  intro b B
  have hexact : ‖evol (H 1) (1 / 2) * (unitProduct H T).1 *
      evol (H 0) (-(1 / 2)) - U T‖ ≤ B := by
    have hupper := (abs_le.mp (hframe b)).2
    exact sub_le_iff_le_add'.mp hupper
  have htrunc := unitProduct_truncation_comparison (B := B) T hH
    (fun s hs ↦ scalarEntryMap_isHermitian F hF (hH s hs)) (U T)
    (by
      rw [uniform_phase_error_norm _ _ _ _ (hH 0 (by norm_num)) (hH 1 (by norm_num))]
      exact hexact)
  constructor
  · rw [add_min]
    apply le_min
    · simpa only [add_comm] using htrunc
    · simpa only [one_div_mul_eq_div, add_comm ε] using hbound
  · calc
      _ ≤ ε + (1 / T : ℝ) * (2 * c₀ * Lbar + M / 24 + c₁ * L ^ 2 + J) :=
        add_le_add (le_refl ε) (min_le_right _ _)
      _ ≤ _ := by simpa only [one_div_mul_eq_div, add_comm ε] using hchain
end UnitaryProducts.PaperProof
