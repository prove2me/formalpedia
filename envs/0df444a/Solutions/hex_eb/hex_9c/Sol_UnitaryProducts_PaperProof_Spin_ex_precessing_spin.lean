-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.ex_precessing_spin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:42:39.395239+00:00
-- url     : https://prove2.me/submissions/f6bd32a8-b51f-45ba-ae93-5b49595c6877

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_9b.hex_5c.Thm_UnitaryProducts_PaperProof_Spin_family_rotated
public import Theorems.hex_43.hex_c6.Thm_UnitaryProducts_PaperProof_Spin_rounded_product_closed
public import Theorems.hex_8c.hex_78.Thm_UnitaryProducts_PaperProof_Spin_full_turn_factor
public import Theorems.hex_d4.hex_c5.Thm_UnitaryProducts_PaperProof_Spin_evolution_closed
public import Theorems.hex_2e.hex_d3.Thm_UnitaryProducts_PaperProof_Spin_full_turn_error_limit
public import Theorems.hex_42.hex_9f.Thm_UnitaryProducts_PaperProof_Spin_error_norm_frame
public import Theorems.hex_3e.hex_84.Thm_UnitaryProducts_PaperProof_Spin_family_derivative
public import Theorems.hex_5a.hex_ab.Thm_UnitaryProducts_PaperProof_Spin_family_derivWithin_norm
public import Theorems.hex_17.hex_6c.Thm_UnitaryProducts_PaperProof_Spin_odd_limit_factored
public import Theorems.hex_42.hex_6e.Thm_UnitaryProducts_PaperProof_Spin_odd_error_limit
public import Theorems.hex_ea.hex_ca.Thm_UnitaryProducts_Paper_evolution_spec
public import Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn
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
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution (ω θ : ℝ) :
    let H := fun s : ℝ ↦ (ω / 2 : ℝ) •
      (evol Z (θ * s / 2) * X * evol Z (-(θ * s / 2)))
    let V := fun T : ℕ ↦ evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2))
    let Uend := fun T : ℕ ↦ evol Z (θ / 2) * evol ((ω * T) • X - θ • Z) (1 / 2)
    (∀ T : ℕ, 0 < T → evolution H T T = Uend T) ∧
    (∀ T : ℕ, 0 < T → V T = evol Z (θ / 2) * step ω (θ / (2 * T)) ^ T) ∧
    (ω = π → Tendsto (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) *
      ‖V (2 * k + 1) - Uend (2 * k + 1)‖) atTop
      (𝓝 ((1 / (2 * π) - 1 / π ^ 2) *
        (‖derivWithin H (Icc (0 : ℝ) 1) 0‖ + ‖derivWithin H (Icc (0 : ℝ) 1) 1‖) *
        Real.sqrt (1 + θ ^ 2 / (4 * (π - 2) ^ 2))))) ∧
    (ω = 2 * π → (∀ T j : ℕ, evol (H (j / T)) 1 = -1) ∧
      Tendsto (fun T : ℕ ↦ ‖V T - Uend T‖) atTop (𝓝 (2 * |Real.sin (θ / 4)|))) := by
  have hfamily : (fun s : ℝ ↦ (ω / 2 : ℝ) •
      (evol Z (θ * s / 2) * X * evol Z (-(θ * s / 2)))) = family ω θ := by
    funext s
    exact (family_rotated ω θ s).symm
  rw [hfamily]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hT
    have hU := evolution_spec (Nat.cast_pos.mpr hT)
      (fun s _ ↦ family_hermitian ω θ s)
      (UnitaryProducts.Prose.regulated_of_continuousOn
        fun s _ ↦ (family_derivative ω θ s).continuousAt.continuousWithinAt)
    exact evolution_closed ω θ hT hU
  · intro T hT
    exact rounded_product_closed ω θ hT
  · intro hω
    subst ω
    rw [family_derivWithin_norm pi_pos.le θ (by constructor <;> norm_num),
      family_derivWithin_norm pi_pos.le θ (by constructor <;> norm_num),
      show π * |θ| / 2 + π * |θ| / 2 = π * |θ| by ring,
      ← odd_limit_factored]
    apply (odd_error_limit θ).congr'
    apply Eventually.of_forall
    intro k
    dsimp only
    rw [error_norm_frame π θ (T := 2 * k + 1) (by omega)]
  · intro hω
    subst ω
    exact ⟨fun T j ↦ full_turn_factor θ (j / T), full_turn_error_limit θ⟩
end UnitaryProducts.PaperProof.Spin
