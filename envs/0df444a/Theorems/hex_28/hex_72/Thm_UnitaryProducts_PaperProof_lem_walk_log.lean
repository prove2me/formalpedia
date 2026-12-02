-- Prove2me | Theorems.hex_28.hex_72.Thm_UnitaryProducts_PaperProof_lem_walk_log
-- name    : UnitaryProducts.PaperProof.lem_walk_log
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:22:17.824001+00:00
-- url     : https://prove2.me/theorems/28722142-f13b-5913-8680-4f4f4c31c5cc
-- title:
--   Paper Proof: lem walk log
-- statement:
--   **Lemma A.2** (`lem:walk-log`): construct the prescribed-window Hermitian logarithm
--   pointwise and prove uniqueness. Local principal-log integral representatives give C²
--   regularity; the first- and second-derivative bounds then extend to the closed interval.
--   The width hypotheses are exactly `0 ≤ w < 2 * π`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L554-L641
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L554-L641

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.PaperProof.lem_walk_log [NeZero d] (a : ℝ → ℝ) (w : ℝ)
    (hw0 : 0 ≤ w) (hw : w < 2 * π) (W : ℝ → 𝕄)
    (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hunit : (walk W 1).1)
    (harc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (W s),
      ∃ θ ∈ Icc (a s) (a s + w), z = Complex.exp (-I * (θ : ℂ)))
    (hc : ContDiffOn ℝ 2 W (Icc (0 : ℝ) 1)) :
    let S : ℝ → ℝ := fun x ↦ if x=0 then 1 else (x/2)/Real.sin (x/2)
    ∃ H : ℝ → 𝕄, ∃ hH : IsTimeDepHamiltonian H,
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1),
        (∀ i, (hH s hs).eigenvalues i ∈ Icc (a s) (a s+w)) ∧ evol (H s) 1=W s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (B : 𝕄) (hB : B.IsHermitian),
        (∀ i, hB.eigenvalues i ∈ Icc (a s) (a s+w)) → evol B 1=W s → B=H s) ∧
      ContDiffOn ℝ 2 H (Icc (0 : ℝ) 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        ‖derivWithin H (Icc (0 : ℝ) 1) s‖ ≤ S w*‖derivWithin W (Icc (0 : ℝ) 1) s‖ ∧
        ‖derivWithin (derivWithin H (Icc (0 : ℝ) 1)) (Icc 0 1) s‖ ≤
          S w*‖derivWithin (derivWithin W (Icc (0 : ℝ) 1)) (Icc 0 1) s‖+
            ‖derivWithin W (Icc (0 : ℝ) 1) s‖^2/Real.cos (w/4)^2 := by sorry
