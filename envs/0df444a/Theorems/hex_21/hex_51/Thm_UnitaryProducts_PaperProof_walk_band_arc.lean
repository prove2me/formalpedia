-- Prove2me | Theorems.hex_21.hex_51.Thm_UnitaryProducts_PaperProof_walk_band_arc
-- name    : UnitaryProducts.PaperProof.walk_band_arc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:51:13.865965+00:00
-- url     : https://prove2.me/theorems/21516546-02fa-5458-8f93-194394950862
-- title:
--   Paper Proof: walk band arc
-- statement:
--   Arc-construction auxiliary for Theorem 4.7: a walk band supplies the closed arc and,
--   for its Hermitian logarithm, the same band with at least the circular gap.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkBands.lean#L126-L201
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkBands.lean#L126-L201

module
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_94.hex_4d.Def_UnitaryProducts_Prose_WalkBandTransfer
public import Definitions.hex_29.hex_4d.Def_UnitaryProducts_PaperProof_WalkBandGap
public import Definitions.hex_8f.hex_b6.Def_UnitaryProducts_PaperProof_LemWalkBands
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1

theorem UnitaryProducts.PaperProof.walk_band_arc (W : ℝ → 𝕄) (α β : ℝ → ℝ) (ϑ : ℝ)
    (hu : (walk W 1).1) (hc : ContDiffOn ℝ 2 W K)
    (hband : circularBand W α β)
    (hgc : ContinuousOn (fun s ↦ circularGap (W s) (α s) (β s)) K)
    (hϑ : 0 < ϑ) (hϑg : ∀ s ∈ K, ϑ ≤ circularGap (W s) (α s) (β s)) :
    ∃ a : ℝ → ℝ, ContinuousOn a K ∧
      (∀ s ∈ K, ∀ z ∈ spectrum ℂ (W s),
        ∃ θ ∈ Icc (a s) (a s + (2 * π - ϑ)), z = Complex.exp (-I * (θ : ℂ))) ∧
      ∀ (H : ℝ → 𝕄) (hH : ∀ s ∈ K, (H s).IsHermitian),
        (∀ s (hs : s ∈ K), evol (H s) 1 = W s ∧
          ∀ i, (hH s hs).eigenvalues i ∈ Icc (a s) (a s + (2 * π - ϑ))) →
        ∀ s (hs : s ∈ K),
          (∀ x ∈ spectrum ℝ (H s), x ∈ Ioo (α s) (α s + 2 * π)) ∧
          α s ∉ spectrum ℝ (H s) ∧ β s ∉ spectrum ℝ (H s) ∧
          (∀ i j, (hH s hs).eigenvalues i ∈ Ioo (α s) (β s) →
            (hH s hs).eigenvalues j ∉ Ioo (α s) (β s) →
            circularGap (W s) (α s) (β s) ≤
              |(hH s hs).eigenvalues i - (hH s hs).eigenvalues j|) ∧
          (∀ i, (hH s hs).eigenvalues i ∈ Ioo (α s) (β s) ↔
            ∃ θ ∈ Ioo (α s) (β s), Complex.exp (-I * (θ : ℂ)) =
              Complex.exp (-I * ((hH s hs).eigenvalues i : ℂ))) := by sorry
