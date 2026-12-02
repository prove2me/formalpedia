-- Prove2me | Theorems.hex_3e.hex_b1.Thm_UnitaryProducts_PaperProof_walk_band_log_support
-- name    : UnitaryProducts.PaperProof.walk_band_log_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:51:13.910685+00:00
-- url     : https://prove2.me/theorems/3eb1c178-7ce1-5629-86ae-b0700a949988
-- title:
--   Paper Proof: walk band log support
-- statement:
--   Unnumbered band-log support for **Theorem 4.7** (`cor:walk-leakage`): the logarithm cut at
--   the band's
--   left edge has spectrum in that open turn, width at most `2π - ϑ`, and
--   separation between its interval band and its complement at least the circular gap.
--   The principal-log construction and extreme-pair estimate supply its arc; Lemma A.2
--   then gives its C² regularity.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkBands.lean#L209-L248
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkBands.lean#L209-L248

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

theorem UnitaryProducts.PaperProof.walk_band_log_support (W : ℝ → 𝕄) (α β : ℝ → ℝ) (ϑ : ℝ)
    (hu : (walk W 1).1) (hc : ContDiffOn ℝ 2 W K)
    (horder : ∀ s ∈ K, α s < β s ∧ β s < α s + 2 * π)
    (hband : spectralWindowFamily true W α β)
    (hgc : ContinuousOn (fun s ↦ spectralWindowGap true (W s) (α s) (β s)) K)
    (hϑ : 0 < ϑ) (hϑg : ∀ s ∈ K, ϑ ≤ spectralWindowGap true (W s) (α s) (β s)) :
    ∃ H : ℝ → 𝕄, ∃ hH : ∀ s ∈ K, (H s).IsHermitian,
      ContDiffOn ℝ 2 H K ∧
      (∀ s ∈ K, evol (H s) 1 = W s) ∧
      (∀ s ∈ K, ∀ x ∈ spectrum ℝ (H s), x ∈ Ioo (α s) (α s + 2 * π)) ∧
      (∀ s (hs : s ∈ K), ∀ i j,
        |(hH s hs).eigenvalues i - (hH s hs).eigenvalues j| ≤ 2 * π - ϑ) ∧
      (∀ s (hs : s ∈ K), ∀ i j,
        (hH s hs).eigenvalues i ∈ Ioo (α s) (β s) →
        (hH s hs).eigenvalues j ∉ Ioo (α s) (β s) →
        spectralWindowGap true (W s) (α s) (β s) ≤
          |(hH s hs).eigenvalues i - (hH s hs).eigenvalues j|) := by sorry
