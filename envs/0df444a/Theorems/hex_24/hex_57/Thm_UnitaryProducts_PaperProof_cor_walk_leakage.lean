-- Prove2me | Theorems.hex_24.hex_57.Thm_UnitaryProducts_PaperProof_cor_walk_leakage
-- name    : UnitaryProducts.PaperProof.cor_walk_leakage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:34:18.142966+00:00
-- url     : https://prove2.me/theorems/24571ae7-b52e-5871-b569-6919444b43a1
-- title:
--   Paper Proof: cor walk leakage
-- statement:
--   **Theorem 4.7** (`cor:walk-leakage`). The shifted principal-log formula supplies
--    the unique Hermitian logarithm in the prescribed open turn. The extreme-pair gap
--    estimate and Lemma A.2 give its width and C² regularity. Its endpoint projectors
--    select precisely those eigenvectors whose walk phases lie in the specified arcs.
--    The sampled walk leakage is bounded by its continuous evolution leakage plus
--    `𝓔̃_w(W)/T`. The proof applies Theorem 4.6
--    and Proposition 2.4 with the two half-step phases, whose product is the
--    rounded-clock evolution. The conclusion explicitly supplies existence, pointwise
--    uniqueness, regularity, and width of the logarithm named in the paper. The fixed band rank is not
--   needed for this comparison.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorWalkLeakage.lean#L164-L218
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorWalkLeakage.lean#L164-L218

module
public import Definitions.hex_8f.hex_b6.Def_UnitaryProducts_PaperProof_LemWalkBands
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_9e.hex_ab.Def_UnitaryProducts_PaperProof_WalkBandProjector
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_f7.hex_de.Def_UnitaryProducts_PaperProof_CorWalkLeakage
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1

theorem UnitaryProducts.PaperProof.cor_walk_leakage (W : ℝ → 𝕄) (α β : ℝ → ℝ)
    (hband : HasUnitaryBand W α β) (hc : ContDiffOn ℝ 2 W K) :
    let ϑ := sInf ((fun s ↦ spectralWindowGap true (W s) (α s) (β s)) '' K)
    let w := 2 * π - ϑ
    let P := spectralWindowProjector true (W 0) (α 0) (β 0)
    let Q := spectralWindowProjector true (W 1) (α 1) (β 1)
    ∃ H : ℝ → 𝕄, IsBandLogarithm W α H ∧ ContDiffOn ℝ 2 H K ∧ HasWidth H w ∧
      ∀ (T : ℕ), 1 ≤ T →
        ‖(1 - Q) * (walk W T).2 * P‖ ≤
          ‖(1 - Q) * evolution H T T * P‖ + walkEnergy w W / T := by sorry
