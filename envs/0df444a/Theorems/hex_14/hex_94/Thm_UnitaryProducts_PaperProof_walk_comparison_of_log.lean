-- Prove2me | Theorems.hex_14.hex_94.Thm_UnitaryProducts_PaperProof_walk_comparison_of_log
-- name    : UnitaryProducts.PaperProof.walk_comparison_of_log
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:51:36.635763+00:00
-- url     : https://prove2.me/theorems/1494f9bd-e183-53bc-9c89-35edea49efa3
-- title:
--   Paper Proof: walk comparison of log
-- statement:
--   Theorem 4.6 applied to an explicitly given logarithm. Agreement on `[0,1]`
--   identifies both walk derivatives and all sampled factors.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorWalkLeakage.lean#L111-L152
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorWalkLeakage.lean#L111-L152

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

theorem UnitaryProducts.PaperProof.walk_comparison_of_log (T : ℕ) (hT : 0 < T)
    (W H : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    {w : ℝ} (hw : w < 2 * π) (hcH : ContDiffOn ℝ 2 H K)
    (hlog : ∀ s ∈ K, evol (H s) 1 = W s)
    (hwidth : ∀ s (hs : s ∈ K) p q,
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (U : ℝ → 𝕄) (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T) :
    ‖evol (H 1) (1 / 2) * (walk W T).2 * evol (H 0) (-(1 / 2)) - U T‖ ≤
      walkEnergy w W / T := by sorry
