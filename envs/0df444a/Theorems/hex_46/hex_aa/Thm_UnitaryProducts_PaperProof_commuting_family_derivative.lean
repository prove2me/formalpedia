-- Prove2me | Theorems.hex_46.hex_aa.Thm_UnitaryProducts_PaperProof_commuting_family_derivative
-- name    : UnitaryProducts.PaperProof.commuting_family_derivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:32:13.936147+00:00
-- url     : https://prove2.me/theorems/46aab9b7-8ab7-5bf1-b172-113dba06ac21
-- title:
--   Paper Proof: commuting family derivative
-- statement:
--   Section 6, the resonance question: in a commuting differentiable family,
--   the derivative commutes with the sample. Thus it has no matrix entries between
--   distinct eigenspaces, in particular between resonant distinct eigenvalues.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExamplesProse.lean#L49-L60
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExamplesProse.lean#L49-L60

module
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Definitions.hex_5f.hex_d7.Def_UnitaryProducts_PaperProof_ExamplesProse
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator
open Set
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.commuting_family_derivative (H Hd : ℝ → 𝕄)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hcomm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Commute (H s) (H t))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Commute (H s) (Hd s) := by sorry
