-- Prove2me | Theorems.hex_1c.hex_cf.Thm_UnitaryProducts_PaperProof_walk_bands_principal_logarithm
-- name    : UnitaryProducts.PaperProof.walk_bands_principal_logarithm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:51:13.732788+00:00
-- url     : https://prove2.me/theorems/1ccfda12-b513-5de9-b42b-160a4f393e67
-- title:
--   Paper Proof: walk bands principal logarithm
-- statement:
--   Theorem 4.7: the shifted principal logarithm has exactly the Hermitian
--   spectrum in the selected open turn and exponentiates to the given unitary.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkBands.lean#L36-L52
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkBands.lean#L36-L52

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

theorem UnitaryProducts.PaperProof.walk_bands_principal_logarithm (W : 𝕄) (α : ℝ)
    (hu : star W * W = 1)
    (hcut : Complex.exp (-I * (α : ℂ)) ∉ spectrum ℂ W) :
    let G := ((α + π : ℝ) : ℂ) • (1 : 𝕄) +
      I • cfc Complex.log (Complex.exp (I * ((α + π : ℝ) : ℂ)) • W)
    ∃ hG : G.IsHermitian,
      (∀ i, hG.eigenvalues i ∈ Ioo α (α + 2 * π)) ∧ evol G 1 = W := by sorry
