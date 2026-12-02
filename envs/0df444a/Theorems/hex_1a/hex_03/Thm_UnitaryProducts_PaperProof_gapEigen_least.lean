-- Prove2me | Theorems.hex_1a.hex_03.Thm_UnitaryProducts_PaperProof_gapEigen_least
-- name    : UnitaryProducts.PaperProof.gapEigen_least
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:37:38.257348+00:00
-- url     : https://prove2.me/theorems/1a03e6d8-0663-521e-92c4-c8c946239c58
-- title:
--   Paper Proof: gap Eigen least
-- statement:
--   The final entry of the decreasing list is its least eigenvalue.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L85-L89
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L85-L89

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)

theorem UnitaryProducts.PaperProof.gapEigen_least {H₀ H₁ : 𝕄} (h₀ : H₀.IsHermitian) (h₁ : H₁.IsHermitian)
    (k : Fin (d + 1)) (x : ℝ) :
    gapEigen H₀ H₁ h₀ h₁ (Fin.last d) x ≤ gapEigen H₀ H₁ h₀ h₁ k x := by sorry
