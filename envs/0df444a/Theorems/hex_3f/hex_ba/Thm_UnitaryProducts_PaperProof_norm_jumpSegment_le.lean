-- Prove2me | Theorems.hex_3f.hex_ba.Thm_UnitaryProducts_PaperProof_norm_jumpSegment_le
-- name    : UnitaryProducts.PaperProof.norm_jumpSegment_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:11.332864+00:00
-- url     : https://prove2.me/theorems/3fba7327-a141-5b79-b76b-b355cf667cee
-- title:
--   Paper Proof: norm jump Segment le
-- statement:
--   The norm of an affine interpolant is bounded by the common endpoint bound.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedJumpsSupport.lean#L58-L68
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedJumpsSupport.lean#L58-L68

module
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology InnerProductSpace
open Complex Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)

theorem UnitaryProducts.PaperProof.norm_jumpSegment_le {A B : 𝕄} {M s : ℝ}
    (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) (hs : s ∈ J) : ‖jumpSegment A B s‖ ≤ M := by sorry
