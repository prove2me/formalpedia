-- Prove2me | Theorems.hex_01.hex_18.Thm_UnitaryProducts_PaperProof_unified_affine_variation_of_derivWithin
-- name    : UnitaryProducts.PaperProof.unified_affine_variation_of_derivWithin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:15:07.555595+00:00
-- url     : https://prove2.me/theorems/01180b55-49c9-5d56-93eb-fd79192c2d78
-- title:
--   Paper Proof: unified affine variation of deriv Within
-- statement:
--   Interface for Lemma A.3 written using canonical within derivatives.
--   The two affine derivatives are identified by
--   uniqueness on the closed parameter interval.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedJumpsSupport.lean#L233-L255
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedJumpsSupport.lean#L233-L255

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

theorem UnitaryProducts.PaperProof.unified_affine_variation_of_derivWithin [NeZero d] {A B Da Db : 𝕄}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hAw : ∀ p q, |hA.eigenvalues p - hA.eigenvalues q| ≤ w)
    (hBw : ∀ p q, |hB.eigenvalues p - hB.eigenvalues q| ≤ w)
    (hpoint : ∀ s ∈ J,
      ‖derivWithin (fun t ↦ frameOp (jumpSegment A B t) (jumpSegment Da Db t)) J s‖ ≤
        frameBound w * ‖derivWithin (jumpSegment Da Db) J s‖ + 2 * frameLip w *
          ‖derivWithin (jumpSegment A B) J s‖ * ‖jumpSegment Da Db s‖) :
    ‖frameOp B Db - frameOp A Da‖ ≤
      frameBound w * ‖Db - Da‖ + 2 * frameLip w * ‖B - A‖ * max ‖Da‖ ‖Db‖ := by sorry
