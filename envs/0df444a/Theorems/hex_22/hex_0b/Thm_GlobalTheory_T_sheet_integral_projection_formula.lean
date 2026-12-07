-- Prove2me | Theorems.hex_22.hex_0b.Thm_GlobalTheory_T_sheet_integral_projection_formula
-- name    : GlobalTheory.T.sheet_integral_projection_formula
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:15:48.382494+00:00
-- url     : https://prove2.me/theorems/220b6c22-c91a-5b62-b3d9-5bfd6d34b200
-- title:
--   T: sheet integral projection formula
-- statement:
--   The T construction uses the sheet integral projection formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SheetIntegralProjectionFormulaStatement.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SheetIntegralProjectionFormulaStatement.lean#L13-L25

import Mathlib
import Definitions.hex_15.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheetIntegralProjectionFormula
import Definitions.hex_53.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatiosEqOfSameOrbit
import Definitions.hex_31.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheetIntegralProjectionFormulaStatement
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.Points GlobalTheory.ChartGlue
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open ReciprocityTheory.ChartRestriction.G.Geo (mcPts IsMultiHomog SameOrbit segre fibre IsGoodProj IsSheet HermLine IsSmoothHerm sheetDensity maDensity ptsIntegral ptsIntegralAt pot)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (IsRatSectionOn logNormRat)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sheet_integral_projection_formula : ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (X : Scheme.{0}) [IsIntegral X] (i : X ⟶ MP ℤ m n) [IsClosedImmersion i] (D : ℕ)
    (Ψ : GlobalTheory.CompanionTheory.MixZ.ArchEq.LinProj n D) (N : Pol n),
    ReciprocityTheory.ChartRestriction.G.Geo.IsArithVar (ptIdeal (i (genericPoint X))) (D + 1) → IsGoodProj (ptIdeal (i (genericPoint X))) Ψ →
    ∀ {ι : Type} (e : ι → OpenPartialHomeomorph (GlobalTheory.CxPts (i ≫ mpStr ℤ m n) σ₀) (Fin D → ℂ))
      (Γ : ι → (Fin D → ℂ) → (Σ k, Bk n k) → ℂ) (S : ι → Set (GlobalTheory.CxPts (i ≫ mpStr ℤ m n) σ₀)),
      (∀ l, GlobalTheory.CompanionTheory.MixZ.ArchEq.IsPiece i Ψ N (e l) (Γ l)) → (∀ l, S l ⊆ (e l).source) →
      Pairwise (Function.onFun Disjoint S) → ∀ v : Fin D → ℂ,
      (∀ z ∈ mcPts (ptIdeal (i (genericPoint X))), Ψ (segre z) = Fin.cons 1 v →
        ∃ y, GlobalTheory.CompanionTheory.MixZ.ArchEq.Over i y z ∧ y ∈ ⋃ l, S l) →
      ∀ (h : (((k : Fin (m + 1)) → Bk n k) → ℂ) → ℝ) (T : ι → ℝ),
      (∀ l, v ∈ (e l) '' S l → h (segre (Γ l v)) = T l) →
      ∑ᶠ w ∈ fibre (ptIdeal (i (genericPoint X))) Ψ v, h w = ∑' l, ((e l) '' S l).indicator (fun _ => T l) v := by sorry
