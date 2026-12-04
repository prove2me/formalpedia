-- Prove2me | Theorems.hex_00.hex_77.Thm_GlobalTheory_CompanionTheory_ChernPoly_inter_add_nsmul_polynomial
-- name    : GlobalTheory.CompanionTheory.ChernPoly.inter_add_nsmul_polynomial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:54:15.909038+00:00
-- url     : https://prove2.me/theorems/007729e5-ccfa-57c9-881f-9fbfbdaa15b6
-- title:
--   Chern Poly: inter add nsmul polynomial
-- statement:
--   The Chern Poly construction uses the inter add nsmul polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntersectionNumberPolynomial.lean#L12-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntersectionNumberPolynomial.lean#L12-L40

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_57.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntersectionNumberPolynomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.Published.ArDegreeModel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChernPoly

theorem GlobalTheory.CompanionTheory.ChernPoly.inter_add_nsmul_polynomial :
    ∀ (Y : Var ℂ) (Δ Δ₀ : Y.Dv), ∃ Q : Polynomial ℝ, ∀ m : ℕ,
      ((Y.inter fun _ => Δ + m • Δ₀ : ℤ) : ℝ) = Q.eval (m : ℝ) := by sorry
