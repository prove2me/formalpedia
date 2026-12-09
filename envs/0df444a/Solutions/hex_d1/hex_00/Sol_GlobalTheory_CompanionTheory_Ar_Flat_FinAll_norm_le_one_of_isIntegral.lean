-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FinAll.norm_le_one_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T18:42:41.743196+00:00
-- url     : https://prove2.me/submissions/e2d6404d-f50e-43fc-bcab-35b910f31593

import Mathlib
import Definitions.hex_c1.hex_77.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FinConstFor
import Definitions.hex_17.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperNormalCompactificationStatement
import Definitions.hex_ff.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HermitianSignatureBasisStatement
import Definitions.hex_f6.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLinePAdicBoundStatement
import Definitions.hex_13.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeValuationAgreeStatement
import Definitions.hex_b1.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLinePAdicFrameStatement
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteConstantAllHolds
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FinAll
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat.FinAll
theorem _root_.solution (p : Nat.Primes) (R : Type) [CommRing R] (κ : R →+* ℂ_[p]) (x : R)
    (hx : IsIntegral ℤ x) : ‖κ x‖ ≤ 1 := by
  have hy : IsIntegral ℤ (κ x) := by
    convert map_isIntegral_int κ hx using 1 <;> first | exact Subsingleton.elim _ _ | rfl
  have h1 : IsIntegral (NormedField.valuation (K := ℂ_[p])).integer (κ x) := hy.tower_top
  have h2 := (Valuation.integer.integers (NormedField.valuation (K := ℂ_[p]))).mem_of_integral h1
  have h3 : ‖κ x‖₊ ≤ 1 := h2
  exact_mod_cast h3
end GlobalTheory.CompanionTheory.Ar.Flat.FinAll
