-- Prove2me | Theorems.hex_13.hex_59.Thm_GlobalTheory_CompanionTheory_MixZ_Orbit_exists_ne_zero_of_isUnder
-- name    : GlobalTheory.CompanionTheory.MixZ.Orbit.exists_ne_zero_of_isUnder
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:39:47.673787+00:00
-- url     : https://prove2.me/theorems/1359cdcd-7238-543e-87a9-f0258ec7221a
-- title:
--   Orbit: exists ne zero of is Under
-- statement:
--   The Orbit construction uses the exists ne zero of is Under property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PointsEqIffSameTorusOrbit.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PointsEqIffSameTorusOrbit.lean#L24-L26

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_24.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueComplexPointUnder
import Definitions.hex_8b.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnderOfSameOrbit
import Definitions.hex_11.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointsEqIffSameTorusOrbit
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
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open ReciprocityTheory.ChartRestriction.G.Geo (mcPts IsMultiHomog SameOrbit)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.Orbit
variable {m : ℕ} {n : Fin (m + 1) → ℕ}

theorem GlobalTheory.CompanionTheory.MixZ.Orbit.exists_ne_zero_of_isUnder {w : GlobalTheory.CxPts (mpStr ℤ m n) σ₀} {z : (Σ k, Bk n k) → ℂ}
    (h : IsUnder w z) (k : Fin (m + 1)) : ∃ i, z ⟨k, i⟩ ≠ 0 := by sorry
