-- Prove2me | Theorems.hex_15.hex_1a.Thm_GlobalTheory_isNormalScheme_sp_mvPolynomial
-- name    : GlobalTheory.isNormalScheme_sp_mvPolynomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:22:32.617276+00:00
-- url     : https://prove2.me/theorems/151a50d7-f967-55a4-93cb-57934d99cd05
-- title:
--   Global Theory: is Normal Scheme sp mv Polynomial
-- statement:
--   The Global Theory construction uses the is Normal Scheme sp mv Polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsNormalMvPolynomialOfIsNormal.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsNormalMvPolynomialOfIsNormal.lean#L9-L19

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_a3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNormalMvPolynomialOfIsNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory

theorem GlobalTheory.isNormalScheme_sp_mvPolynomial :
    ∀ (R : Type) [CommRing R] (r : ℕ), ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme (Sp R) →
      ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme (Sp (MvPolynomial (Fin r) R)) := by sorry
