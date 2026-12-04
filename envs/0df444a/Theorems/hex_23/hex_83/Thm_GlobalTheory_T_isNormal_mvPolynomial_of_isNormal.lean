-- Prove2me | Theorems.hex_23.hex_83.Thm_GlobalTheory_T_isNormal_mvPolynomial_of_isNormal
-- name    : GlobalTheory.T.isNormal_mvPolynomial_of_isNormal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:45:01.932184+00:00
-- url     : https://prove2.me/theorems/238371a0-3570-5d1d-8784-dd399e93bae7
-- title:
--   T: is Normal mv Polynomial of is Normal
-- statement:
--   The T construction uses the is Normal mv Polynomial of is Normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsNormalMvPolynomialOfIsNormalStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsNormalMvPolynomialOfIsNormalStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNormalMvPolynomialOfIsNormal
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_5e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNormalMvPolynomialOfIsNormalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isNormal_mvPolynomial_of_isNormal : ∀ (R : Type) [CommRing R] (r : ℕ), ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme (Sp R) → ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme (Sp (MvPolynomial (Fin r) R)) := by sorry
