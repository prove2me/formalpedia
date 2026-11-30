-- Prove2me | Theorems.hex_39.hex_a2.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_fib_eq
-- name    : Formalism.L2.Geo.WeylPolynomialAlgebra.fib_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:08:29.25178+00:00
-- url     : https://prove2.me/theorems/39a244e3-d61d-55a1-953b-4a32505080a5
-- title:
--   Weyl Polynomial Algebra: fib eq
-- statement:
--   The Weyl Polynomial Algebra construction uses the fib eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/WeylPolynomialAlgebra.lean#L188-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/WeylPolynomialAlgebra.lean#L188-L213

import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_BlockVandermondeForms
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_ca.hex_fb.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_WeylPolynomialAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MvPolynomial
open Formalism Formalism.L2 Formalism.L2.Geo
open Formalism.L2.Geo.WeylPolynomialAlgebra
open Formalism.ShimuraLimitIdentity (Pol)
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem Formalism.L2.Geo.WeylPolynomialAlgebra.fib_eq (j : ℕ) :
    fibreVandermondeProduct (Ψ := Ψ) (N := N) j 1 = ∏ t ∈ idxS Ψ N j, ell t := by sorry
