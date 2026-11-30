-- Prove2me | Theorems.hex_0e.hex_5f.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_apolL_C_mul
-- name    : Formalism.L2.Geo.WeylPolynomialAlgebra.apolL_C_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:08:10.771599+00:00
-- url     : https://prove2.me/theorems/0e5f67d9-43f4-5ab5-8f64-3af76f0afcfa
-- title:
--   Weyl Polynomial Algebra: apol L C mul
-- statement:
--   The Weyl Polynomial Algebra construction uses the apol L C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/WeylPolynomialAlgebra.lean#L359-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/WeylPolynomialAlgebra.lean#L359-L361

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

theorem Formalism.L2.Geo.WeylPolynomialAlgebra.apolL_C_mul {σ : Type*} (P : MvPolynomial σ ℝ) (a : ℝ) (g : MvPolynomial σ ℝ) :
    apolL P (C a * g) = a * apolL P g := by sorry
