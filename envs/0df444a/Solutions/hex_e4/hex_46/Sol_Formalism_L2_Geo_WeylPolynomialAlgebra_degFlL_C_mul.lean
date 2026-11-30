-- Prove2me | solution 1 for Formalism.L2.Geo.WeylPolynomialAlgebra.degFlL_C_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:09:36.239565+00:00
-- url     : https://prove2.me/submissions/c538bdf8-64f7-4bbc-8c7b-5d660fc13db4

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
namespace Formalism.L2.Geo.WeylPolynomialAlgebra
theorem _root_.solution (a : ℝ) (P : Pol Ψ N) : degFlL Ψ N (C a * P) = a * degFlL Ψ N P := by
  rw [MvPolynomial.C_mul', map_smul, smul_eq_mul]
end Formalism.L2.Geo.WeylPolynomialAlgebra
