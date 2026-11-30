-- Prove2me | Theorems.hex_22.hex_c0.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_PhiL_C_mul
-- name    : Formalism.L2.Geo.WeylPolynomialAlgebra.PhiL_C_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:13:17.237353+00:00
-- url     : https://prove2.me/theorems/22c00bab-1936-4c97-b68c-3475f1094e75
-- title:
--   Weyl Polynomial Algebra: Phi L C mul
-- statement:
--   The Weyl Polynomial Algebra construction uses the Phi L C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/WeylPolynomialAlgebra.lean#L356-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/WeylPolynomialAlgebra.lean#L356-L357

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

theorem Formalism.L2.Geo.WeylPolynomialAlgebra.PhiL_C_mul (j n : ℕ) (a : ℝ) (g : Pol Ψ N) : PhiL j n (C a * g) = a * PhiL j n g := by sorry
