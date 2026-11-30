-- Prove2me | Theorems.hex_2f.hex_f1.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_linRoot_eW
-- name    : Formalism.L2.Geo.WeylPolynomialAlgebra.linRoot_eW
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:08:46.108102+00:00
-- url     : https://prove2.me/theorems/2ff1ac52-febc-5136-8af1-a5806b379b23
-- title:
--   Weyl Polynomial Algebra: lin Root e W
-- statement:
--   The Weyl Polynomial Algebra construction uses the lin Root e W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/WeylPolynomialAlgebra.lean#L225-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/WeylPolynomialAlgebra.lean#L225-L231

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

theorem Formalism.L2.Geo.WeylPolynomialAlgebra.linRoot_eW (j : ℕ) : Formalism.DegreeFormula.linRoot (eW Ψ N j) = a0Mu (Ψ := Ψ) (N := N) j := by sorry
