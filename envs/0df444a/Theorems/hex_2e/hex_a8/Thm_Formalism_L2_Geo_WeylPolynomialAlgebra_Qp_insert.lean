-- Prove2me | Theorems.hex_2e.hex_a8.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_Qp_insert
-- name    : Formalism.L2.Geo.WeylPolynomialAlgebra.Qp_insert
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:08:46.874693+00:00
-- url     : https://prove2.me/theorems/2ea83702-e580-525c-a2fb-60b999a481cd
-- title:
--   Weyl Polynomial Algebra: Qp insert
-- statement:
--   The Weyl Polynomial Algebra construction uses the Qp insert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/WeylPolynomialAlgebra.lean#L19-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/WeylPolynomialAlgebra.lean#L19-L51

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
variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]

theorem Formalism.L2.Geo.WeylPolynomialAlgebra.Qp_insert (ℓ : ι → R) (a : ι) (s : Finset ι) (ha : a ∉ s) (k : ℕ) :
    Qp ℓ (insert a s) k = ∑ m ∈ range k, (k.choose (m + 1) : R) * ℓ a ^ (m + 1) * Qp ℓ s (k - 1 - m) := by sorry
