-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection.pj_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T20:38:14.196361+00:00
-- url     : https://prove2.me/submissions/250ed7da-ac4c-44ad-a161-18d2a6bed80d

import Definitions.hex_2b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDefs
import Definitions.hex_f9.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ProjectionMemPartialSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection
variable {O : Type} [CommRing O] {σ : Type}
variable {ι : Type} (π : σ → ι)
namespace Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection
theorem _root_.solution (j : ι) (q : MvPolynomial σ O →ₗ[O] MvPolynomial σ O) (m : σ →₀ ℕ) (c : O) :
    pj π j q (monomial m c) =
      c • (q (monomial (m.filter (fun v => π v = j)) 1) * monomial (m.filter (fun v => π v ≠ j)) 1) := by
  have e : monomial m c = c • (basisMonomials σ O m) := by
    rw [MvPolynomial.coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul, pj, Module.Basis.constr_basis]
end Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection
