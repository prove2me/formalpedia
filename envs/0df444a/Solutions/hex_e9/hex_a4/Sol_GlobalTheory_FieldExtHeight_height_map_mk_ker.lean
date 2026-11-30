-- Prove2me | solution 1 for GlobalTheory.FieldExtHeight.height_map_mk_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:42:22.678472+00:00
-- url     : https://prove2.me/submissions/fe967fe1-6814-44ad-9353-e8adc92f0b27

import Mathlib
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_40.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightMaximalLePrimeAddDim
import Definitions.hex_08.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightEqOfMemMinimalPrimesMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FieldExtHeight
open ReciprocityTheory.CA TensorProduct
namespace GlobalTheory.FieldExtHeight
theorem _root_.solution {R A : Type*} [CommRing R] [CommRing A] (π : R →+* A)
    (hπ : Function.Surjective π) (q : Ideal A) :
    ((q.comap π).map (Ideal.Quotient.mk (RingHom.ker π))).height = q.height := by
  let e := RingHom.quotientKerEquivOfSurjective hπ
  have h : (q.comap π).map (Ideal.Quotient.mk (RingHom.ker π)) = q.comap e := by
    have h1 : q.comap π = (q.comap e).comap (Ideal.Quotient.mk (RingHom.ker π)) := by
      ext x; rfl
    rw [h1, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  rw [h, RingEquiv.height_comap]
end GlobalTheory.FieldExtHeight
