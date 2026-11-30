-- Prove2me | solution 1 for PositivityTheory.Xgn.CharZeroFreeModule.rho_semisimple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:15:30.467714+00:00
-- url     : https://prove2.me/submissions/ab51b287-467f-41a6-bb1a-7ed71169d96e

import Mathlib
import Definitions.hex_30.hex_34.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharZeroFreeModule
import Theorems.hex_b0.hex_0f.Thm_PositivityTheory_Xgn_CharZeroFreeModule_aeval_rho

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.CharZeroFreeModule
open Polynomial
namespace PositivityTheory.Xgn.CharZeroFreeModule
theorem _root_.solution {E : Type} [Field E] [NumberField E] {k W : Type} [Field k] [CharZero k]
    [AddCommGroup W] [Module k W] (ρ : 𝓞 E →+* Module.End k W) (a : 𝓞 E) :
    (ρ a).IsSemisimple := by
  have hi : IsIntegral ℤ a := Algebra.IsIntegral.isIntegral a
  have h1 : minpoly ℚ (algebraMap (𝓞 E) E a) = (minpoly ℤ a).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions ℚ E hi
  have h2 : ((minpoly ℤ a).map (algebraMap ℤ ℚ)).Separable := by
    rw [← h1]
    exact (minpoly.irreducible (Algebra.IsIntegral.isIntegral _)).separable
  have h3 : ((minpoly ℤ a).map (Int.castRingHom k)).Separable := by
    have := h2.map (f := algebraMap ℚ k)
    rw [Polynomial.map_map] at this
    rwa [RingHom.eq_intCast' ((algebraMap ℚ k).comp (algebraMap ℤ ℚ))] at this
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero h3.squarefree ?_
  rw [aeval_rho, minpoly.aeval, map_zero]
end PositivityTheory.Xgn.CharZeroFreeModule
