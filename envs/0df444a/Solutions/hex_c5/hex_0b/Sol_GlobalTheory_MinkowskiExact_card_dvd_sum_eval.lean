-- Prove2me | solution 1 for GlobalTheory.MinkowskiExact.card_dvd_sum_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:00:39.859804+00:00
-- url     : https://prove2.me/submissions/d389f723-2be2-4a0b-9d83-7dbdeba93c39

import Mathlib
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardFiniteSubgroupGLIntDvd
import Definitions.hex_10.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardDvdSumTracePow
import Theorems.hex_6b.hex_07.Thm_GlobalTheory_MinkowskiExact_card_dvd_sum_trace_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinkowskiExact
open Polynomial
namespace GlobalTheory.MinkowskiExact
theorem _root_.solution {H ι : Type} [Group H] [Fintype H] [Fintype ι] [DecidableEq ι]
    (ρ : H →* Matrix ι ι ℤ) (f : ℤ[X]) : (Fintype.card H : ℤ) ∣ ∑ g, f.eval (ρ g).trace := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add, Finset.sum_add_distrib]
    exact dvd_add hp hq
  | monomial j a =>
    simp only [eval_monomial, ← Finset.mul_sum]
    exact Dvd.dvd.mul_left (card_dvd_sum_trace_pow ρ j) a
end GlobalTheory.MinkowskiExact
