-- Prove2me | solution 1 for GlobalTheory.HenselSU.mul_entries_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:01:17.236914+00:00
-- url     : https://prove2.me/submissions/a5fb074b-dfe4-47d8-a04c-66c96267373d

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselLiftSpecialUnitaryMatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open GlobalTheory GlobalTheory.HenselSU
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.HenselSU
theorem _root_.solution {J : Ideal R} (A B : Matrix n n R)
    (hA : ∀ a b, A a b ∈ J) : ∀ a b, (A * B) a b ∈ J := fun a b => by
  rw [Matrix.mul_apply]; exact J.sum_mem fun k _ => J.mul_mem_right _ (hA a k)
end GlobalTheory.HenselSU
