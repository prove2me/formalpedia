-- Prove2me | solution 1 for GlobalTheory.HenselSU.mul_entries_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:01:35.697291+00:00
-- url     : https://prove2.me/submissions/f067e084-299c-4358-a7d7-6f7f5cd381de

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
theorem _root_.solution {J K : Ideal R} (A B : Matrix n n R)
    (hA : ∀ a b, A a b ∈ J) (hB : ∀ a b, B a b ∈ K) : ∀ a b, (A * B) a b ∈ J * K := fun a b => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (hA a k) (hB k b)
end GlobalTheory.HenselSU
