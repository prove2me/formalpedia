-- Prove2me | solution 2 for GlobalTheory.SquareLiftLemmas.liftSq_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:11:04.34148+00:00
-- url     : https://prove2.me/submissions/1ed6f069-6e7c-4224-aa21-d144efcdd62a

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_a4.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomJet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SquareLiftLemmas
open CategoryTheory GlobalTheory.AnPer GlobalTheory.AnPer.Charts
theorem solution {g : ℕ} {O C : Type} [CommRing O] [CommRing C] (ρ : O →+* C) (n : Fin g → C)
    (hn : ∀ a b, n a * n b = 0) (x : TrivSqZeroExt O (Fin g → O)) :
    liftSq ρ n hn x = ρ x.fst + ∑ a, ρ (x.snd a) * n a := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
