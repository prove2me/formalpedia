-- Prove2me | solution 1 for GlobalTheory.DualParts.card_le_of_injective_chars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:49.944387+00:00
-- url     : https://prove2.me/submissions/41a055a1-44a7-4932-a591-6ee6aef08926

import Mathlib
import Definitions.hex_33.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjDualPartsKilledOfPerfectPairing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DualParts
namespace GlobalTheory.DualParts
theorem _root_.solution (G H : Type) [CommGroup G] [Finite G] (U : Type) [CommRing U]
    [IsDomain U] (f : H → (G →* Uˣ)) (hf : Function.Injective f) :
    Finite H ∧ Nat.card H ≤ Nat.card G := by
  classical
  haveI := Fintype.ofFinite G
  let g : H → (G →* U) := fun h => (Units.coeHom U).comp (f h)
  have hg : Function.Injective g := by
    intro a b hab
    apply hf
    refine MonoidHom.ext fun x => Units.ext ?_
    have := congrArg (fun χ : G →* U => χ x) hab
    simpa [g] using this
  have hli : LinearIndependent U (fun h => (g h : G → U)) :=
    (linearIndependent_monoidHom G U).comp g hg
  haveI : Finite H := hli.finite
  haveI := Fintype.ofFinite H
  refine ⟨inferInstance, ?_⟩
  have := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at this
  simpa [Nat.card_eq_fintype_card] using this
end GlobalTheory.DualParts
