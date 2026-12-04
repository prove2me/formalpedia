-- Prove2me | solution 1 for GlobalTheory.GammaAct.frob_symm_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:53:22.409696+00:00
-- url     : https://prove2.me/submissions/7fc7e65e-6425-49b5-9f3f-465a6f4e6c35

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_68.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLiftOfRingAutomorphismStatement
import Definitions.hex_a4.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTiltAutomorphismTransport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GammaAct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]
namespace GlobalTheory.GammaAct
theorem _root_.solution (G : PreTilt O p ≃+* PreTilt O p) (x : PreTilt O p) :
    G ((_root_.frobeniusEquiv (PreTilt O p) p).symm x) =
      (_root_.frobeniusEquiv (PreTilt O p) p).symm (G x) := by
  apply (_root_.frobeniusEquiv (PreTilt O p) p).injective
  rw [RingEquiv.apply_symm_apply, frobeniusEquiv_apply, frobenius_def, ← map_pow,
    ← frobenius_def, ← frobeniusEquiv_apply, RingEquiv.apply_symm_apply]
end GlobalTheory.GammaAct
