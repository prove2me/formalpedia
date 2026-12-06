-- Prove2me | solution 2 for GlobalTheory.SteepMult.TLie.tAct_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:43:55.485869+00:00
-- url     : https://prove2.me/submissions/64033ae0-3f03-4946-885a-8007f0145d50

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionIsLieAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.TLie
variable {R S : ℕ}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.SteepMult.TLie
theorem _root_.solution (k : ℕ) (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (Z : Mat R S) :
    tAct k actW Z = ptOp k (actW Z) + ∑ i, factorOp k i Z := rfl
end GlobalTheory.SteepMult.TLie
