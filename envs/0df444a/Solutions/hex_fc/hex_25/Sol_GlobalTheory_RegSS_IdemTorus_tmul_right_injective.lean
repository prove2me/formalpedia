-- Prove2me | solution 1 for GlobalTheory.RegSS.IdemTorus.tmul_right_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:04:32.623612+00:00
-- url     : https://prove2.me/submissions/e69fbd14-a5c3-4ea2-bc1b-c1d0001eead6

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitSubtorusOfIdempotentFamily
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.IdemTorus
variable {F E : Type} [Field F] [CommRing E] [Algebra F E] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.RegSS.IdemTorus
theorem _root_.solution {e : E} (he : e ≠ 0) (R : Type) [CommRing R] [Algebra F R] :
    Function.Injective (fun x : R => e ⊗ₜ[F] x) := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one F he
  intro x y h
  have := congrArg (fun z => TensorProduct.lid F R (LinearMap.rTensor R φ z)) h
  simpa [hφ] using this
end GlobalTheory.RegSS.IdemTorus
