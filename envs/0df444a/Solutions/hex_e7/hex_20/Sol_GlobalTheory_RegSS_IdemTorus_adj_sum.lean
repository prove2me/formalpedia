-- Prove2me | solution 1 for GlobalTheory.RegSS.IdemTorus.adj_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:05:20.819932+00:00
-- url     : https://prove2.me/submissions/b6f62cc0-fec1-46aa-9f4f-b6e9c21d632b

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
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {ι : Type} [Fintype ι]
  [DecidableEq ι]
namespace GlobalTheory.RegSS.IdemTorus
theorem _root_.solution (σ : A →+* A) (J : Matrix n n A) (M : ι → Matrix n n A) :
    adj σ J (∑ k, M k) = ∑ k, adj σ J (M k) := by
  have : cT σ (∑ k, M k) = ∑ k, cT σ (M k) := by
    ext i j; simp [cT, Matrix.sum_apply, map_sum]
  simp only [adj, this, Finset.mul_sum, Finset.sum_mul]
end GlobalTheory.RegSS.IdemTorus
