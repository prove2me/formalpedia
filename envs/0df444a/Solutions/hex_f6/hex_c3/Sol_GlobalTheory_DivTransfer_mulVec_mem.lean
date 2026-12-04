-- Prove2me | solution 1 for GlobalTheory.DivTransfer.mulVec_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:24:47.807484+00:00
-- url     : https://prove2.me/submissions/7e0bac03-4a98-4dc7-93d5-ff892d750dd7

import Mathlib
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_af.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigenSysOfHeckeLin
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivAtSelfDualLatticeIffHasElementaryDivisors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DivTransfer
open scoped Matrix
open Formalism.UG
variable {K : Type} [Field K] {n : ℕ} {O : Subring K}
namespace GlobalTheory.DivTransfer
theorem _root_.solution {A : Matrix (Fin n) (Fin n) K} (hA : ∀ i j, A i j ∈ O) {z : Fin n → K} (hz : ∀ i, z i ∈ O) (i : Fin n) :
    (A *ᵥ z) i ∈ O :=
  Subring.sum_mem (t := Finset.univ) _ fun j _ => mul_mem (hA i j) (hz j)
end GlobalTheory.DivTransfer
