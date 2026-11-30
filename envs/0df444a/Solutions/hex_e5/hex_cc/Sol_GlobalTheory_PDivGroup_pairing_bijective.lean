-- Prove2me | solution 1 for GlobalTheory.PDivGroup.pairing_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:16:35.049093+00:00
-- url     : https://prove2.me/submissions/bc3b3a00-86c3-4cde-8586-6cb39d95688b

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_14.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsCounitEqOneMulEqZeroOfIsNilpotent
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Theorems.hex_43.hex_8e.Thm_GlobalTheory_TateFree_bijective_of_mod
import Theorems.hex_b0.hex_74.Thm_GlobalTheory_PDivGroup_TateOver_conv_eq_one_iff
import Theorems.hex_3a.hex_f7.Thm_GlobalTheory_PDivGroup_muRoot_eq_one_iff
import Theorems.hex_8b.hex_2a.Thm_GlobalTheory_PDivGroup_finite_tate
import Theorems.hex_22.hex_6e.Thm_GlobalTheory_PDivGroup_finrank_tate
import Theorems.hex_b2.hex_eb.Thm_P2M_GlobalTheory_PDivGroup_conv_eq_one_of_forall_pairing__b1a5d38aac2b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv TateFree
variable {p : ℕ} {O : Type} [CommRing O] (G : PDivGroup p O)
variable (C : Type) [Field C] [Algebra O C] [IsIntegrallyClosedIn O C] [IsAlgClosed C]
  [CharZero C]
include C
variable [Fact p.Prime]
namespace GlobalTheory.PDivGroup
theorem _root_.solution : Function.Bijective (pairing G O) := by
  have := G.finite_tate C
  have := G.dual.finite_tate C
  have := (mu p O).finite_tate C
  refine bijective_of_mod _ ?_ fun t ⟨z, hz⟩ => ?_
  · rw [finrank_linearMap, G.finrank_tate C, G.dual.finrank_tate C, (mu p O).finrank_tate C,
      mul_one]
  · have h := (t.conv_eq_one_iff 1).1 <| G.conv_eq_one_of_forall_pairing' C t 1 fun χ =>
      (muRoot_eq_one_iff _ 1).2 ⟨z χ, by rw [pow_one, ← hz, LinearMap.smul_apply]⟩
    rwa [pow_one] at h
end GlobalTheory.PDivGroup
