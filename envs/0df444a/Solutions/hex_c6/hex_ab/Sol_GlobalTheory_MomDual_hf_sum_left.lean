-- Prove2me | solution 1 for GlobalTheory.MomDual.hf_sum_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:14:18.363338+00:00
-- url     : https://prove2.me/submissions/f7ec36f4-aae8-4ba3-9fb8-8230076c3fce

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_41.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDualBasisOfUnimodularLatticeAtPrime
import Theorems.hex_72.hex_57.Thm_GlobalTheory_MomDual_hf_add_left
import Theorems.hex_06.hex_87.Thm_GlobalTheory_MomDual_hf_smul_left
import Theorems.hex_a9.hex_d9.Thm_GlobalTheory_MomDual_hf_zero_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomN Formalism.L2.Ker.JMB
open scoped ComplexConjugate ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.MomDual
variable {g : ℕ}
namespace GlobalTheory.MomDual
theorem _root_.solution (Hm : Matrix (Fin g) (Fin g) ℂ) {ι : Type*} (t : Finset ι) (c : ι → ℂ) (v : ι → Fin g → ℂ)
    (w : Fin g → ℂ) : hf Hm (∑ k ∈ t, c k • v k) w = ∑ k ∈ t, c k * hf Hm (v k) w := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [hf_zero_left]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hf_add_left, hf_smul_left, ih]
end GlobalTheory.MomDual
