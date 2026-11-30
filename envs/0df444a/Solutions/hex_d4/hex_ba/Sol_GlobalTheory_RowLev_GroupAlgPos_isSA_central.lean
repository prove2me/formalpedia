-- Prove2me | solution 1 for GlobalTheory.RowLev.GroupAlgPos.isSA_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T05:43:16.353573+00:00
-- url     : https://prove2.me/submissions/7712ac5d-89e7-4c15-9df3-33f9618e516e

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_6a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfAdjointIdempotentPosType
import Theorems.hex_9c.hex_3c.Thm_GlobalTheory_RowLev_GroupAlgPos_adj_mul
import Theorems.hex_97.hex_3c.Thm_GlobalTheory_RowLev_GroupAlgPos_adj_adj
import Theorems.hex_f9.hex_81.Thm_GlobalTheory_RowLev_GroupAlgPos_adj_sub
import Theorems.hex_76.hex_ab.Thm_GlobalTheory_RowLev_GroupAlgPos_isSA_iff
import Theorems.hex_d8.hex_da.Thm_GlobalTheory_RowLev_GroupAlgPos_eq_zero_of_coeff_mul_adj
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
open GlobalTheory GlobalTheory.RowLev GlobalTheory.RowLev.GroupAlgPos
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
variable {Q : Type} [Group Q]
namespace GlobalTheory.RowLev.GroupAlgPos
theorem _root_.solution [Finite Q] (z : MonoidAlgebra ℂ Q) (hz : z * z = z) (hc : ∀ a, z * a = a * z) : IsSA z := by
  have hs : adj z * adj z = adj z := by rw [← adj_mul, hz]
  have h0 : z - z * adj z = 0 := by
    apply eq_zero_of_coeff_mul_adj
    rw [adj_sub, adj_mul, adj_adj]
    have e1 : z * adj z * adj z = z * adj z := by rw [mul_assoc, hs]
    have e2 : z * (z * adj z) = z * adj z := by rw [← mul_assoc, hz]
    have e3 : z * adj z * (z * adj z) = z * adj z := by
      rw [mul_assoc, ← mul_assoc (adj z), ← hc (adj z), mul_assoc z (adj z), hs, e2]
    rw [sub_mul, mul_sub, mul_sub, e1, e2, e3]; simp
  have h1 : z = z * adj z := sub_eq_zero.1 h0
  rw [isSA_iff]
  conv_lhs => rw [h1, adj_mul, adj_adj]
  exact h1.symm
end GlobalTheory.RowLev.GroupAlgPos
