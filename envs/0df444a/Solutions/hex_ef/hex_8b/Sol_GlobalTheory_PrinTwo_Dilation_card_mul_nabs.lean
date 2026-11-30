-- Prove2me | solution 1 for GlobalTheory.PrinTwo.Dilation.card_mul_nabs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:07:12.848524+00:00
-- url     : https://prove2.me/submissions/e6dc69ae-33fd-45f7-b8c9-f8d820d5c9c6

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_f2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpan
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_PrinTwo_Dilation_isOpen_ball
import Theorems.hex_60.hex_07.Thm_GlobalTheory_PrinTwo_Dilation_isCompact_ball
import Theorems.hex_75.hex_34.Thm_GlobalTheory_PrinTwo_Dilation_mem_ball_self
import Theorems.hex_4e.hex_5c.Thm_GlobalTheory_PrinTwo_Dilation_ball_eq_preimage
import Theorems.hex_85.hex_9f.Thm_GlobalTheory_PrinTwo_Dilation_pairwiseDisjoint_of_cover
import Theorems.hex_01.hex_97.Thm_GlobalTheory_PrinTwo_Dilation_smul_ball_zero
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_PrinTwo_bchar_one
import Theorems.hex_20.hex_34.Thm_GlobalTheory_PrinTwo_coordL_apply
import Theorems.hex_a8.hex_07.Thm_GlobalTheory_PrinTwo_evL_apply
import Theorems.hex_0a.hex_ac.Thm_GlobalTheory_PrinTwo_val_bor
import Theorems.hex_80.hex_73.Thm_GlobalTheory_PrinTwo_val_nL
import Theorems.hex_60.hex_9b.Thm_GlobalTheory_PrinTwo_val_nU
import Theorems.hex_56.hex_f5.Thm_GlobalTheory_PrinTwo_val_tD
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_PrinTwo_val_wE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrinTwo.bchar_one
attribute [local simp] GlobalTheory.PrinTwo.coordL_apply
attribute [local simp] GlobalTheory.PrinTwo.evL_apply
attribute [local simp] GlobalTheory.PrinTwo.val_bor
attribute [local simp] GlobalTheory.PrinTwo.val_nL
attribute [local simp] GlobalTheory.PrinTwo.val_nU
attribute [local simp] GlobalTheory.PrinTwo.val_tD
attribute [local simp] GlobalTheory.PrinTwo.val_wE



set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Dilation
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo.Dilation
theorem _root_.solution {b t : kˣ} {Q : Finset (Set k)}
    (hQ : ∀ B ∈ Q, ∃ c ∈ ball (0 : k) t, B = ball c (b * t)) (hU : ball (0 : k) t = ⋃ B ∈ Q, B) :
    (Q.card : ℝ) * nabs k b = 1 := by
  borelize k
  let K : TopologicalSpace.PositiveCompacts k := ⟨⟨ball (0 : k) t, isCompact_ball 0 t⟩, by
    rw [show interior ((⟨ball (0 : k) t, isCompact_ball 0 t⟩ : TopologicalSpace.Compacts k).carrier) =
      ball (0 : k) t from (isOpen_ball 0 t).interior_eq]
    exact ⟨0, mem_ball_self 0 t⟩⟩
  set μ := Measure.addHaarMeasure K
  have h1 : μ (ball (0 : k) t) = 1 := Measure.addHaarMeasure_self
  have hd := distribHaarChar_mul μ b (ball (0 : k) t)
  rw [h1, mul_one, smul_ball_zero] at hd
  have hQ' : ∀ B ∈ Q, ∃ c : k, B = ball c (b * t) := fun B hB => by
    obtain ⟨c, -, h⟩ := hQ B hB; exact ⟨c, h⟩
  have hsum : μ (ball (0 : k) t) = Q.card * μ (ball (0 : k) (b * t)) := by
    rw [hU, show (⋃ B ∈ Q, B) = ⋃ B ∈ Q, id B from rfl,
      measure_biUnion_finset (pairwiseDisjoint_of_cover hQ') fun B hB => by
        obtain ⟨c, rfl⟩ := hQ' B hB; exact (isOpen_ball _ _).measurableSet]
    rw [Finset.sum_congr rfl (g := fun _ => μ (ball (0 : k) (b * t))) fun B hB => by
      obtain ⟨c, rfl⟩ := hQ' B hB
      rw [id, ball_eq_preimage c, measure_preimage_add], Finset.sum_const, nsmul_eq_mul]
  have e : ((Q.card : NNReal) * distribHaarChar k b : NNReal) = 1 := by
    apply ENNReal.coe_injective
    push_cast
    rw [hd, ← hsum, h1]
  have := congrArg (fun x : NNReal => (x : ℝ)) e
  push_cast at this
  simpa [nabs] using this
end GlobalTheory.PrinTwo.Dilation
