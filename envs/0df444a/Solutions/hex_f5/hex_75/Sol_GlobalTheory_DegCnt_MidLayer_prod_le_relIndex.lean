-- Prove2me | solution 1 for GlobalTheory.DegCnt.MidLayer.prod_le_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:31:41.184776+00:00
-- url     : https://prove2.me/submissions/a54c5b77-d54e-4e75-a593-3672fe5a8525

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_b9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolEqInfMulSupAndMono
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormTerminalDeterminantStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_62.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnramStatement
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
import Definitions.hex_3c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeMiddleLayerEichlerLe
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.MidLayer
namespace GlobalTheory.DegCnt.MidLayer
theorem _root_.solution {V W ι : Type} [AddCommGroup V] [AddCommGroup W] [LinearOrder ι]
    (f : ι → V →+ W) (P Q : ι → AddSubgroup W) (S : Finset ι) :
    ∀ A B : AddSubgroup V, B.relIndex A ≠ 0 →
      (∀ a ∈ S, ∀ y ∈ P a, ∃ x ∈ A, f a x = y ∧ ∀ b ∈ S, a < b → f b x = 0) →
      (∀ a ∈ S, ∀ x ∈ B, (∀ b ∈ S, a < b → f b x = 0) → f a x ∈ Q a) →
      (∀ a ∈ S, (Q a).relIndex (P a) ≠ 0) ∧ ∏ a ∈ S, (Q a).relIndex (P a) ≤ B.relIndex A := by
  classical
  induction S using Finset.induction_on_max with
  | empty =>
    intro A B hBA _ _
    exact ⟨by simp, by simpa using Nat.one_le_iff_ne_zero.2 hBA⟩
  | insert m S hlt ih =>
    intro A B hBA h1 h2
    have hm : m ∉ S := fun h => lt_irrefl m (hlt m h)
    have hDA : B ⊓ A ≤ A := inf_le_right
    have hsplit : B.relIndex A = B.relIndex (A ⊓ (f m).ker) *
        ((B ⊓ A).map (f m)).relIndex (A.map (f m)) := by
      have hDE : B ⊓ A ≤ (B ⊓ A) ⊔ (A ⊓ (f m).ker) := le_sup_left
      have hEA : (B ⊓ A) ⊔ (A ⊓ (f m).ker) ≤ A := sup_le inf_le_right inf_le_left
      rw [← AddSubgroup.inf_relIndex_right B A, ← AddSubgroup.relIndex_mul_relIndex _ _ _ hDE hEA]
      congr 1
      · rw [AddSubgroup.relIndex_sup_left, ← AddSubgroup.inf_relIndex_right (B ⊓ A) (A ⊓ (f m).ker),
          ← AddSubgroup.inf_relIndex_right B (A ⊓ (f m).ker)]
        congr 1
        ext x
        simp only [AddSubgroup.mem_inf]
        tauto
      · rw [← AddSubgroup.relIndex_comap, AddSubgroup.comap_map_eq,
          ← AddSubgroup.inf_relIndex_right (B ⊓ A ⊔ (f m).ker) A, sup_inf_assoc_of_le _ hDA,
          inf_comm (f m).ker A]
    have hBk : (B ⊓ (f m).ker).relIndex (A ⊓ (f m).ker) = B.relIndex (A ⊓ (f m).ker) := by
      rw [← AddSubgroup.inf_relIndex_right (B ⊓ (f m).ker), ← AddSubgroup.inf_relIndex_right B]
      congr 1
      ext x
      simp only [AddSubgroup.mem_inf]
      tauto
    have hX : B.relIndex (A ⊓ (f m).ker) ≠ 0 := fun h0 => hBA (by rw [hsplit, h0, zero_mul])
    have hY : ((B ⊓ A).map (f m)).relIndex (A.map (f m)) ≠ 0 := fun h0 => hBA (by rw [hsplit, h0, mul_zero])
    have h1' : ∀ a ∈ S, ∀ y ∈ P a, ∃ x ∈ A ⊓ (f m).ker, f a x = y ∧ ∀ b ∈ S, a < b → f b x = 0 := by
      intro a ha y hy
      obtain ⟨x, hx, hfx, hb⟩ := h1 a (Finset.mem_insert_of_mem ha) y hy
      exact ⟨x, AddSubgroup.mem_inf.2 ⟨hx, (f m).mem_ker.2 (hb m (Finset.mem_insert_self m S) (hlt a ha))⟩,
        hfx, fun b hb' hab => hb b (Finset.mem_insert_of_mem hb') hab⟩
    have h2' : ∀ a ∈ S, ∀ x ∈ B ⊓ (f m).ker, (∀ b ∈ S, a < b → f b x = 0) → f a x ∈ Q a := by
      intro a ha x hx hb
      have hx' := AddSubgroup.mem_inf.1 hx
      refine h2 a (Finset.mem_insert_of_mem ha) x hx'.1 fun b hb' hab => ?_
      rcases Finset.mem_insert.1 hb' with rfl | hb''
      · exact (f b).mem_ker.1 hx'.2
      · exact hb b hb'' hab
    obtain ⟨hne', hprod'⟩ := ih (A ⊓ (f m).ker) (B ⊓ (f m).ker) (by rw [hBk]; exact hX) h1' h2'
    have hPm : P m ≤ A.map (f m) := by
      intro y hy
      obtain ⟨x, hx, hfx, _⟩ := h1 m (Finset.mem_insert_self m S) y hy
      exact ⟨x, hx, hfx⟩
    have hQm : (B ⊓ A).map (f m) ≤ Q m := by
      rintro _ ⟨x, hx, rfl⟩
      refine h2 m (Finset.mem_insert_self m S) x (AddSubgroup.mem_inf.1 hx).1 fun b hb hmb => ?_
      rcases Finset.mem_insert.1 hb with rfl | hb''
      · exact absurd hmb (lt_irrefl _)
      · exact absurd (hlt b hb'') (lt_asymm hmb)
    have hQA : (Q m).relIndex (A.map (f m)) ≠ 0 := fun h0 =>
      hY (AddSubgroup.relIndex_eq_zero_of_le_left hQm h0)
    have hlev : (Q m).relIndex (P m) ≤ ((B ⊓ A).map (f m)).relIndex (A.map (f m)) :=
      (AddSubgroup.relIndex_le_of_le_right hPm hQA).trans (AddSubgroup.relIndex_le_of_le_left hQm hY)
    have hneM : (Q m).relIndex (P m) ≠ 0 := fun h0 =>
      hQA (AddSubgroup.relIndex_eq_zero_of_le_right hPm h0)
    refine ⟨fun a ha => ?_, ?_⟩
    · rcases Finset.mem_insert.1 ha with rfl | ha'
      · exact hneM
      · exact hne' a ha'
    · rw [Finset.prod_insert hm, hsplit, ← hBk, mul_comm]
      exact Nat.mul_le_mul hprod' hlev
end GlobalTheory.DegCnt.MidLayer
