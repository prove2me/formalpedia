-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_proof_5bb56f385632
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T04:53:35.388012+00:00
-- url     : https://prove2.me/submissions/4c5e04a8-5cae-480c-bcc8-fa0badc58258

import Mathlib
import Definitions.hex_ad.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagRatioTrdeg
import Definitions.hex_62.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotAlgIndep
import Definitions.hex_ca.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotIdentity
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Theorems.hex_9c.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_trdeg_adjoin_eq_8f9df9adb88f
import Theorems.hex_ad.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_ratio_indep_4448d2e91bb4
import Theorems.hex_c8.hex_70.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_pivot_indep_1a68c8fa3328
import Theorems.hex_07.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_flag_mem_058c69bf0c66
import Theorems.hex_6b.hex_95.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_card_pivotIdx_e9244e73c351
import Theorems.hex_57.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_pivotMinor_eq_flagMinor_63644bd2805c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
theorem _root_.solution : FlagRatioTrdeg.Statement := by
  intro F _ Ψ _ n
  classical
  have hy := pivot_indep F Ψ n
  let δ : PivotIdxLe Ψ n → PivotIdxLe Ψ n :=
    fun q => (q.1, ⟨q.2.1, ⟨Fin.castLE (Nat.sub_le n 1) q.2.1, by simp⟩⟩)
  have hz := ratio_indep F hy δ (fun q => rfl)
  let incl : PivotIdx Ψ n → PivotIdxLe Ψ n := fun q => (q.1, ⟨q.2.1, ⟨q.2.2.1, q.2.2.2.le⟩⟩)
  have hincl : Function.Injective incl := by
    rintro ⟨τ, a, b, hb⟩ ⟨τ', a', b', hb'⟩ h
    simp only [incl, Prod.mk.injEq, Sigma.mk.inj_iff] at h
    obtain ⟨h0, h1, h2⟩ := h
    subst h0 h1
    simp only [heq_eq_eq, Subtype.mk.injEq] at h2
    subst h2
    rfl
  have hrat : (fun q : PivotIdxLe Ψ n => if δ q = q then pivotMinor (genMatFr F Ψ n q.1) q.2.1 q.2.2.1 else
      pivotMinor (genMatFr F Ψ n q.1) q.2.1 q.2.2.1 / pivotMinor (genMatFr F Ψ n (δ q).1) (δ q).2.1 (δ q).2.2.1) ∘
        incl = pivotRatio F Ψ n := by
    funext q
    have hne : δ (incl q) ≠ incl q := by
      intro h
      have := congrArg (fun r : PivotIdxLe Ψ n => ((r.2.2.1 : Fin n) : ℕ)) h
      simp only [δ, incl, Fin.val_castLE] at this
      have := q.2.2.2
      omega
    simp only [Function.comp_apply, hne, if_false]
    rfl
  have hpr : AlgebraicIndependent F (pivotRatio F Ψ n) := hrat ▸ hz.comp incl hincl
  have hL : ∀ (τ : Ψ) (a : Fin (n - 1)), leadMinor (genMatFr F Ψ n τ) a ≠ 0 := fun τ a =>
    hy.ne_zero (τ, ⟨a, ⟨Fin.castLE (Nat.sub_le n 1) a, by simp⟩⟩)
  have hadj : IntermediateField.adjoin F (Set.range (flagMinorRatio F Ψ n)) =
      IntermediateField.adjoin F (Set.range (pivotRatio F Ψ n)) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨⟨τ, j, S⟩, rfl⟩
      refine flag_mem F (genMatFr F Ψ n τ) _ (hL τ) (fun a b hab => ?_) j S
      exact IntermediateField.subset_adjoin F _ ⟨(τ, ⟨a, ⟨b, hab⟩⟩), rfl⟩
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨⟨τ, a, b, hab⟩, rfl⟩
      refine IntermediateField.subset_adjoin F _
        ⟨(τ, ⟨a, ⟨Finset.univ.image (pivotCols a b), card_image_pivotCols a b hab.le⟩⟩), ?_⟩
      simp only [flagMinorRatio, pivotRatio]
      rw [pivotMinor_eq_flagMinor _ a b hab.le]
  rw [hadj, trdeg_adjoin_eq hpr, Cardinal.mk_fintype, card_pivotIdx]
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
