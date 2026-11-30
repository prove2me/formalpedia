-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosD_kosD_00156c6db2a0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:29:58.441041+00:00
-- url     : https://prove2.me/submissions/e2eb30fb-c0d6-4424-80ce-1feb7153fd93

import Mathlib
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
import Theorems.hex_12.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosExt_of_card_5ad46d83e60e
import Theorems.hex_25.hex_60.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosD_apply_bd25c3afba9c
import Theorems.hex_75.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosSign_swap_666ff3196b39
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
set_option linter.unusedSectionVars false
open KoszulCech GenTwistGenerated
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
theorem _root_.solution {V : Ideal (MRingOver S ι)} {R : ℕ} (z : Fin R → KH.CechC S ι (MRingOver S ι ⧸ V) 0) (p n : ℕ)
    (φ : KosC S ι V R (p + 1 + 1) n) : kosD z p n (kosD z (p + 1) n φ) = 0 := by
  classical
  funext J I
  rw [kosD_apply]
  have hms : ∀ (r : LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V))
      (g : Fin R → LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V)),
      r * ∑ k, g k = ∑ k, r * g k :=
    fun r g => Finset.mul_sum Finset.univ g r
  have hm0 : ∀ (a b : LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V)), a * (b * 0) = 0 :=
    fun a b => (congrArg (fun y => a * y) (mul_zero b)).trans (mul_zero a)
  obtain ⟨G, hG⟩ : ∃ G : Fin R → Fin R → LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V), ∀ j j',
      G j j' = if j ∈ J.1 then 0 else if j' ∈ insert j J.1 then 0 else
        (kosSign J.1 j : LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V)) * (restrict0 (z j) I *
          ((kosSign (insert j J.1) j' : LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V)) *
            (restrict0 (z j') I * kosExt φ (insert j' (insert j J.1)) I))) := ⟨_, fun _ _ => rfl⟩
  have hA : ∀ j, (if j ∈ J.1 then 0 else
      (kosSign J.1 j : LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V)) *
        (restrict0 (z j) I * kosExt (kosD z (p + 1) n φ) (insert j J.1) I)) = ∑ j', G j j' := by
    intro j
    by_cases hj : j ∈ J.1
    · rw [if_pos hj]; exact (Finset.sum_eq_zero fun j' _ => (hG j j').trans (if_pos hj)).symm
    · rw [if_neg hj, kosExt_of_card _ (by rw [Finset.card_insert_of_notMem hj, J.2]), kosD_apply, hms, hms]
      refine Finset.sum_congr rfl fun j' _ => ?_
      dsimp only
      by_cases hj' : j' ∈ insert j J.1
      · rw [if_pos hj', hm0, hG, if_neg hj, if_pos hj']
      · rw [if_neg hj', hG, if_neg hj, if_neg hj']
  have hG0 : ∀ j j', (j ∈ J.1 ∨ j' ∈ J.1 ∨ j = j') → G j j' = 0 := by
    intro j j' h
    rw [hG]
    by_cases hj : j ∈ J.1
    · rw [if_pos hj]
    · rw [if_neg hj, if_pos]
      rcases h with h | h | h
      · exact absurd h hj
      · exact Finset.mem_insert_of_mem h
      · rw [h]; exact Finset.mem_insert_self _ _
  rw [Finset.sum_congr rfl fun j _ => hA j, ← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => x.swap) ?_ ?_ (fun x _ => Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (fun x _ => Prod.swap_swap x)
  · rintro ⟨j, j'⟩ _
    show G j j' + G j' j = 0
    by_cases h : j ∈ J.1 ∨ j' ∈ J.1 ∨ j = j'
    · rw [hG0 j j' h, hG0 j' j (by tauto)]
      exact add_zero 0
    · simp only [not_or] at h
      obtain ⟨hj, hj', hne⟩ := h
      replace hne : j ≠ j' := hne
      have hs := kosSign_swap hj hj' hne
      have hs' : ((kosSign J.1 j : ℤ) : LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V)) *
          (kosSign (insert j J.1) j' : LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V)) =
          -((kosSign J.1 j' : LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V)) *
            (kosSign (insert j' J.1) j : LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V))) := by
        have cast : ∀ {A : Type} [CommRing A] (a b c d : ℤ), a * b = -(c * d) →
            (a : A) * (b : A) = -((c : A) * (d : A)) := by
          intro A _ a b c d h; exact_mod_cast congrArg (fun x : ℤ => (x : A)) h
        exact cast (A := LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V)) _ _ _ _ hs
      rw [hG, hG, if_neg hj, if_neg hj', if_neg (by simp [Finset.mem_insert, hne.symm, hj']),
        if_neg (by simp [Finset.mem_insert, hne, hj]), Finset.insert_comm j j' J.1]
      linear_combination (restrict0 (z j) I * restrict0 (z j') I *
        kosExt φ (insert j' (insert j J.1)) I) * hs'
  · rintro ⟨j, j'⟩ _ hne heq
    apply hne
    have : j' = j := (Prod.ext_iff.mp heq).1
    exact hG0 j j' (Or.inr (Or.inr this.symm))
end GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
