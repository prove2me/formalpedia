-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cechD_zero_apply_31505a48f917
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:20:40.393914+00:00
-- url     : https://prove2.me/submissions/56d5c177-4da7-489d-bb66-b43d7a6fc12c

import Mathlib
import Definitions.hex_e9.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAmpleOfGenTwist
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V : Ideal (MRingOver S ι)}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
theorem _root_.solution {M : Type*} [AddCommGroup M] [Module (MRingOver S ι) M] (I : KH.Cell K ι 1) :
    ∃ J₁ J₂ : KH.Cell K ι 0, (∀ k, J₁.1 k ⊆ I.1 k) ∧ (∀ k, J₂.1 k ⊆ I.1 k) ∧ ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ f : KH.CechC S ι M 0, KH.cechD S ι M 0 f I =
        σ • (KH.cellRes S M J₁.1 I.1 (f J₁) - KH.cellRes S M J₂.1 I.1 (f J₂)) := by
  classical
  have hne : ∀ k, (I.1 k).Nonempty := I.2.1
  have hsum : ∑ k, ((I.1 k).card - 1) = 1 := I.2.2

  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun k => (I.1 k).card - 1) (by rw [hsum]; exact one_ne_zero)
  have hle : ∀ k, (I.1 k).card - 1 ≤ 1 := fun k =>
    (Finset.single_le_sum (f := fun k => (I.1 k).card - 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)).trans hsum.le
  have hpos : ∀ k, 1 ≤ (I.1 k).card := fun k => Finset.card_pos.mpr (hne k)
  have hcard₀ : (I.1 k₀).card = 2 := by have := hle k₀; have := hpos k₀; omega
  have hother : ∀ l, l ≠ k₀ → (I.1 l).card = 1 := by
    intro l hl
    have h2 := Finset.sum_le_sum_of_subset (f := fun k => (I.1 k).card - 1) (Finset.subset_univ {l, k₀})
    rw [Finset.sum_pair hl] at h2
    have h3 := h2.trans hsum.le
    have := hpos l
    omega
  obtain ⟨x, y, hxy, hI⟩ := Finset.card_eq_two.mp hcard₀

  have hface : ∀ i ∈ I.1 k₀, (∀ l, (Function.update I.1 k₀ ((I.1 k₀).erase i) l).Nonempty) ∧
      ∑ l, ((Function.update I.1 k₀ ((I.1 k₀).erase i) l).card - 1) = 0 := by
    intro i hi
    have hc : ((I.1 k₀).erase i).card = 1 := by rw [Finset.card_erase_of_mem hi, hcard₀]
    refine ⟨fun l => ?_, Finset.sum_eq_zero fun l _ => ?_⟩
    · by_cases hl : l = k₀
      · subst hl; rw [Function.update_self]; exact Finset.card_pos.mp (by omega)
      · rw [Function.update_of_ne hl]; exact hne l
    · by_cases hl : l = k₀
      · subst hl; rw [Function.update_self, hc]; rfl
      · rw [Function.update_of_ne hl, hother l hl]; rfl
  have hx : x ∈ I.1 k₀ := by rw [hI]; simp
  have hy : y ∈ I.1 k₀ := by rw [hI]; simp
  have hsub : ∀ i, ∀ l, Function.update I.1 k₀ ((I.1 k₀).erase i) l ⊆ I.1 l := by
    intro i l
    by_cases hl : l = k₀
    · subst hl; rw [Function.update_self]; exact Finset.erase_subset _ _
    · rw [Function.update_of_ne hl]
  have hsign : KH.faceSign I.1 k₀ y = -KH.faceSign I.1 k₀ x := by
    unfold KH.faceSign
    rcases lt_or_gt_of_ne hxy with h | h
    · have e₁ : ((I.1 k₀).filter (· < x)).card = 0 := by
        rw [hI]; simp [Finset.filter_insert, Finset.filter_singleton, h.not_gt]
      have e₂ : ((I.1 k₀).filter (· < y)).card = 1 := by
        rw [hI]; simp [Finset.filter_insert, Finset.filter_singleton, h]
      rw [e₁, e₂, add_comm 1, pow_succ, zero_add]; ring
    · have e₁ : ((I.1 k₀).filter (· < x)).card = 1 := by
        rw [hI]; simp [Finset.filter_insert, Finset.filter_singleton, h]
      have e₂ : ((I.1 k₀).filter (· < y)).card = 0 := by
        rw [hI]; simp [Finset.filter_insert, Finset.filter_singleton, h.not_gt]
      rw [e₁, e₂, add_comm 1, pow_succ, zero_add]; ring
  refine ⟨⟨_, hface x hx⟩, ⟨_, hface y hy⟩, hsub x, hsub y, KH.faceSign I.1 k₀ x,
    by unfold KH.faceSign; exact neg_one_pow_eq_or ℤ _, fun f => ?_⟩
  change (∑ k : K, ∑ i ∈ I.1 k, _ :
    KH.CechC S ι M 0 →ₗ[MRingOver S ι] LocalizedModule (KH.cellMon S I.1) M) f = _
  rw [Finset.sum_eq_single k₀, Finset.sum_eq_add_of_mem x y hx hy hxy, dif_pos (hface x hx),
    dif_pos (hface y hy)]
  · rw [hsign, LinearMap.add_apply]
    change KH.faceSign I.1 k₀ x • (KH.cellRes S M _ I.1 (f _)) +
      (-KH.faceSign I.1 k₀ x) • (KH.cellRes S M _ I.1 (f _)) = _
    rw [neg_smul, ← sub_eq_add_neg]
    exact (zsmul_sub _ _ _).symm
  · intro i hi hne'
    have : i = x ∨ i = y := by rw [hI] at hi; simpa using hi
    tauto
  · intro l _ hl
    refine Finset.sum_eq_zero fun i hi => dif_neg fun h => ?_
    have := (h.1 l)
    rw [Function.update_self, ← Finset.card_pos, Finset.card_erase_of_mem hi, hother l hl] at this
    omega
  · intro h; exact absurd (Finset.mem_univ k₀) h
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
