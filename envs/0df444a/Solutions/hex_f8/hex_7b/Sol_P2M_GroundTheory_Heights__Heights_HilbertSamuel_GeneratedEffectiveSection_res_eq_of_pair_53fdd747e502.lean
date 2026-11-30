-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_res_eq_of_pair_53fdd747e502
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:19:04.304265+00:00
-- url     : https://prove2.me/submissions/fee36492-2be2-477c-9797-e94aca505860

import Mathlib
import Definitions.hex_71.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedEffectiveSection
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_0c.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabDivCycle
import Definitions.hex_96.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_DivCycleEqZeroOfFormNotMem
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_d9.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedEffectiveSection
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedEffectiveSection
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V : Ideal (MRingOver F ι)}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedEffectiveSection
theorem _root_.solution {M : Type*} [AddCommGroup M] [Module (MRingOver F ι) M] (c : ∀ k, ι k) (k : K)
    (j : ι k) (hj : j ≠ c k) (f : KH.CechC F ι M 0) (hf : KH.cechD F ι M 0 f = 0) :
    KH.cellRes F M (chart c).1 (pairCell c k j hj).1 (f (chart c)) =
      KH.cellRes F M (chart (Function.update c k j)).1 (pairCell c k j hj).1
        (f (chart (Function.update c k j))) := by
  classical
  have h := congrFun hf (pairCell c k j hj)
  have hIk : (pairCell c k j hj).1 k = {c k, j} := by simp [pairCell]
  have hIl : ∀ l, l ≠ k → (pairCell c k j hj).1 l = {c l} := fun l hl => by
    simp [pairCell, Function.update_of_ne hl]
  generalize pairCell c k j hj = I at h hIk hIl ⊢
  have hne : ∀ l, (I.1 l).Nonempty := I.2.1
  have hxy : c k ≠ j := hj.symm
  have hx : c k ∈ I.1 k := by rw [hIk]; simp
  have hy : j ∈ I.1 k := by rw [hIk]; simp
  have hcard₀ : (I.1 k).card = 2 := by rw [hIk]; exact Finset.card_pair hxy
  have hother : ∀ l, l ≠ k → (I.1 l).card = 1 := fun l hl => by rw [hIl l hl]; rfl
  have hface : ∀ i ∈ I.1 k, (∀ l, (Function.update I.1 k ((I.1 k).erase i) l).Nonempty) ∧
      ∑ l, ((Function.update I.1 k ((I.1 k).erase i) l).card - 1) = 0 := by
    intro i hi
    have hc : ((I.1 k).erase i).card = 1 := by rw [Finset.card_erase_of_mem hi, hcard₀]
    refine ⟨fun l => ?_, Finset.sum_eq_zero fun l _ => ?_⟩
    · by_cases hl : l = k
      · subst hl; rw [Function.update_self]; exact Finset.card_pos.mp (by omega)
      · rw [Function.update_of_ne hl]; exact hne l
    · by_cases hl : l = k
      · subst hl; rw [Function.update_self, hc]; rfl
      · rw [Function.update_of_ne hl, hother l hl]; rfl
  have hsign : KH.faceSign I.1 k j = -KH.faceSign I.1 k (c k) := by
    unfold KH.faceSign
    rcases lt_or_gt_of_ne hxy with h' | h'
    · have e₁ : ((I.1 k).filter (· < c k)).card = 0 := by
        rw [hIk]; simp [Finset.filter_insert, Finset.filter_singleton, h'.not_gt]
      have e₂ : ((I.1 k).filter (· < j)).card = 1 := by
        rw [hIk]; simp [Finset.filter_insert, Finset.filter_singleton, h']
      rw [e₁, e₂, add_comm 1, pow_succ, zero_add]; ring
    · have e₁ : ((I.1 k).filter (· < c k)).card = 1 := by
        rw [hIk]; simp [Finset.filter_insert, Finset.filter_singleton, h']
      have e₂ : ((I.1 k).filter (· < j)).card = 0 := by
        rw [hIk]; simp [Finset.filter_insert, Finset.filter_singleton, h'.not_gt]
      rw [e₁, e₂, add_comm 1, pow_succ, zero_add]; ring
  have key : ∀ (c₀ : ∀ k, ι k) (a : ∀ l, Finset (ι l)) (p : (∀ l, (a l).Nonempty) ∧ ∑ l, ((a l).card - 1) = 0),
      a = (chart c₀).1 →
      KH.cellRes F M a I.1 (f ⟨a, p⟩) = KH.cellRes F M (chart c₀).1 I.1 (f (chart c₀)) := by
    rintro c₀ a p rfl
    rfl
  have f₁ : Function.update I.1 k ((I.1 k).erase (c k)) = (chart (Function.update c k j)).1 := by
    funext l
    by_cases hl : l = k
    · subst hl
      rw [Function.update_self, hIk]
      simp [chart, hxy]
    · rw [Function.update_of_ne hl, hIl l hl]
      simp [chart, Function.update_of_ne hl]
  have f₂ : Function.update I.1 k ((I.1 k).erase j) = (chart c).1 := by
    funext l
    by_cases hl : l = k
    · subst hl
      rw [Function.update_self, hIk]
      ext x
      simp only [chart, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact h2
        · exact absurd h2 h1
      · rintro rfl
        exact ⟨hxy, Or.inl rfl⟩
    · rw [Function.update_of_ne hl, hIl l hl]
      rfl
  change (∑ l : K, ∑ i ∈ I.1 l, _ :
    KH.CechC F ι M 0 →ₗ[MRingOver F ι] LocalizedModule (KH.cellMon F I.1) M) f = 0 at h
  rw [Finset.sum_eq_single k, Finset.sum_eq_add_of_mem (c k) j hx hy hxy, dif_pos (hface (c k) hx),
    dif_pos (hface j hy)] at h
  · rw [hsign, LinearMap.add_apply] at h
    change KH.faceSign I.1 k (c k) • (KH.cellRes F M _ I.1 (f _)) +
      (-KH.faceSign I.1 k (c k)) • (KH.cellRes F M _ I.1 (f _)) = 0 at h
    rw [key _ _ _ f₁, key _ _ _ f₂, neg_smul, ← sub_eq_add_neg] at h
    have h' := sub_eq_zero.mp h
    have hs2 : KH.faceSign I.1 k (c k) * KH.faceSign I.1 k (c k) = 1 := by
      unfold KH.faceSign
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have h'' := congrArg (fun x => KH.faceSign I.1 k (c k) • x) h'
    simp only [smul_smul, hs2, one_smul] at h''
    exact h''.symm
  · intro i hi _
    have : i = c k ∨ i = j := by rw [hIk] at hi; simpa using hi
    tauto
  · intro l _ hl
    refine Finset.sum_eq_zero fun i hi => dif_neg fun h' => ?_
    have := h'.1 l
    rw [Function.update_self, ← Finset.card_pos, Finset.card_erase_of_mem hi, hother l hl] at this
    omega
  · intro h'
    exact absurd (Finset.mem_univ k) h'
end GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedEffectiveSection
