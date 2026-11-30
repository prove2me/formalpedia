-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_res_agree_344678ca2e18
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:44:02.441392+00:00
-- url     : https://prove2.me/submissions/3317dda2-5668-43bd-92b1-14257f0cc83a

import Mathlib
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_12.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenSESStep
import Definitions.hex_27.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenAgree
import Theorems.hex_1d.hex_11.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_res_eq_of_pair_7c4cd7a96d68
import Theorems.hex_27.hex_79.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_cellRes_comp_ab5be039d9c8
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
theorem _root_.solution {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] (z : KH.CechC S ι M 0)
    (hz : KH.cechD S ι M 0 z = 0) (c c' : ∀ k, ι k) (U : ∀ k, Finset (ι k)) (hc : ∀ k, c k ∈ U k)
    (hc' : ∀ k, c' k ∈ U k) :
    KH.cellRes S M (chart c).1 U (z (chart c)) = KH.cellRes S M (chart c').1 U (z (chart c')) := by
  classical
  suffices H : ∀ s : Finset K, ∀ c : ∀ k, ι k, (∀ k, c k ∈ U k) → (∀ l ∉ s, c l = c' l) →
      KH.cellRes S M (chart c).1 U (z (chart c)) = KH.cellRes S M (chart c').1 U (z (chart c')) from
    H Finset.univ c hc fun l hl => (hl (Finset.mem_univ l)).elim
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro c _ h
    have e : c = c' := funext fun l => h l (Finset.notMem_empty l)
    subst e
    rfl
  | insert k s _ ih =>
    intro c hcU h
    have hc₂U : ∀ l, Function.update c k (c' k) l ∈ U l := by
      intro l
      by_cases hl : l = k
      · subst hl
        rw [Function.update_self]
        exact hc' l
      · rw [Function.update_of_ne hl]
        exact hcU l
    have hrest : ∀ l ∉ s, Function.update c k (c' k) l = c' l := by
      intro l hl
      by_cases hlk : l = k
      · subst hlk
        rw [Function.update_self]
      · rw [Function.update_of_ne hlk]
        exact h l (by simp [hlk, hl])
    rw [← ih _ hc₂U hrest]
    by_cases hj : c' k = c k
    · have e : Function.update c k (c' k) = c := by rw [hj, Function.update_eq_self]
      rw [e]
    · have hPU : ∀ l, (pairCell c k (c' k) hj).1 l ⊆ U l := by
        intro l
        by_cases hl : l = k
        · subst hl
          simp only [pairCell, Function.update_self]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hcU _
          · exact hc' _
        · simp only [pairCell, Function.update_of_ne hl]
          intro x hx
          rw [Finset.mem_singleton.mp hx]
          exact hcU l
      have h₁ : ∀ l, (chart c).1 l ⊆ (pairCell c k (c' k) hj).1 l := by
        intro l
        by_cases hl : l = k
        · subst hl
          simp [chart, pairCell]
        · simp [chart, pairCell, Function.update_of_ne hl]
      have h₂ : ∀ l, (chart (Function.update c k (c' k))).1 l ⊆ (pairCell c k (c' k) hj).1 l := by
        intro l
        by_cases hl : l = k
        · subst hl
          simp [chart, pairCell]
        · simp [chart, pairCell, Function.update_of_ne hl]
      rw [← cellRes_comp h₁ hPU, ← cellRes_comp h₂ hPU, res_eq_of_pair c k (c' k) hj z hz]
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
