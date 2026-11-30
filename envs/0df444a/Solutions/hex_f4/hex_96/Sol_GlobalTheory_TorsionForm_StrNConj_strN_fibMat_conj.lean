-- Prove2me | solution 1 for GlobalTheory.TorsionForm.StrNConj.strN_fibMat_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:06:58.011556+00:00
-- url     : https://prove2.me/submissions/fd4be9a5-6eee-4051-8858-93bb270e95f8

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_46.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariant
import Theorems.hex_4a.hex_92.Thm_GlobalTheory_TorsionForm_StrNConj_genProd_card
import Theorems.hex_e6.hex_3a.Thm_GlobalTheory_TorsionForm_StrNConj_join_injective
import Theorems.hex_77.hex_69.Thm_GlobalTheory_TorsionForm_StrNConj_card_join_empty
import Theorems.hex_ba.hex_e9.Thm_GlobalTheory_TorsionForm_StrNConj_extMap_single
import Theorems.hex_9e.hex_2b.Thm_GlobalTheory_TorsionForm_StrNConj_extMap_fibMat_join
import Theorems.hex_47.hex_c1.Thm_GlobalTheory_TorsionForm_StrNConj_clm_apply_fib
import Theorems.hex_03.hex_03.Thm_GlobalTheory_ExtFunctor_extMap_single
import Theorems.hex_4c.hex_1f.Thm_GlobalTheory_ExtFunctor_key
import Theorems.hex_d5.hex_8c.Thm_GlobalTheory_T_extMap_comp_extMap
import Theorems.hex_2b.hex_1d.Thm_GlobalTheory_TorsionForm_fibMat_mul
import Theorems.hex_02.hex_46.Thm_GlobalTheory_TorsionForm_fibMat_one
import Theorems.hex_1a.hex_24.Thm_P2M_GlobalTheory_T_extMap_one__ebe829cfde28


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.StrNConj
namespace GlobalTheory.TorsionForm.StrNConj
theorem _root_.solution {n g : ℕ} (a a' : Matrix (Fin g) (Fin g) ℂ) (h : a' * a = 1)
    (K : Ext (n + n + g) →L[ℂ] Ext (n + n + g)) :
    strN (m := n + n) (extMap (fibMat n a) ∘L K ∘L extMap (fibMat n a')) = strN (m := n + n) K := by
  have haa : a * a' = 1 := mul_eq_one_comm.mp h
  have hid : extMap (fibMat n a') ∘L extMap (fibMat n a) = ContinuousLinearMap.id ℂ (Ext (n + n + g)) := by
    rw [GlobalTheory.T.extMap_comp_extMap, fibMat_mul, haa, fibMat_one, GlobalTheory.T.extMap_one']
  have orth : ∀ J J' : Finset (Fin g), ∑ I, genProd (fibMat n a) (join ∅ J') (join ∅ I) *
      genProd (fibMat n a') (join ∅ I) (join ∅ J) = if J' = J then 1 else 0 := by
    intro J J'
    have h1 := congrArg (fun f : Ext (n + n + g) →L[ℂ] Ext (n + n + g) =>
      f (Pi.single (join ∅ J') 1) (join ∅ J)) hid
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    rw [extMap_fibMat_join, extMap_single] at h1
    rw [h1, Pi.single_apply]
    by_cases hJ : J' = J
    · subst hJ; simp
    · rw [if_neg hJ, if_neg]
      intro he
      have := join_injective (m := n + n) (g := g) (a₁ := (∅, J)) (a₂ := (∅, J')) he
      exact hJ (Prod.ext_iff.mp this).2.symm
  have hcard : ∀ I J : Finset (Fin g), genProd (fibMat n a') (join ∅ I) (join ∅ J) ≠ 0 →
      J.card = I.card := by
    intro I J hne
    have := genProd_card _ _ _ hne
    rwa [card_join_empty, card_join_empty] at this
  funext S
  simp only [strN, ContinuousLinearMap.comp_apply]
  simp_rw [extMap_fibMat_join a, extMap_single, clm_apply_fib a']
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, J']; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  have key : ∀ J' I : Finset (Fin g),
      (-1) ^ I.card * (I.card : ℂ) * (genProd (fibMat n a') (join ∅ I) (join ∅ J) *
        K (Pi.single (join ∅ J) 1) (join S J') * genProd (fibMat n a) (join ∅ J') (join ∅ I)) =
      ((-1) ^ J.card * (J.card : ℂ) * K (Pi.single (join ∅ J) 1) (join S J')) *
        (genProd (fibMat n a) (join ∅ J') (join ∅ I) * genProd (fibMat n a') (join ∅ I) (join ∅ J)) := by
    intro J' I
    by_cases hc : genProd (fibMat n a') (join ∅ I) (join ∅ J) = 0
    · simp [hc]
    · rw [hcard I J hc]; ring
  simp_rw [key, ← Finset.mul_sum, orth]
  simp
end GlobalTheory.TorsionForm.StrNConj
