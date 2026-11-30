-- Prove2me | solution 1 for Formalism.L2.Th1.B.Half.points_integral_at_two_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:19:21.618145+00:00
-- url     : https://prove2.me/submissions/f958372c-0be5-4d40-9bbb-7e718f0a7869

import Mathlib
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_1c.hex_3b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftAnalyticW
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_74.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementJ
import Definitions.hex_01.hex_87.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_NormXLeOneOfNotInKernel
import Theorems.hex_dd.hex_32.Thm_Formalism_L2_Th1_B_Half_norm_x_le_one_of_not_in_kernel
import Theorems.hex_5e.hex_35.Thm_Formalism_ELL_formal_group_points_subgroup
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_75.hex_a3.Thm_Formalism_L2_Th1_E_ptWAdd
import Theorems.hex_3b.hex_5a.Thm_Formalism_L2_Th1_E_ptWZero
import Theorems.hex_ae.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qf21_degLE_sum__6ee0aca4d412
import Theorems.hex_3e.hex_6a.Thm_P2M_UpperTheory_Reformulated_B_Qf22_biHom_sum__dada144c4504
import Theorems.hex_86.hex_b0.Thm_P2M_UpperTheory_Reformulated_B_Qi22_homW_prod__0e07eaea3260
import Theorems.hex_35.hex_4e.Thm_P2M_UpperTheory_Reformulated_B_Qk29_wtGe_prod__77285e911b46


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Half
open Formalism.L2.Th1.F (MulStable IsKerReps)
open Formalism.L2.Th1.E (Unif ptW px IntCurve)
open Formalism.L2.Th1.C (wpShift HasSecondLogDeriv)
open Formalism.ELL (InFormalGroupPoints)
open Classical
namespace Formalism.L2.Th1.B.Half
theorem _root_.solution : PointsIntTwo := by
  intro l _ L ι W hU hW α α' t0 t' t'' hα hα' hinj ht0 h1 h2 h3 h4
  obtain ⟨a1, a2, a3, a4, a6, hΔ⟩ := hW
  have hsub := Formalism.ELL.formal_group_points_subgroup.{0} ℂ_[l] W ⟨a1, a2, a3, a4, a6⟩ hΔ
  have hadd := Formalism.L2.Th1.E.ptWAdd l L ι W hU
  have hzero := Formalism.L2.Th1.E.ptWZero l L ι W hU
  have hlat : ∀ t ∈ L.lattice, InFormalGroupPoints (ptW l L ι W t) := by
    intro t ht
    rw [(hzero t).2 ht]
    trivial
  have hA : ∀ s t, InFormalGroupPoints (ptW l L ι W s) → InFormalGroupPoints (ptW l L ι W t) → InFormalGroupPoints (ptW l L ι W (s + t)) := by
    intro s t hs ht
    rw [hadd]
    exact (hsub _ _ hs ht).1
  have hneg : ∀ t, ptW l L ι W (-t) = - ptW l L ι W t := by
    intro t
    apply eq_neg_of_add_eq_zero_left
    rw [← hadd, neg_add_cancel]
    exact (hzero 0).2 L.lattice.zero_mem
  have hN : ∀ t, InFormalGroupPoints (ptW l L ι W t) → InFormalGroupPoints (ptW l L ι W (-t)) := by
    intro t ht
    rw [hneg]
    exact (hsub _ _ ht ht).2
  have ht0' : ¬ InFormalGroupPoints (ptW l L ι W t0) := by
    intro H
    have e : t'' = α' * t0 + -(α' * t') + -(α' * t'' - t'') := by rw [ht0]; ring
    have : InFormalGroupPoints (ptW l L ι W t'') := by
      rw [e]
      exact hA _ _ (hA _ _ (hα' _ H) (hN _ (hlat _ h1))) (hN _ (hlat _ h2))
    exact h3 (hinj t'' this h4)
  refine ⟨norm_x_le_one_of_not_in_kernel _ ht0', ?_⟩
  intro Q hQ
  apply norm_x_le_one_of_not_in_kernel
  intro H
  apply ht0'
  have e : t0 = α * Q + -(α * Q - t0) := by ring
  rw [e]
  exact hA _ _ (hα _ H) (hN _ (hlat _ hQ))
end Formalism.L2.Th1.B.Half
