-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.theorem_S_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:27:09.560969+00:00
-- url     : https://prove2.me/submissions/dd67102e-98d0-4322-87ab-c03e21d0e9ea

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters
import Theorems.hex_4a.hex_78.Thm_Formalism_MainNotions_BridgeLemma_theorem_S_of_numerical_inequalities
import Theorems.hex_49.hex_21.Thm_Formalism_MainNotions_BridgeLemma_assembly_numerics_of_large
import Theorems.hex_cd.hex_a5.Thm_Formalism_MainNotions_BridgeLemma_ev_L
import Theorems.hex_29.hex_9c.Thm_Formalism_MainNotions_BridgeLemma_ev_k
import Theorems.hex_fa.hex_9b.Thm_Formalism_MainNotions_BridgeLemma_ev_rpow
import Theorems.hex_cc.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_ownEv_intro
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryVolumeMass NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (gc : AdmissibleBoundsFromSource.GivC) (ca : AdmissibleBoundsFromSource.AdmC) (hCl : 2 < sCl Fm) : AdmissibleBoundsFromSource.PeriodFamilyStatement Fm gc ca := by
  intro _ hOk hG hA
  obtain ⟨⟨x1, A1⟩, ⟨x2, A2⟩, ⟨x3, A3⟩, ⟨x4, A4⟩, ⟨x5, A5⟩, ⟨x6, A6⟩, ⟨x7, A7⟩, ⟨x8, A8⟩, ⟨x9, A9⟩,
    ⟨⟨x11a, EigenbasisExists⟩, ⟨x11b, FunctionalCalculusLaws⟩, ⟨x11c, EigenspacesOrthogonalAlt⟩⟩, A12, ⟨x13, A13⟩, ⟨x14, A14⟩, ⟨x15, A15⟩⟩ := hA
  have o4 : 0 < ca.cL := hOk.2.2.2.1
  have o5 : 0 < ca.cN := hOk.2.2.2.2.1
  have oc5 : 0 < ca.c5 := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨y0, _, hy0⟩ := ev_rpow oc5 ca.CA'
  obtain ⟨z1, _, Z1⟩ := ev_k Fm (max (max (2 * (1030 * ca.CA + 3)) 3000)
    (max y0 (max (Real.exp (1 / ca.cL)) (Real.exp (1 / ca.cN)))))
  obtain ⟨z2, _, Z2⟩ := ev_L Fm (13 + 8 * ca.CA + 8 * ca.Ce)
  refine ownEv_intro Fm (max (max (max (max x1 x2) (max x3 x4)) (max (max x5 x6) (max x7 x8)))
    (max (max (max x9 x11a) (max x11b x11c)) (max (max x13 x14) (max x15 (max z1 z2))))) (fun x hx hx1 i hH => ?_)
  have le1 : x1 ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)
  have le2 : x2 ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)
  have le3 : x3 ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)
  have le4 : x4 ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)
  have le5 : x5 ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) (le_max_left _ _)
  have le6 : x6 ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) (le_max_left _ _)
  have le7 : x7 ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_left _ _)
  have le8 : x8 ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_left _ _)
  have le9 : x9 ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)
  have le11a : x11a ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)
  have le11b : x11b ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_right _ _)
  have le11c : x11c ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_right _ _)
  have le13 : x13 ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)
  have le14 : x14 ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)
  have le15 : x15 ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have lez : max z1 z2 ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have lez1 : z1 ≤ x := le_trans (le_max_left _ _) lez
  have lez2 : z2 ≤ x := le_trans (le_max_right _ _) lez
  have hGam : AdmissibleBoundsFromSource.GamDef (Fm.D x i) (Fm.L x i) ca.CE ca.CN := by
    unfold AdmissibleBoundsFromSource.GamDef; rw [Fm.CGam_eq]; exact hG
  have hC' : 1 ≤ sC' Fm := by
    have h1 : 8 * (Fm.L x i).CGam ≤ sC' Fm := hH.2.1.1
    have h2 : 0 ≤ ca.CE := hOk.2.2.2.2.2.2.1
    have h3 : ca.CE ≤ max ca.CE ca.CN := le_max_left _ _
    unfold AdmissibleBoundsFromSource.GamDef at hGam
    linarith
  have hk := Z1 x lez1 i
  have hkpos : (0 : ℝ) < ((Fm.D x i).R.k : ℝ) := by
    have : (3000 : ℝ) ≤ ((Fm.D x i).R.k : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
    linarith
  have hlog : ∀ c : ℝ, 0 < c → Real.exp (1 / c) ≤ ((Fm.D x i).R.k : ℝ) → 1 ≤ c * Real.log ((Fm.D x i).R.k : ℝ) := by
    intro c hc h
    have := (Real.le_log_iff_exp_le hkpos).2 h
    calc (1 : ℝ) = c * (1 / c) := by field_simp
      _ ≤ c * Real.log ((Fm.D x i).R.k : ℝ) := mul_le_mul_of_nonneg_left this hc.le
  have hN : AdmissibleConstantInequalities (Fm.D x i) (Fm.L x i) ca :=
    assembly_numerics_of_large (Fm.D x i) (Fm.L x i) gc.C0 (sC' Fm) (sCl Fm) gc.Cg gc.cb gc.Cu gc.cT gc.CT ca hOk hCl hGam hH
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk)
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk)
      (hy0 _ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk))
      (hlog _ o4 (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hk))
      (hlog _ o5 (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hk))
      (by
        have h1 := Z2 x lez2 i
        have h2 := Real.add_one_le_exp (Fm.L x i).sc.L
        have h3 : (Fm.L x i).sc.b = Real.exp (Fm.L x i).sc.L := rfl
        linarith)
  exact theorem_S_of_numerical_inequalities (Fm.D x i) (Fm.L x i) gc.C0 (sC' Fm) (sCl Fm) gc.Cg gc.cb gc.Cu gc.cT gc.CT ca hOk hC' hCl hH
    ⟨A1 x le1 i, A2 x le2 i, A3 x le3 i, A4 x le4 i, A5 x le5 i, A6 x le6 i, A7 x le7 i, A8 x le8 i, A9 x le9 i,
      ⟨EigenbasisExists x le11a i, FunctionalCalculusLaws x le11b i, EigenspacesOrthogonalAlt x le11c i⟩, A12, A13 x le13 i, A14 x le14 i, A15 x le15 i⟩ hN
end Formalism.MainNotions.BridgeLemma
