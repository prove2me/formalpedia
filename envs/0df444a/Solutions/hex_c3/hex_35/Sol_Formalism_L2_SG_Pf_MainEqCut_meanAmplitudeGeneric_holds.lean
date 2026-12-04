-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MainEqCut.meanAmplitudeGeneric_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:17:56.681883+00:00
-- url     : https://prove2.me/submissions/0b48596d-d0bd-49f0-8f26-557e5250e7c3

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_e6.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentBlockMeasure
import Definitions.hex_4b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictK
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_b2.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfA
import Definitions.hex_70.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfB
import Definitions.hex_6b.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqCut
import Theorems.hex_8a.hex_2b.Thm_Formalism_L2_SG_Pf_MainEqCut_step1G
import Theorems.hex_92.hex_01.Thm_Formalism_L2_SG_Pf_MainEqCut_sum_prodG
import Theorems.hex_38.hex_0d.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_B_finish
import Theorems.hex_02.hex_d5.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_B_ngen_nonneg
import Theorems.hex_85.hex_53.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_B_two_le_H
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MainEqCut
open Finset
variable {Cl Nu : Type}
namespace Formalism.L2.SG.Pf.MainEqCut
theorem _root_.solution : MeanAmpGen := by
  intro Cl Nu L C1 C0 r hb hZ hM hU S
  have hH : ∀ p, 1 ≤ L.H p := hb.2.1
  have hV : 0 ≤ L.V0 := hb.2.2.2.2.2.1
  have hng : ∀ p, 0 ≤ L.ngen p := fun p => Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.B.ngen_nonneg L C0 r hb hM p
  have hY1 : ∀ p, (1 : ℝ) ≤ if p ∈ L.Om then 8 * L.H p ^ (C0 * (r + 1) ^ 2 + 2 * (2 * r + 2)) else 1 := by
    intro p
    split_ifs
    · have : 1 ≤ L.H p ^ (C0 * (r + 1) ^ 2 + 2 * (2 * r + 2)) := one_le_pow₀ (hH p)
      linarith
    · exact le_refl _
  have h3 : ∀ p, L.nn p ≤
      (if p ∈ L.Om then 8 * L.H p ^ (C0 * (r + 1) ^ 2 + 2 * (2 * r + 2)) else 1) * L.ngen p := by
    intro p
    split_ifs with hp
    · exact hM.2 p hp
    · rw [one_mul, hM.1 p hp]
  have hloc : ∀ p, ∑ d, L.wt p d * ‖L.aZ p d‖ ^ 2 ≤ (L.H p ^ (C1 * (r + 1) ^ 2) *
      (if p ∈ L.Om then 8 * L.H p ^ (C0 * (r + 1) ^ 2 + 2 * (2 * r + 2)) else 1)) * L.ngen p := by
    intro p
    refine (hZ p).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h3 p) (by have := hH p; positivity)
  have hprod : ∏ p, ∑ d, L.wt p d * ‖L.aZ p d‖ ^ 2 ≤ ∏ p, (L.H p ^ (C1 * (r + 1) ^ 2) *
      (if p ∈ L.Om then 8 * L.H p ^ (C0 * (r + 1) ^ 2 + 2 * (2 * r + 2)) else 1)) * L.ngen p :=
    Finset.prod_le_prod (fun p _ => Finset.sum_nonneg (fun d _ => mul_nonneg (hb.1 p d) (by positivity)))
      (fun p _ => hloc p)
  have hfin := Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.B.finish L (fun p => L.H p ^ (C1 * (r + 1) ^ 2))
    (fun p => if p ∈ L.Om then 8 * L.H p ^ (C0 * (r + 1) ^ 2 + 2 * (2 * r + 2)) else 1)
    (fun p => one_le_pow₀ (hH p)) hY1 (PN.e7 C1 C0 r) (by
      intro p
      show (if p ∈ L.Om then (4 : ℝ) else 1) * (L.H p ^ (C1 * (r + 1) ^ 2) *
        (if p ∈ L.Om then 8 * L.H p ^ (C0 * (r + 1) ^ 2 + 2 * (2 * r + 2)) else 1)) ≤
        L.H p ^ (C1 * (r + 1) ^ 2 + C0 * (r + 1) ^ 2 + 2 * (2 * r + 2) + 5)
      have e : L.H p ^ (C1 * (r + 1) ^ 2 + C0 * (r + 1) ^ 2 + 2 * (2 * r + 2) + 5) =
          L.H p ^ 5 * (L.H p ^ (C1 * (r + 1) ^ 2) * L.H p ^ (C0 * (r + 1) ^ 2 + 2 * (2 * r + 2))) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      have hA : 1 ≤ L.H p ^ (C1 * (r + 1) ^ 2) := one_le_pow₀ (hH p)
      have hB : 1 ≤ L.H p ^ (C0 * (r + 1) ^ 2 + 2 * (2 * r + 2)) := one_le_pow₀ (hH p)
      rw [e]
      split_ifs with hp
      · have h2 := Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.B.two_le_H L hb p hp
        have h32 : (32 : ℝ) ≤ L.H p ^ 5 := by
          calc (32 : ℝ) = 2 ^ 5 := by norm_num
            _ ≤ L.H p ^ 5 := pow_le_pow_left₀ (by norm_num) h2 5
        have hpos : 0 ≤ L.H p ^ (C1 * (r + 1) ^ 2) * L.H p ^ (C0 * (r + 1) ^ 2 + 2 * (2 * r + 2)) := by
          positivity
        calc 4 * (L.H p ^ (C1 * (r + 1) ^ 2) * (8 * L.H p ^ (C0 * (r + 1) ^ 2 + 2 * (2 * r + 2))))
            = 32 * (L.H p ^ (C1 * (r + 1) ^ 2) * L.H p ^ (C0 * (r + 1) ^ 2 + 2 * (2 * r + 2))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h32 hpos
      · have h5 : 1 ≤ L.H p ^ 5 := one_le_pow₀ (hH p)
        rw [one_mul, mul_one]
        nlinarith [mul_le_mul h5 hB zero_le_one (le_trans zero_le_one h5)])
  have h4 : (1 : ℝ) ≤ 4 ^ L.Om.card := one_le_pow₀ (by norm_num)
  have hXY : 0 ≤ ∏ p, L.H p ^ (C1 * (r + 1) ^ 2) *
      (if p ∈ L.Om then 8 * L.H p ^ (C0 * (r + 1) ^ 2 + 2 * (2 * r + 2)) else 1) :=
    Finset.prod_nonneg (fun p _ => mul_nonneg (by have := hH p; positivity) (le_trans zero_le_one (hY1 p)))
  have hfin' : ∏ p, L.H p ^ (C1 * (r + 1) ^ 2) *
      (if p ∈ L.Om then 8 * L.H p ^ (C0 * (r + 1) ^ 2 + 2 * (2 * r + 2)) else 1) ≤ L.Htot ^ PN.e7 C1 C0 r := by
    nlinarith
  have hngP : 0 ≤ ∏ p, L.ngen p := Finset.prod_nonneg (fun p _ => hng p)
  calc ∑ x ∈ S, weightedGenericAmplitudeSq L x.1 x.2 ≤ L.V0 * ∑ d, (∏ p, L.wt p (d p)) * ‖ampGen L d‖ ^ 2 := step1G L hU S
    _ = L.V0 * ∏ p, ∑ d, L.wt p d * ‖L.aZ p d‖ ^ 2 := by rw [sum_prodG]
    _ ≤ L.V0 * ∏ p, (L.H p ^ (C1 * (r + 1) ^ 2) *
          (if p ∈ L.Om then 8 * L.H p ^ (C0 * (r + 1) ^ 2 + 2 * (2 * r + 2)) else 1)) * L.ngen p :=
        mul_le_mul_of_nonneg_left hprod hV
    _ = L.V0 * ((∏ p, L.H p ^ (C1 * (r + 1) ^ 2) *
          (if p ∈ L.Om then 8 * L.H p ^ (C0 * (r + 1) ^ 2 + 2 * (2 * r + 2)) else 1)) * ∏ p, L.ngen p) := by
        rw [Finset.prod_mul_distrib]
    _ ≤ L.V0 * (L.Htot ^ PN.e7 C1 C0 r * ∏ p, L.ngen p) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfin' hngP) hV
    _ = L.Htot ^ PN.e7 C1 C0 r * L.ngenTot := by unfold PN.LocalNG.ngenTot; ring
end Formalism.L2.SG.Pf.MainEqCut
