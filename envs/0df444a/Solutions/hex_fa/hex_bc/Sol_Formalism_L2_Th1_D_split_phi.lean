-- Prove2me | solution 1 for Formalism.L2.Th1.D.split_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:50:05.056057+00:00
-- url     : https://prove2.me/submissions/c5e744e1-7fac-41c6-9788-7a3e367dd56a

import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_76.hex_8c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_CoboundaryCommutesHomomorphism
import Definitions.hex_02.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementC
import Definitions.hex_4a.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversal
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_ConstantCoeffVecConsPairEqZero
import Definitions.hex_5f.hex_df.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_Closure
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Theorems.hex_d5.hex_7a.Thm_Formalism_L2_Th1_D_BrC_logPair
import Theorems.hex_72.hex_d8.Thm_Formalism_L2_Th1_D_BrC_of_closed_int
import Theorems.hex_b0.hex_5a.Thm_Formalism_L2_Th1_D_BrC_endInt
import Theorems.hex_f0.hex_79.Thm_Formalism_L2_Th1_D_BrC_all
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_f5.hex_1f.Thm_Formalism_L2_Th1_C_Dict_subst_cob
import Theorems.hex_6c.hex_72.Thm_Formalism_L2_Th1_C_Pts_intMv_X
import Theorems.hex_0d.hex_9e.Thm_Formalism_L2_Th1_C_binomClosed
import Theorems.hex_5d.hex_06.Thm_Formalism_L2_Th1_C_hyperbolicSum
import Theorems.hex_26.hex_f0.Thm_Formalism_L2_Th1_C_intBinomScalar
import Theorems.hex_6b.hex_79.Thm_Formalism_L2_Th1_C_unit_ball_closed
import Theorems.hex_56.hex_04.Thm_Formalism_L2_Th1_D_frobSq
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key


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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 in3 cob UnrOK IsLawOfLog)
open BrC
namespace Formalism.L2.Th1.D
theorem _root_.solution : SplitPh := by
  intro K _ _ _ l σ hU F hF ph hph hF1 hN κ E _ _ _ c hc hG
  have hl : 2 ≤ l := hU.1.two_le
  have hP := logPair (K := K) hl
  have hσ : ∀ a : K, ‖a‖ ≤ 1 → ‖σ a‖ ≤ 1 := (frobSq K l σ hU).2
  obtain ⟨hFr, hC1, hFe, hall⟩ := all hU hF hph hF1 hN
  have hcl := C.unit_ball_closed K
  let _ : StarRing (Osub σ) := starO hσ
  have gram : ∀ x x' : Bool × E,
      ∑ i, star (⟨c i x, mem_Osub.2 (hc i x)⟩ : Osub σ) * (⟨c i x', mem_Osub.2 (hc i x')⟩ : Osub σ) =
        if x'.1 ≠ x.1 ∧ x'.2 = x.2 then 1 else 0 := by
    intro x x'
    apply Subtype.ext
    have e : ((if x'.1 ≠ x.1 ∧ x'.2 = x.2 then 1 else 0 : Osub σ) : K) =
        if x'.1 ≠ x.1 ∧ x'.2 = x.2 then 1 else 0 := by
      split_ifs <;> rfl
    rw [e, ← hG x' x, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have key := C.hyperbolicSum K (Formalism.G.unitBall K) _ _ ph hFr (Osub σ) (Osub σ).subtype
    (fun α => endInt hU α.2.1 α.2.2)
    (fun z hz => of_closed_int hU (C.binomClosed K _ hcl) (C.intBinomScalar K _) z.2.1
      (congrArg Subtype.val hz))
    hC1 (fun α => (hall α.1 α.2.1 α.2.2).1) (fun α => (hall α.1 α.2.1 α.2.2).2)
    κ E (fun e i => ⟨c i (false, e), mem_Osub.2 (hc i _)⟩)
    (fun e i => ⟨c i (true, e), mem_Osub.2 (hc i _)⟩)
    (fun e e' => by rw [gram]; simp)
    (fun e e' => by rw [gram]; simp)
    (fun e e' => by rw [gram]; simp [eq_comm])
    (Bool × E) (fun e => MvPowerSeries.X (false, e)) (fun e => MvPowerSeries.X (true, e))
    (fun e => ⟨MvPowerSeries.constantCoeff_X _, C.Pts.intMv_X _⟩)
    (fun e => ⟨MvPowerSeries.constantCoeff_X _, C.Pts.intMv_X _⟩)
  have e1 : ∀ k, combS l (c k) = C.flin (lgF K l) (expF K l)
      (Sum.elim (fun e => (Osub σ).subtype ⟨c k (false, e), mem_Osub.2 (hc k _)⟩)
        (fun e => (Osub σ).subtype ⟨c k (true, e), mem_Osub.2 (hc k _)⟩))
      (Sum.elim (fun e => (MvPowerSeries.X (false, e) : MvPowerSeries (Bool × E) K))
        (fun e => MvPowerSeries.X (true, e))) := by
    intro k
    unfold combS C.flin
    congr 1
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    rfl
  have e2 : ∀ e : E, MvPowerSeries.subst
      (fun a : Fin 2 => (MvPowerSeries.X (if a = 0 then (false, e) else (true, e)) :
        MvPowerSeries (Bool × E) K)) (cob F ph) =
      C.be0 (lgF K l) (expF K l) ph (MvPowerSeries.X (false, e)) (MvPowerSeries.X (true, e)) := by
    intro e
    have ev : (fun a : Fin 2 => (MvPowerSeries.X (if a = 0 then (false, e) else (true, e)) :
        MvPowerSeries (Bool × E) K)) = ![MvPowerSeries.X (false, e), MvPowerSeries.X (true, e)] := by
      funext i
      fin_cases i <;> rfl
    rw [ev, hFe, C.Dict.subst_cob hP ph (MvPowerSeries.constantCoeff_X _)
      (MvPowerSeries.constantCoeff_X _)]
  simp only [e1, e2]
  exact key
end Formalism.L2.Th1.D
