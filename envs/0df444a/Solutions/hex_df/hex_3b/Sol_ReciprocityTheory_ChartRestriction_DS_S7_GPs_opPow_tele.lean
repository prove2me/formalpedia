-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.GPs.opPow_tele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:29:55.564907+00:00
-- url     : https://prove2.me/submissions/4831014f-c59c-4fb8-9f96-c70c8c53f4fe

import Definitions.hex_5a.hex_f9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedKset
import Definitions.hex_b8.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandPhi
import Definitions.hex_5b.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandPsA
import Theorems.hex_1d.hex_89.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_dAt
import Theorems.hex_b1.hex_ca.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_lhol_congr
import Theorems.hex_76.hex_f7.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_lhol_sumX
import Theorems.hex_df.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_lhol_smulX
import Theorems.hex_9c.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_lhol_fsum
import Theorems.hex_b1.hex_e1.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_lhol_fsmul
import Theorems.hex_f7.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_sm_opPow
import Theorems.hex_f1.hex_6f.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_tele_alg
import Theorems.hex_cf.hex_0a.Thm_ReciprocityTheory_ChartRestriction_DS_S7_lhol_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.S7.GPs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace ReciprocityTheory.ChartRestriction.DS.S7.GPs
theorem _root_.solution {V : Set (Matrix (Fin n) (Fin n) ℂ)} (hV : IsOpen V)
    (M N : Fin n → Fin n → Matrix (Fin n) (Fin n) ℂ) (P Q : Matrix (Fin n) (Fin n) ℂ)
    (hN : ∀ a b, N a b = ∑ c, ∑ d, (P a c * Q d b) • M c d) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    {f : Matrix (Fin n) (Fin n) ℂ → E} (hf : ContDiffOn ℂ ∞ f V) (m : ℕ) :
    ∀ a b, ∀ z ∈ V, opPow (fun a b => Lhol (N a b)) m a b f z =
      ∑ c, ∑ d, (P a c * Q d b) • opPow (fun a b => Lhol (M a b)) m c d f z := by
  induction m with
  | zero =>
    intro a b z _
    simp only [opPow]
    have hp := congrFun (congrFun hPQ a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at hp
    calc (if a = b then f else 0) z = (if a = b then (1 : ℂ) else 0) • f z := by split_ifs <;> simp
      _ = (∑ c, P a c * Q c b) • f z := by rw [hp]
      _ = ∑ c, ∑ d, (P a c * Q d b) • (if c = d then f else 0) z := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single c]
          · simp
          · intro d _ hd; simp [Ne.symm hd]
          · simp
  | succ k ih =>
    intro a b z hz
    have hsm : ∀ c d, ContDiffOn ℂ ∞ (opPow (fun a b => Lhol (M a b)) k c d f) V :=
      fun c d => sm_opPow hV M hf k c d
    have hd1 : ∀ c d, DifferentiableAt ℂ (opPow (fun a b => Lhol (M a b)) k c d f) z :=
      fun c d => dAt hV (hsm c d) hz
    have s2 : ∀ e (X : Matrix (Fin n) (Fin n) ℂ), Lhol X (opPow (fun a b => Lhol (N a b)) k e b f) z =
        ∑ c, ∑ d, (P e c * Q d b) • Lhol X (opPow (fun a b => Lhol (M a b)) k c d f) z := by
      intro e X
      have hd2 : ∀ c, DifferentiableAt ℂ
          (fun y => ∑ d, (P e c * Q d b) • opPow (fun a b => Lhol (M a b)) k c d f y) z :=
        fun c => DifferentiableAt.fun_sum fun d _ => (hd1 c d).fun_const_smul _
      rw [lhol_congr hV (g := fun y => ∑ c, ∑ d, (P e c * Q d b) • opPow (fun a b => Lhol (M a b)) k c d f y)
        (fun y hy => ih e b y hy) X hz]
      rw [lhol_fsum _ _ X (fun c _ => hd2 c)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [lhol_fsum _ _ X (fun d _ => (hd1 c d).fun_const_smul _)]
      exact Finset.sum_congr rfl fun d _ => lhol_fsmul _ _ X (hd1 c d)
    simp only [opPow, Finset.sum_apply]
    calc ∑ e, Lhol (N a e) (opPow (fun a b => Lhol (N a b)) k e b f) z
        = ∑ e, ∑ c', ∑ d', (P a c' * Q d' e) •
            ∑ c, ∑ d, (P e c * Q d b) • Lhol (M c' d') (opPow (fun a b => Lhol (M a b)) k c d f) z := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hN a e, lhol_sumX]
          refine Finset.sum_congr rfl fun c' _ => ?_
          rw [lhol_sumX]
          refine Finset.sum_congr rfl fun d' _ => ?_
          rw [lhol_smulX, s2]
      _ = _ := tele_alg P Q hQP
          (fun c' d' c d => Lhol (M c' d') (opPow (fun a b => Lhol (M a b)) k c d f) z) a b
end ReciprocityTheory.ChartRestriction.DS.S7.GPs
