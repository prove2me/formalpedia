-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.jet_finite_order_along_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:08:30.008587+00:00
-- url     : https://prove2.me/submissions/48d3c41c-5946-4a2c-8726-f7fc0677d201

import Definitions.hex_fb.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLRadTCut
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_d9.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLRadTJet
import Theorems.hex_07.hex_04.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_jetT_qminor_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution : GTCLRJetT := by
  intro E _ _ k r z z' Y a b
  refine ⟨Q.mdim k r (Fin.last r), ?_⟩
  intro f g₀ hg₀ hZ
  have hq : ∀ {t : ℕ} (c d : Fin t → Fin (Q.mdim k r (Fin.last r))) (u : ℂ), t ≤ Q.mdim k r (Fin.last r) →
      qminorOp (Q.EH k r) (Q.posL k r (Fin.last r) ∘ c) (Q.posL k r (Fin.last r) ∘ d) u f g₀ = 0 :=
    fun c d u ht => jetT_qminor_val hg₀ hZ c d u ht
  match a, b with
  | 0, 0 => exact hq id id _ le_rfl
  | 0, 1 =>
    simp only [Q.tL, Pi.neg_apply, Q.chatL, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [hq _ _ _ (Nat.sub_le _ _), smul_zero]
  | 1, 0 =>
    simp only [Q.tL, Pi.neg_apply, Q.chatL, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [hq _ _ _ (Nat.sub_le _ _), smul_zero]
  | 1, 1 =>
    simp only [Q.tL, Pi.neg_apply, Q.chat2L, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun i' _ =>
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
    split_ifs
    · rw [hq _ _ _ (Nat.sub_le _ _), smul_zero]
    · rfl
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
