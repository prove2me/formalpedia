-- Prove2me | solution 1 for GlobalTheory.HypOrbitUnique.orbit_proper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:05:12.237842+00:00
-- url     : https://prove2.me/submissions/a3e04d6c-67a9-4cac-984e-a48cc15ae296

import Mathlib
import Definitions.hex_b4.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_HaarUniq
import Definitions.hex_76.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_ConstTop
import Definitions.hex_c6.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushCut
import Definitions.hex_a8.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushI
import Definitions.hex_e0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HyperboloidInvariantMeasureOrbitRepresentation
import Theorems.hex_ae.hex_18.Thm_GlobalTheory_HypOrbitUnique_act_pt
import Theorems.hex_45.hex_39.Thm_GlobalTheory_HypOrbitUnique_entry_bound
import Theorems.hex_7d.hex_85.Thm_GlobalTheory_HypOrbitUnique_inc_closedEmbedding
import Theorems.hex_8e.hex_ec.Thm_PI_RhsWLim_W_MB_emb_mem
import Theorems.hex_78.hex_d1.Thm_PI_RhsWLim_W_MB_emb_mid
import Theorems.hex_82.hex_c8.Thm_PI_RhsWLim_W_MB_emb_out_col
import Theorems.hex_0c.hex_76.Thm_PI_RhsWLim_W_MB_emb_out_row
import Theorems.hex_11.hex_94.Thm_PI_RhsWLim_W_MB_mulVec_bvec
import Theorems.hex_44.hex_9e.Thm_PI_RhsWLim_W_op_uwb_eq_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.HypOrbitUnique
open PI.RhsWLim PI.RhsWLim.W PI.RhsWLim.W.HU PI.RhsWLim.W.MB
variable {k r : ℕ}
namespace GlobalTheory.HypOrbitUnique
theorem _root_.solution {T' : ℝ} (hT : 0 < T') (R : ℝ) :
    ∃ K : Set (Gp k r), IsCompact K ∧ ∀ g, act g (pt k T') ∈ Metric.closedBall 0 R → g ∈ K := by
  refine ⟨inc ⁻¹' Metric.closedBall 0 (Real.sqrt (1 + R ^ 2 / T')),
    inc_closedEmbedding.isCompact_preimage (isCompact_closedBall _ _), fun g hg => ?_⟩
  set μ := (Matrix.of (inc g) : Mat k r).submatrix (wI k r) (wI k r) with hμdef
  have he : (Matrix.of (inc g) : Mat k r) = embWb k r μ := op_uwb_eq_emb (inc_mem g)
  have hμ : μᴴ * Hb k * μ = Hb k := by
    rw [← emb_mem (r := r), ← he]; exact (inc_mem g).1
  have hlast : Complex.normSq (μ (Fin.last k) (Fin.last k)) ≤ R ^ 2 / T' := by
    rw [mem_closedBall_zero_iff] at hg
    have h2 : ‖(act g (pt k T')).2‖ ≤ R := (norm_snd_le _).trans hg
    have e : (act g (pt k T')).2 = (Real.sqrt T' : ℂ) * μ (Fin.last k) (Fin.last k) := by
      rw [act_pt]
      show ((Matrix.of (inc g) : Mat k r) *ᵥ ((Real.sqrt T' : ℂ) • bvec (wI k r (Fin.last k))))
        (wI k r (Fin.last k)) = _
      rw [Matrix.mulVec_smul, Pi.smul_apply, mulVec_bvec]
      rfl
    have h3 : Complex.normSq (act g (pt k T')).2 ≤ R ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [e, Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hT.le] at h3
    rw [le_div_iff₀ hT]
    linarith
  have hpos : 0 ≤ R ^ 2 / T' := by positivity
  have hent : ∀ i j, Complex.normSq (inc g i j) ≤ 1 + R ^ 2 / T' := by
    intro i j
    have e : inc g i j = embWb k r μ i j := congrFun (congrFun he i) j
    rw [e]
    by_cases hi : mid k r i
    · by_cases hj : mid k r j
      · rw [emb_mid _ i j hi hj]
        linarith [entry_bound hμ (midx hi) (midx hj)]
      · rw [emb_out_col _ i j hj]
        split_ifs <;> simp <;> linarith
    · rw [emb_out_row _ i j hi]
      split_ifs <;> simp <;> linarith
  show inc g ∈ Metric.closedBall 0 _
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro j
  apply Real.le_sqrt_of_sq_le
  rw [← Complex.normSq_eq_norm_sq]
  exact hent i j
end GlobalTheory.HypOrbitUnique
