-- Prove2me | solution 1 for WlocSk.nIntDecay_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:25:47.627672+00:00
-- url     : https://prove2.me/submissions/25484a40-71fa-4088-a962-ca06caec3b6f

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_0c.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_OpnContinuous
import Theorems.hex_4f.hex_7e.Thm_WlocSk_opn_continuous
import Theorems.hex_a9.hex_f1.Thm_WlocSk_finrank_CSp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas Matrix
open scoped ENNReal
open WlocSk
attribute [local instance] WlocSk.instAlgCLM
attribute [local instance] WlocSk.instModCLM
namespace WlocSk
theorem _root_.solution (h : NCoordHaar) : NIntDecay := by
  intro k r μN hN hNc
  obtain ⟨m, d, q, Φ, c, κ, hq, hD, hκ, hc, hΦ, hμ, hgrow⟩ := h k r μN hN hNc
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hD' : (Module.finrank ℝ (CSp m d) : ℝ) < N1H k r / q := by
    rw [finrank_CSp, lt_div_iff₀ hq0, mul_comm]; exact_mod_cast hD
  have hF : Measurable fun x : Formalism.QuantumDeterminants.Mt k r =>
      ENNReal.ofReal (Formalism.L2.SG.WuDecay.opn (Matrix.of x) ^ (-N1H k r)) :=
    ENNReal.measurable_ofReal.comp ((opn_continuous k r).measurable.pow_const _)
  rw [hμ, lintegral_smul_measure, lintegral_map hF hΦ]
  refine ENNReal.mul_lt_top hc.lt_top ?_
  set s := N1H k r / q with hs
  have hbound : ∀ t : CSp m d,
      ENNReal.ofReal (Formalism.L2.SG.WuDecay.opn (Matrix.of (Φ t)) ^ (-N1H k r)) ≤
        ENNReal.ofReal (κ ^ s) * ENNReal.ofReal ((1 + ‖t‖) ^ (-s)) := by
    intro t
    set o := Formalism.L2.SG.WuDecay.opn (Matrix.of (Φ t)) with ho
    have ho0 : 0 ≤ o := norm_nonneg _
    have h1 : 0 < 1 + ‖t‖ := by positivity
    have h2 : (1 + ‖t‖) / κ ≤ o ^ q := by
      rw [div_le_iff₀ hκ, mul_comm]; exact hgrow t
    have h3 : 0 < (1 + ‖t‖) / κ := div_pos h1 hκ
    have hoq : o ^ (-N1H k r) = (o ^ q) ^ (-s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ho0, hs]
      congr 1
      field_simp
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hoq]
    calc (o ^ q) ^ (-s)
        ≤ ((1 + ‖t‖) / κ) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos h3 h2 (by
            have : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg _) hD'
            linarith)
      _ = κ ^ s * (1 + ‖t‖) ^ (-s) := by
          rw [Real.div_rpow h1.le hκ.le, div_eq_mul_inv, ← Real.rpow_neg hκ.le, neg_neg, mul_comm]
  calc ∫⁻ t, ENNReal.ofReal (Formalism.L2.SG.WuDecay.opn (Matrix.of (Φ t)) ^ (-N1H k r))
      ≤ ∫⁻ t : CSp m d, ENNReal.ofReal (κ ^ s) *
          ENNReal.ofReal ((1 + ‖t‖) ^ (-s)) := lintegral_mono hbound
    _ = ENNReal.ofReal (κ ^ s) *
          ∫⁻ t : CSp m d, ENNReal.ofReal ((1 + ‖t‖) ^ (-s)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (finite_integral_one_add_norm hD')
end WlocSk
