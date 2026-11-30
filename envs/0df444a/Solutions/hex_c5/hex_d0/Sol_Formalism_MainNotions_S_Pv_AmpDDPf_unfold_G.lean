-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.unfold_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:52:09.569004+00:00
-- url     : https://prove2.me/submissions/d54338ff-cb10-4add-8fcc-9f3b0edfb3eb

import Definitions.hex_cb.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_InPairOfStab
import Definitions.hex_7c.hex_be.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_SigmaFiniteOfWeight
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
variable (L : LocBessel k r) {μG : Measure (Mt k r)} {γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
  {μR νR : Measure (Mt k r)} {ν : Measure (PairSp k r)}
namespace Formalism.MainNotions.S.Pv.AmpDDPf
theorem _root_.solution (hμR : IsHaarOn (RStab k r γ) μR)
    (hQ : PI.BesselPeriodGGP.IsQuotMeas μG (μR.map (fun x => fun i j => (γ⁻¹ * Matrix.of x * γ) i j)) νR) :
    ∀ f : Mt k r → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂μG = ∫⁻ x, ∫⁻ a, f (qG γ (x, a)) ∂μR ∂νR := by
  intro f hf
  rw [hQ f hf]
  refine lintegral_congr fun x => ?_
  have hc : Measurable (fun y : Mt k r => fun i j => (γ⁻¹ * Matrix.of y * γ) i j) := by
    have : Continuous (fun y : Mt k r => (Matrix.of.symm (γ⁻¹ * Matrix.of y * γ) : Mt k r)) :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact this.measurable
  have hm : Measurable (fun s : Mt k r => f (fun i j => (of s * of x) i j)) := by
    have : Continuous (fun s : Mt k r => (Matrix.of.symm (of s * of x) : Mt k r)) :=
      continuous_id.matrix_mul continuous_const
    exact hf.comp this.measurable
  rw [lintegral_map hm hc]
  rfl
end Formalism.MainNotions.S.Pv.AmpDDPf
