-- Prove2me | solution 1 for WlocSk.unfold_weil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:59:47.618858+00:00
-- url     : https://prove2.me/submissions/1c9ecaff-00fc-4e6e-9992-711d7eab819d

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_72.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_Unfold
import Theorems.hex_69.hex_42.Thm_WlocSk_measurable_mulP
import Theorems.hex_02.hex_17.Thm_WlocSk_continuous_rmul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas
open scoped ENNReal
open WlocSk
variable {k r : ℕ}
namespace WlocSk
theorem _root_.solution {μG μS ν μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)} {cS : ℝ≥0∞} (hcS : cS ≠ ⊤)
    (hP : (μW.prod μN).map mulP = cS • μS) (hQ : IsQuotMeas μG μS ν)
    (f : Formalism.QuantumDeterminants.Mt k r → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, ∫⁻ p, f (fun i j => (Matrix.of (mulP p) * Matrix.of x) i j) ∂(μW.prod μN) ∂ν =
      cS * ∫⁻ y, f y ∂μG := by
  have hin : ∀ x : Formalism.QuantumDeterminants.Mt k r,
      ∫⁻ p, f (fun i j => (Matrix.of (mulP p) * Matrix.of x) i j) ∂(μW.prod μN) =
        cS * ∫⁻ s, f (fun i j => (Matrix.of s * Matrix.of x) i j) ∂μS := by
    intro x
    have hm : Measurable (fun s : Formalism.QuantumDeterminants.Mt k r => f (fun i j => (Matrix.of s * Matrix.of x) i j)) :=
      hf.comp (continuous_rmul x).measurable
    have h := lintegral_map (μ := μW.prod μN) hm measurable_mulP
    rw [hP, lintegral_smul_measure, smul_eq_mul] at h
    exact h.symm
  rw [lintegral_congr hin, lintegral_const_mul' _ _ hcS, hQ f hf]
end WlocSk
