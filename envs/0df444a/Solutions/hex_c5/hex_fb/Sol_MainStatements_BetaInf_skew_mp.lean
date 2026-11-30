-- Prove2me | solution 1 for MainStatements.BetaInf.skew_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:01:40.519558+00:00
-- url     : https://prove2.me/submissions/d7e8b9b5-6c05-4efd-bacf-79dd447cac4c

import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_a2.hex_18.Def_Development_WeilBound_CoreStatements_BetaInfinityCoefficients_MatrixCoefficientRankOneSchur
import Theorems.hex_a5.hex_e7.Thm_MainStatements_BetaInf_inv_inv_uw
import Theorems.hex_b0.hex_fb.Thm_Formalism_FourierDecayAlt_P_B7_ae_mem
import Theorems.hex_f3.hex_e6.Thm_Formalism_FourierDecayAlt_P_B7_meas_mulM
import Theorems.hex_10.hex_eb.Thm_Formalism_FourierDecayAlt_P_B7_measurable_invM
import Theorems.hex_ff.hex_9f.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_uw_inv
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MainStatements MainStatements.BetaInf
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.QuantumDeterminants MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
namespace MainStatements.BetaInf
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {μW μN : Measure (Mt k r)} (hW : B.IsHaarOn (UWset k r z) μW)
    (hN : B.IsHaarOn (Nset k r) μN) (hc : ∀ h ∈ UWset k r z, μN.map (conjM h) = μN) :
    MeasurePreserving (skew (k := k) (r := r)) (μW.prod μN) (μW.prod μN) := by
  have := P.B7.sf hW
  have := P.B7.sf hN
  refine MeasurePreserving.skew_product (f := id) (MeasurePreserving.id μW)
    (g := fun h n => P.B7.mulM (P.B7.mulM (P.B7.invM h) n) h) ?_ ?_
  · exact P.B7.meas_mulM (P.B7.meas_mulM (P.B7.measurable_invM.comp measurable_fst) measurable_snd) measurable_fst
  · filter_upwards [P.B7.ae_mem hW] with h hh
    have e : (fun n => P.B7.mulM (P.B7.mulM (P.B7.invM h) n) h) = conjM (Matrix.of h : Mx k r)⁻¹ := by
      funext n
      unfold conjM
      rw [inv_inv_uw hh]
      rfl
    rw [e]
    exact hc _ (P.MatrixMultiplicationContinuity.uw_inv hh).1
end MainStatements.BetaInf
