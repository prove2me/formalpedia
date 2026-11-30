-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Jac.hh_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:00:24.910237+00:00
-- url     : https://prove2.me/submissions/57633f5a-6cbf-4484-9da2-182689d2c2fa

import Mathlib
import Definitions.hex_3c.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConst
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_b9.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstPf
import Theorems.hex_95.hex_39.Thm_Formalism_L2_SG_Pf_Jac_psi_conj
import Theorems.hex_7f.hex_61.Thm_Formalism_L2_SG_Pf_Jac_ae_memS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Jac
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.Jac
theorem _root_.solution {φ : Mt k r → ℝ≥0∞} (hφ : Measurable φ) {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z)
    (hT : 0 < Tz k r z) (hz' : inWb k r z') (hT' : 0 < Tz k r z') {μW μW' : Measure (Mt k r)}
    (hW : Formalism.MainNotions.S.IsHaarOn (UWset k r z) μW) (hW' : Formalism.MainNotions.S.IsHaarOn (UWset k r z') μW') (c : Fin r → ℂ)
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    ∫⁻ h, ∫⁻ h', ∫⁻ n, ∫⁻ n', φ (fun i j => (Matrix.of n * bigCell k r c 1 *
      (Matrix.of h * Formalism.FourierDecayAlt.B2.embWb k r M * (Matrix.of h')⁻¹) * (Matrix.of n')⁻¹) i j) ∂(N1 k r) ∂(N1 k r) ∂μW' ∂μW =
    Jint φ μW μW' (bigCell k r c M) := by
  unfold Jint
  refine lintegral_congr_ae ?_
  filter_upwards [ae_memS hW] with h hh
  refine lintegral_congr_ae ?_
  filter_upwards [ae_memS hW'] with h' hh'
  exact psi_conj hφ hz hT hz' hT' hh hh' c M
end Formalism.L2.SG.Pf.Jac
