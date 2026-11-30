-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.sm_piV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:46:26.963337+00:00
-- url     : https://prove2.me/submissions/4bedbc4b-b21d-4c3b-9259-df9f7a5b7102

import Definitions.hex_ec.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_NormPsiOne
import Definitions.hex_6d.hex_92.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_MeasurableMulInvInv
import Theorems.hex_fe.hex_90.Thm_Formalism_FourierDecayAlt_P_B7_isClosed_UW
import Theorems.hex_a0.hex_4e.Thm_Formalism_FourierDecayAlt_P_B7_sm_ind
import Theorems.hex_4b.hex_3d.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_piW_cont
import Theorems.hex_45.hex_74.Thm_Formalism_MainNotions_BridgeCSB_isClosed_UW
import Theorems.hex_2f.hex_9e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_isClosed_UW
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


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
attribute [local instance] Formalism.FourierDecayAlt.P.B7.properFD
variable {H Wp : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp]
namespace Formalism.MainNotions.S.Pv.AmpDDPf
theorem _root_.solution [FiniteDimensional ℂ Wp] {z : Fin (2 * r + k + 1) → ℂ} {u : Fin k → ℝ}
    {π : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (Wp →L[ℂ] Wp)}
    (hT : 0 < Tz k r z) (hπ : PI.UpqRep.IsHCTypeW k r z u π) (ξ : Wp) :
    StronglyMeasurable (piV (k := k) (r := r) z π ξ) := by
  have h1 : ContinuousOn (fun h : Mt k r => π (Matrix.of h) ξ) {h : Mt k r | Matrix.of h ∈ UWset k r z} :=
    Formalism.FourierDecayAlt.P.MatrixMultiplicationContinuity.piW_cont hT hπ ξ
  exact Formalism.FourierDecayAlt.P.B7.sm_ind (Formalism.FourierDecayAlt.P.B7.isClosed_UW z).measurableSet h1
end Formalism.MainNotions.S.Pv.AmpDDPf
