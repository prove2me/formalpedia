-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.jet_ite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:04:36.582161+00:00
-- url     : https://prove2.me/submissions/190dc5ae-34ff-49d3-a327-dfe4ca39d60e

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_8e.hex_d1.Thm_P2M_Formalism_FourierDecayAlt_P_NFx4_jet_zero__9c31fe4bf055

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {U : Set ℂ}
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {ζ0 : ℂ}
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution {Λ : (ℂ → ℂ) → E} (h : JetT U ζ0 Λ) (p : Prop) [Decidable p] :
    JetT U ζ0 (fun f => if p then Λ f else 0) := by
  by_cases hp : p
  · simpa only [if_pos hp] using h
  · simpa only [if_neg hp] using (jet_zero' (U := U) (ζ0 := ζ0) (E := E))
end Formalism.FourierDecayAlt.P.NFx4
