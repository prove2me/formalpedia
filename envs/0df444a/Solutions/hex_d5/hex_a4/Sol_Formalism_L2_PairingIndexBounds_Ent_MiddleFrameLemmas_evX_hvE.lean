-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.evX_hvE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:53:23.499529+00:00
-- url     : https://prove2.me/submissions/2524f829-d6cf-4d80-989b-dac4374db0b7

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_78.hex_2f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_CoefficientProductHolds
import Definitions.hex_79.hex_4d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ShapeEvenHolds
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
import Definitions.hex_9b.hex_eb.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ProdItePow
import Theorems.hex_15.hex_fd.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_evX_gX
import Theorems.hex_a6.hex_7e.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_gY_map_evX
import Theorems.hex_0f.hex_4d.Thm_Formalism_L2_PairingIndexBounds_Ent_map_hvE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas
variable {K : Type} [CommRing K] {n : ℕ}
namespace Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas
theorem _root_.solution (x : ℕ × Fin n → K) (c : ℕ) (h : Fin c → ℕ) (hh : ∀ k, h k ≤ n) :
    evX x (hvE (gX K n) (gY K n) c h hh) = hvE (fun a i => C (x (i, a))) (yV K n) c h hh := by
  rw [map_hvE, gY_map_evX]
  congr 1
  funext a i
  exact evX_gX x a i
end Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas
