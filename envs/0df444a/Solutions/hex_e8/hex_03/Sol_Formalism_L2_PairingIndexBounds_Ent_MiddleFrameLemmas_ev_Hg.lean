-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.ev_Hg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:10:02.786159+00:00
-- url     : https://prove2.me/submissions/e407354f-3b21-45f8-bf43-01d97b371554

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_78.hex_2f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_CoefficientProductHolds
import Definitions.hex_79.hex_4d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ShapeEvenHolds
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
import Definitions.hex_9b.hex_eb.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ProdItePow
import Theorems.hex_5f.hex_32.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_evX_hvO
import Theorems.hex_d5.hex_a4.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_evX_hvE
import Theorems.hex_72.hex_e6.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_evX_det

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
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas
theorem _root_.solution (j : ℕ) (b : BX X) (x : X.FrI j → X.G.Kf) :
    evX (fun s => x (xmX X j b s)) (HgX X X.G.Kf j b) = srcN X j b (xB X j x b) := by
  unfold HgX srcN
  split_ifs
  · rw [evX_hvO]; rfl
  · rw [map_mul, map_pow, evX_det, evX_hvE, ← C_pow]; rfl
end Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas
