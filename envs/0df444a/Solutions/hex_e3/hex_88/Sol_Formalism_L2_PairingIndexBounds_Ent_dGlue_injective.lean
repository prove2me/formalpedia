-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.dGlue_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:38:29.271334+00:00
-- url     : https://prove2.me/submissions/b73e8f81-13c2-4251-af16-d5f406ab8b7e

import Definitions.hex_26.hex_74.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_CoefProd
import Definitions.hex_78.hex_2f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_CoefficientProductHolds
import Theorems.hex_a1.hex_f9.Thm_Formalism_L2_PairingIndexBounds_Ent_dGlue_apply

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
open Formalism.L2.G.Model.TS
variable {R B σ τ : Type*} [CommRing R] [Fintype B]
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution (em : B → σ → τ) (hem : Function.Injective fun x : B × σ => em x.1 x.2) :
    Function.Injective (dGlue em) := fun p q h =>
  funext fun b => Finsupp.ext fun s => by rw [← dGlue_apply em hem p, h, dGlue_apply em hem]
end Formalism.L2.PairingIndexBounds.Ent
