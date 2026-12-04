-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBL.firstSt_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:59:00.354263+00:00
-- url     : https://prove2.me/submissions/7e25152b-1b11-4b07-9d42-5a50059f6b9f

import Definitions.hex_47.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhypNodes
import Definitions.hex_fe.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LamSumPos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.PBL
theorem _root_.solution {w : List C.Letter} : ∀ ys : List ℝ, Function.Injective (KB.firstSt (w := w) ys)
  | [] => fun _ _ h => h
  | _ :: ys => fun e e' h => solution ys (Fin.cons_right_injective (α := fun _ => Fin 2) (0 : Fin 2) h)
end Formalism.FourierDecayAlt.P.PBL
