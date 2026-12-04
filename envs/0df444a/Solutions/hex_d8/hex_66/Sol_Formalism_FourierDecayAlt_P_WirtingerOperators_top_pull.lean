-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.WirtingerOperators.top_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:28:27.108503+00:00
-- url     : https://prove2.me/submissions/6ab5b994-bd5d-4052-bf7a-0027bc9b487e

import Definitions.hex_78.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOnInvConjDet
import Definitions.hex_fa.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZOnlyOfParts
import Theorems.hex_a3.hex_14.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_eab_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {k r j : ℕ} (hj : j + 1 ≤ r) (τ : ℂ) (γ : B.Mat k (r - (j + 1)))
namespace Formalism.FourierDecayAlt.P.WirtingerOperators
theorem _root_.solution (hC : CurveLevi) (hH : HpartLevi) (u : ℂ) (p q : Fin (2 * r + k + 1)) (hpq : Good k r j p q)
    (f : Q.Mx k r → E) (Z : MJ j) :
    QuantumDeterminants.Top (EabH (Hpk k r)) u p q f (x0 k r j hj Z τ γ) =
      TopG (EopZ k r j) u p q (fun Z' => f (x0 k r j hj Z' τ γ)) Z := by
  unfold QuantumDeterminants.Top TopG
  rw [eab_pull hj τ γ hC hH p q hpq]
end Formalism.FourierDecayAlt.P.WirtingerOperators
