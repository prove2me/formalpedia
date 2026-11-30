-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.end_ext_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:07:09.238213+00:00
-- url     : https://prove2.me/submissions/154809c8-94dd-460c-9926-9f6764469967

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_81.hex_62.Thm_Formalism_FourierDecayAlt_P_Qx5_end_ext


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
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution {A B : Module.End ℂ (RadSp k r z z' π π')}
    (h : ∀ Φ : RadSp k r z z' π π', ∀ c ∈ OmX r, ∀ g ∈ Glev k r (Fin.last r) ∩ Qx5.Dp k r z z',
      ((A Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g = (B Φ : Fn k r (Wq →L[ℂ] Wp)) c g) : A = B := by
  refine NFx1.APL.end_ext fun Φ => ?_
  funext c g
  by_cases hx : (c, g) ∈ DomR k r z z'
  · exact h Φ c hx.1 g ⟨hx.2.1, hx.2.2⟩
  · rw [(A Φ).2.1 (c, g) hx, (B Φ).2.1 (c, g) hx]
end Formalism.FourierDecayAlt.P.NFx3
