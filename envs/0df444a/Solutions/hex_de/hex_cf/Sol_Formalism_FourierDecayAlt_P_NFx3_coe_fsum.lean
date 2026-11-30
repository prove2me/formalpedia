-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.coe_fsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:51:56.465472+00:00
-- url     : https://prove2.me/submissions/4742bec5-ef73-4b87-8b8e-24709752cc49

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity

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
theorem _root_.solution {ι : Type*} (s : Finset ι) (A : ι → Module.End ℂ (RadSp k r z z' π π'))
    (Φ : RadSp k r z z' π π') (c : Fin r → ℂ) (g : Mx k r) :
    (((∑ ρ ∈ s, A ρ) Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g =
      ∑ ρ ∈ s, ((A ρ Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g := by
  simp [LinearMap.sum_apply, Finset.sum_apply]
end Formalism.FourierDecayAlt.P.NFx3
