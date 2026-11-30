-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.lowW_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:26:30.667674+00:00
-- url     : https://prove2.me/submissions/047c8ae8-5af5-46b1-aa4e-3418c0abf7b1

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_6c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InverseSplitting
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {m : ℕ} (σ : Equiv.Perm (Fin m))
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
theorem _root_.solution (v : U.LW σ → ℂ) (a b : Fin m) :
    U.lowW σ v a b = (1 : Matrix (Fin m) (Fin m) ℂ) a b +
      if h : b < a ∧ σ.symm b < σ.symm a then v ⟨(a, b), h⟩ else 0 := by
  rfl
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
