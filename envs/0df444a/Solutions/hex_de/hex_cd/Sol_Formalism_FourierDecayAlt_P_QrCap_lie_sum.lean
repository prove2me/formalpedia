-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QrCap.lie_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:42:43.670767+00:00
-- url     : https://prove2.me/submissions/c42ced92-763f-4c07-84b0-9e05e441b7fb

import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Definitions.hex_48.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowKAllPos
import Theorems.hex_74.hex_22.Thm_Formalism_FourierDecayAlt_P_LieListProducts_lie_add
import Theorems.hex_da.hex_a5.Thm_Formalism_FourierDecayAlt_P_LieListProducts_lie_smul
import Theorems.hex_90.hex_3a.Thm_Formalism_FourierDecayAlt_P_LieListProducts_lie_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.QrCap
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {z : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (W →L[ℂ] W)}
namespace Formalism.FourierDecayAlt.P.QrCap
theorem _root_.solution {ι : Type*} (s : Finset ι) (c : ι → ℝ) (X : ι → Mx k r) (hX : ∀ i, InLieW k r z (X i)) :
    InLieW k r z (∑ i ∈ s, ((c i : ℝ) : ℂ) • X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (LieBracketMultiplication.lie_zero (k := k) (r := r) (z := z))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact LieBracketMultiplication.lie_add (LieBracketMultiplication.lie_smul (hX a) _) ih
end Formalism.FourierDecayAlt.P.QrCap
