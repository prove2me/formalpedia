-- Prove2me | solution 1 for UpperTheory.Gal.Schur.schurHomog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:46:49.015169+00:00
-- url     : https://prove2.me/submissions/64a2fa5c-4b10-4441-8cf8-c66bd2501d80

import Mathlib
import Definitions.hex_ef.hex_e9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_SchurYOffClr
import Definitions.hex_b6.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PSchSchurHomogeneous
import Definitions.hex_e1.hex_91.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalMulOfIsHomogeneous
import Definitions.hex_e8.hex_14.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_PHomog
import Theorems.hex_3a.hex_27.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchSchurHomogeneous_proof_5d446253d083
import Theorems.hex_55.hex_a5.Thm_UpperTheory_Reformulated_B_Qh65_aeval_mul_of_isHomogeneous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Finset MvPolynomial
namespace UpperTheory.Gal.Schur
private theorem aeval_mul_of_isHomogeneous {σ R : Type} [Fintype σ] [CommRing R] [Algebra ℚ R]
    {P : MvPolynomial σ ℚ} {d : ℕ} (hP : P.IsHomogeneous d) (y : R) (g : σ → R) :
    aeval (fun k => y * g k) P = y ^ d * aeval g P :=
  _root_.UpperTheory.Reformulated.B.Qh65.aeval_mul_of_isHomogeneous hP y g
end UpperTheory.Gal.Schur
end
end

set_option autoImplicit false
noncomputable section
open Finset MvPolynomial
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Schur
namespace UpperTheory.Gal.Schur
theorem _root_.solution : SchurHomog := by
  intro R _ _ n lam g y
  unfold sch
  exact aeval_mul_of_isHomogeneous
    (GroundTheory.Heights₂.Heights.RestTerms.SchSchurHomogeneous.proof (Fin n) n lam) y g
end UpperTheory.Gal.Schur
