-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.fock_pderiv_adjoint_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:19:45.727132+00:00
-- url     : https://prove2.me/submissions/6553227d-579f-4007-8836-c2396778f952

import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Theorems.hex_6b.hex_64.Thm_Formalism_MainNotions_G_GLWeightTheory_fock_mul_adjoint_pderiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {σ : Type} [Fintype σ] (v : σ) (F G : MvPolynomial σ K) :
    fock (pderiv v F) G = fock F (X v * G) := by
  rw [fock_form_symm, ← fock_mul_adjoint_pderiv, fock_form_symm]
end Formalism.MainNotions.G.GLWeightTheory
