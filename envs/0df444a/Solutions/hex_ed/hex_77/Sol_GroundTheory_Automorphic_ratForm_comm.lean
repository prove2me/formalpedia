-- Prove2me | solution 1 for GroundTheory.Automorphic.ratForm_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:35:32.909704+00:00
-- url     : https://prove2.me/submissions/d6127b47-d034-4688-b43a-618932df66eb

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_e8.hex_0a.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_GramReduction
import Definitions.hex_25.hex_ff.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_IsIntegralVecCoordsOfRatCoordsSingle
import Theorems.hex_0c.hex_0e.Thm_GroundTheory_Automorphic_hermTrace_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
variable (H : Matrix ι ι E)
variable {H}
omit [DecidableEq ι]
namespace GroundTheory.Automorphic
theorem _root_.solution (hH : IsHermitianFor (conjHom K E) H) (θ : K) (x y : ι → K ⊗[K] E) :
    ratForm H θ y x = ratForm H θ x y := by
  rw [ratForm, ratForm, hermTrace_comm hH]
end GroundTheory.Automorphic
