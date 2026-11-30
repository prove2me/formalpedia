-- Prove2me | solution 1 for GroundTheory.Automorphic.ratBasis_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:17:44.263636+00:00
-- url     : https://prove2.me/submissions/66decb2b-48fe-474a-8a5f-870cf4d7577f

import Mathlib
import Definitions.hex_83.hex_75.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Reconstruction
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
import Theorems.hex_c7.hex_c6.Thm_GroundTheory_Automorphic_basisOfCard_apply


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
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι E}
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
omit [Algebra.IsQuadraticExtension K E] [DecidableEq ι] [DecidableEq κ]
namespace GroundTheory.Automorphic
theorem _root_.solution {N : ℕ} (hN : N = Fintype.card ((ι × κ) × IntBasisIdx K))
    {x : Fin N → ι → K ⊗[K] E} (hli : LinearIndependent ℝ fun i => ratEmb b (x i)) (i : Fin N) :
    ratBasis b hN hli i = ratCoords b (x i) :=
  basisOfCard_apply _ _ _
end GroundTheory.Automorphic
