-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.MSplitAlg.lift_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:25:20.173687+00:00
-- url     : https://prove2.me/submissions/425f53f7-ce63-4284-a2cb-ad404a5c5d7a

import Mathlib
import Definitions.hex_c5.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MSplitDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable {R κ : Type} [CommRing R] (P : κ → R[X]) (n : ℕ)
namespace UpperTheory.V.AlgebraTools
namespace MSplitAlg
theorem _root_.solution {A : Type} [CommRing A] [Algebra R A] (a : κ → Fin n → A)
    (h : ∀ j, ∏ i : Fin n, (X - C (a j i)) = (P j).map (algebraMap R A)) (j : κ) (i : Fin n) :
    MSplitAlg.lift P n a h (MSplitAlg.root P n j i) = a j i :=
  MvPolynomial.aeval_X (fun p : κ × Fin n => a p.1 p.2) (j, i)
end MSplitAlg
end UpperTheory.V.AlgebraTools
