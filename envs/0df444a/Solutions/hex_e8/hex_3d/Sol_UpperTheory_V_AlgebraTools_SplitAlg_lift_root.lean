-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.SplitAlg.lift_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:25:43.972837+00:00
-- url     : https://prove2.me/submissions/43ccebc3-7435-401d-84bf-b1184ce93fcb

import Mathlib
import Definitions.hex_ae.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TopNilDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
open Polynomial
variable {R : Type} [CommRing R] (P : R[X]) (n : ℕ)
namespace UpperTheory.V.AlgebraTools
namespace SplitAlg
theorem _root_.solution {A : Type} [CommRing A] [Algebra R A] (a : Fin n → A)
    (h : ∏ i : Fin n, (X - C (a i)) = P.map (algebraMap R A)) (i : Fin n) :
    SplitAlg.lift P n a h (SplitAlg.root P n i) = a i := by
  show MvPolynomial.aeval a (MvPolynomial.X i) = a i
  exact MvPolynomial.aeval_X a i
end SplitAlg
end UpperTheory.V.AlgebraTools
