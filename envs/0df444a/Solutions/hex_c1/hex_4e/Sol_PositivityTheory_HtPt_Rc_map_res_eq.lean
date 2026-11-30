-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.map_res_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:39:17.186421+00:00
-- url     : https://prove2.me/submissions/c31fd7bd-61dd-4ede-b3ad-66e891d2721b

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_b8.hex_50.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RangeSubtypeEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rc
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
variable {X N Q : Type} [AddCommGroup X] [AddCommGroup N] [AddCommGroup Q]
namespace PositivityTheory.HtPt.Rc
theorem _root_.solution (M : Submodule R (N → C)) (ι : X →+ N) (K : AddSubgroup N) (e : X ≃+ K)
    (he : ∀ x, (e x : N) = ι x) :
    M.map (LinearMap.funLeft R C ι) =
      (M.map (resK (R := R) K)).map (pbE (C := C) (R := R) e : (K → C) →ₗ[R] (X → C)) := by
  rw [← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro g
  funext x
  show g (ι x) = g (e x)
  rw [he]
end PositivityTheory.HtPt.Rc
