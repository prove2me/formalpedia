-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.fstable_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:56:04.501183+00:00
-- url     : https://prove2.me/submissions/6f4b3d6c-6753-4ac4-a9a0-8e45b838fc52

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
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {F : Type} [Field F]
variable {X N : Type} [AddCommGroup X] [AddCommGroup N] [Module F X] [Module F N]
namespace PositivityTheory.HtPt.Rc
theorem _root_.solution (M : Submodule R (N → C)) (hM : FStable F M) (ψ : N →ₗ[F] X) :
    FStable F (M.comap (LinearMap.funLeft R C ψ)) := by
  intro a g hg
  have := hM a _ hg
  show LinearMap.funLeft R C ψ _ ∈ M
  convert this using 1
  funext x
  show g (a • ψ x) = g (ψ (a • x))
  rw [map_smul]
end PositivityTheory.HtPt.Rc
