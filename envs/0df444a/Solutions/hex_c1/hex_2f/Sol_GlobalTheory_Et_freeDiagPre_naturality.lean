-- Prove2me | solution 1 for GlobalTheory.Et.freeDiagPre_naturality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:37:13.533531+00:00
-- url     : https://prove2.me/submissions/e5ec2e10-5902-48c8-84ca-bcd34d1b4d3f

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableAlt
import Definitions.hex_bc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_YonedaAddNaturalityLeft
import Definitions.hex_6e.hex_80.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsGrothendieckAbelianPresheaf
import Definitions.hex_fd.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PreservesFiniteLimitsTensorLeftSheafify

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory Enriched.FunctorCategory
open scoped MonoidalClosed
open GlobalTheory GlobalTheory.Et
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
attribute [instance] FlatCoef.preservesFiniteLimits_tensorRight
variable [FlatCoef R]
namespace GlobalTheory.Et
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y) :
    ((Functor.whiskeringRight _ _ _).obj (ModuleCat.free (ULift.{1} R))).map (uliftYoneda.{1}.map f) ≫ freeDiagPre R Y =
      freeDiagPre R X ≫ (((Functor.whiskeringRight _ _ _).obj (ModuleCat.free (ULift.{1} R))).map (uliftYoneda.{1}.map f) ⊗ₘ
        ((Functor.whiskeringRight _ _ _).obj (ModuleCat.free (ULift.{1} R))).map (uliftYoneda.{1}.map f)) := by
  ext U : 2
  apply ModuleCat.hom_ext
  refine Finsupp.lhom_ext (fun g c => ?_)
  change Finsupp.linearCombination _ _ (Finsupp.mapDomain _ (Finsupp.single g c)) =
    ((Functor.whiskerRight (uliftYoneda.{1}.map f) (ModuleCat.free (ULift.{1} R)) ⊗ₘ
        Functor.whiskerRight (uliftYoneda.{1}.map f) (ModuleCat.free (ULift.{1} R))).app U).hom
      (Finsupp.linearCombination _ _ (Finsupp.single g c))
  rw [Finsupp.mapDomain_single]
  erw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul]
  congr 1
  exact (congrArg₂ (fun (a b : (freePre R Y).obj U) => a ⊗ₜ[ULift.{1} R] b) Finsupp.mapDomain_single
    Finsupp.mapDomain_single).symm
end GlobalTheory.Et
