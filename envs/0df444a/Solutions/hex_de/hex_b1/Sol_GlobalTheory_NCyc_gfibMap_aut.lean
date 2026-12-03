-- Prove2me | solution 1 for GlobalTheory.NCyc.gfibMap_aut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T23:29:47.789324+00:00
-- url     : https://prove2.me/submissions/f0c76080-06fd-4435-a33a-94f7bae0fe0e

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_4c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsSepClosedResidueFieldPowerSeriesComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.NCyc
attribute [instance] StrictLoc.ring StrictLoc.isLocal
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {O : Type} [CommRing O] (K : Type) [Field K] [Algebra O K]
namespace GlobalTheory.NCyc
theorem _root_.solution {T T' : Scheme.{0}} {g : T ⟶ Spec (CommRingCat.of O)} {g' : T' ⟶ Spec (CommRingCat.of O)}
    (u : T ⟶ T') (hu : u ≫ g' = g) (σ : K ≃ₐ[O] K) :
    gfibAut K g σ ≫ gfibMap K u hu = gfibMap K u hu ≫ gfibAut K g' σ := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, gfibMap_fst, gfibAut_fst, gfibAut_fst_assoc, gfibMap_fst]
  · rw [Category.assoc, Category.assoc, gfibMap_snd, gfibAut_snd, gfibAut_snd, gfibMap_snd_assoc]
end GlobalTheory.NCyc
