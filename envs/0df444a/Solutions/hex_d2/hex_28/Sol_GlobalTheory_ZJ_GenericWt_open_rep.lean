-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericWt.open_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:34:41.026903+00:00
-- url     : https://prove2.me/submissions/dba4cae3-30f5-4a6c-ac3d-2b353ffae24d

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_2b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusStableWeightsGenericFibre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ GlobalTheory.ZJ.SplitPull
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericWt
namespace GlobalTheory.ZJ.GenericWt
theorem _root_.solution {R : Type} [CommRing R] [IsNoetherianRing R] (X : Over (Sp R)) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] (V : X.left.Opens) :
    ∃ (Z : Over (Sp R)) (z : Z ⟶ X), LocallyOfFiniteType Z.hom ∧ QuasiCompact Z.hom ∧ ⊤ ≤ z.left ⁻¹ᵁ V ∧
      ∀ (Y : Over (Sp R)) (y : Y ⟶ X), ⊤ ≤ y.left ⁻¹ᵁ V → ∃ φ : Y ⟶ Z, φ ≫ z = y := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  refine ⟨Over.mk (V.ι ≫ X.hom), Over.homMk V.ι rfl, inferInstanceAs (LocallyOfFiniteType (V.ι ≫ X.hom)),
    inferInstanceAs (QuasiCompact (V.ι ≫ X.hom)), V.ι_preimage_self.ge, fun Y y h => ?_⟩
  have h' : Set.range y.left ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact h trivial
  refine ⟨Over.homMk (IsOpenImmersion.lift V.ι y.left h') ?_, Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ h')⟩
  change _ ≫ V.ι ≫ X.hom = _
  rw [IsOpenImmersion.lift_fac_assoc, Over.w]
end GlobalTheory.ZJ.GenericWt
