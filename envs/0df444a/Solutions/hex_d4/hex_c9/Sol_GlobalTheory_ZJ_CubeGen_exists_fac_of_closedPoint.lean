-- Prove2me | solution 1 for GlobalTheory.ZJ.CubeGen.exists_fac_of_closedPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:50:26.464861+00:00
-- url     : https://prove2.me/submissions/d751b133-328d-42f0-afd5-0379f7abc675

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFacOfClosedPoint
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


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
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.CubeGen
namespace GlobalTheory.ZJ.CubeGen
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R] {Y : Scheme.{0}} (β : Sp R ⟶ Y) (V : Y.Opens)
    (h : β (IsLocalRing.closedPoint R) ∈ V) : ∃ β' : Sp R ⟶ V.toScheme, β' ≫ V.ι = β := by
  refine ⟨IsOpenImmersion.lift V.ι β ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι]
  have : β ⁻¹ᵁ V = ⊤ := (IsLocalRing.closed_point_mem_iff).mp h
  exact (this.ge (Set.mem_univ x) : x ∈ β ⁻¹ᵁ V)
end GlobalTheory.ZJ.CubeGen
