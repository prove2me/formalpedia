-- Prove2me | solution 1 for GlobalTheory.TraceOrth.hom_ext_pt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:09:19.66433+00:00
-- url     : https://prove2.me/submissions/037b8a73-31ce-46a3-ae2c-67aba5c7f5b7

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_43.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructure
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_14.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTraceOrthogonality
import Theorems.hex_b6.hex_51.Thm_GlobalTheory_TraceOrth_exists_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.TraceOrth
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {Y : Scheme.{0}} {x x' : Y ⟶ S}
variable {Z : Scheme.{0}} {y : Z ⟶ S} (t : Z ⟶ Y) (h : t ≫ x = y)
omit [GrpObj A]
theorem solution {W : Scheme.{0}} {u v : (Over.mk x ⊗ A).left ⟶ W}
    (H : ∀ (Z : Scheme.{0}) (t : Z ⟶ Y) (a : Over.mk (t ≫ x) ⟶ A), pt t rfl a ≫ u = pt t rfl a ≫ v) : u = v := by
  obtain ⟨t, a, e⟩ := exists_pt (A := A) x
  have := H _ t a
  rwa [e, Category.id_comp, Category.id_comp] at this
