-- Prove2me | solution 2 for GlobalTheory.TraceOrth.finite_tors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:24:52.245292+00:00
-- url     : https://prove2.me/submissions/92b1c89e-9e43-4038-8958-eb3964632e6e

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_43.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructure
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_14.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTraceOrthogonality
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_TorsionRat_comp_injective
import Theorems.hex_02.hex_75.Thm_GlobalTheory_TorsionRat_exists_enum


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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {K : Type} [Field K] {x x' : Sp K ⟶ Xo.X}
namespace GlobalTheory.TraceOrth
theorem _root_.solution (x : Sp K ⟶ Xo.X) {M : ℕ} (hM : 0 < M) :
    Finite {w : Over.mk x ⟶ Xo.univ.t.G // w ^ M = 1} := by
  let ψ : K →+* AlgebraicClosure K := algebraMap _ _
  let g : ptO Xo (spMap ψ ≫ x) ⟶ ptO Xo x := Over.homMk (spMap ψ) rfl
  obtain ⟨J, _, hJ⟩ := TorsionRat.exists_enum Xo hM
  obtain ⟨u, -, hu⟩ := hJ _ (spMap ψ ≫ x)
  choose j hj using fun w : {w : Over.mk x ⟶ Xo.univ.t.G // w ^ M = 1} =>
    (hu (g ≫ w.1)).1 (by rw [← MonObj.comp_pow, w.2, MonObj.comp_one])
  exact Finite.of_injective j fun a b h =>
    Subtype.ext (TorsionRat.comp_injective ψ g rfl (by rw [← hj, ← hj, h]))
end GlobalTheory.TraceOrth
