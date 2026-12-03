-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GenWeilModel.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:21:39.293727+00:00
-- url     : https://prove2.me/submissions/4f9918ff-cb89-447b-af45-92e15f356263

import Mathlib
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_ExistsTwoTorsionWeilDegenerate
import Definitions.hex_70.hex_b4.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_ExistsDimOne
import Definitions.hex_5c.hex_39.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_WeilIsUniqueOfLocal
import Definitions.hex_1c.hex_4c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsOfPolAV
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GenWeilModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.GenWeilModel
theorem _root_.solution {G : Over X} [GrpObj G] {L : LB G.left} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {n : ℕ}
    {e e' : (Over.mk ξ ⟶ G) → (Over.mk ξ ⟶ G) → Ωˣ} (h : GenWeil G L ξ n e) (h' : GenWeil G L ξ n e')
    {x g : Over.mk ξ ⟶ G} (hx : x ^ n = 1) (hg : g ^ n = 1) : e x g = e' x g := by
  let i := algebraMap Ω (AlgebraicClosure Ω)
  let c : (AlgebraicClosure Ω)ˣ := Units.map i.toMonoidHom (e x g)
  have h1 := (h.weil x g hx hg _ i (ext i ≫ x) (ext i ≫ g) c rfl rfl).2 rfl
  have h2 := (h'.weil x g hx hg _ i (ext i ≫ x) (ext i ≫ g) c rfl rfl).1 h1
  exact Units.ext (i.injective h2)
end GlobalTheory.CompanionTheory.Ar.GenWeilModel
