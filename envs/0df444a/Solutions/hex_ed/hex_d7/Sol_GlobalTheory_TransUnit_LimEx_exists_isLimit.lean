-- Prove2me | solution 1 for GlobalTheory.TransUnit.LimEx.exists_isLimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:25:13.761002+00:00
-- url     : https://prove2.me/submissions/24908314-97d2-4163-807c-3477a81e812e

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_fd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetFramesDifferByUnitEachOrder
import Definitions.hex_77.hex_46.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPowerSeriesLimitOfCompatibleJetPoints
import Theorems.hex_d1.hex_3f.Thm_GlobalTheory_TransUnit_LimEx_exists_limit_hom
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.TransUnit
open GlobalTheory GlobalTheory.TransUnit GlobalTheory.TransUnit.LimEx
variable {V : Type} [CommRing V] {κ : Type} [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.TransUnit.LimEx
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsLocalRing V] (G : Over (Sp V)) (d : ℕ)
    (x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ G),
    (∀ m, Formalism.L2.Pj.homAt (𝟙 (Sp V))
      (jetTrunc : Jet V (Fin 1 × Fin d) (m + 1) →ₐ[V] Jet V (Fin 1 × Fin d) m) ≫ x (m + 1) = x m) →
    ∃ X : limO V d 1 ⟶ G, IsLimit x X := by
  intro V _ _ G d x hx
  obtain ⟨g, hg, hg'⟩ := exists_limit_hom (V := V) (κ := Fin 1 × Fin d) G.hom (fun m => (x m).left)
    (fun m => congrArg CommaMorphism.left (hx m))
    (fun m => (Over.w (x m)).trans (Category.comp_id _))
  exact ⟨Over.homMk g (hg.trans (Category.comp_id _).symm), fun m => Over.OverMorphism.ext (hg' m)⟩
end GlobalTheory.TransUnit.LimEx
