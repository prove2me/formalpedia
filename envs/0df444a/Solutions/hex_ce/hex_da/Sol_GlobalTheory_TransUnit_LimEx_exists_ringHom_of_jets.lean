-- Prove2me | solution 1 for GlobalTheory.TransUnit.LimEx.exists_ringHom_of_jets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:57:55.005572+00:00
-- url     : https://prove2.me/submissions/55504177-71dd-4f21-bba6-1025336d9c3f

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_fd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetFramesDifferByUnitEachOrder
import Definitions.hex_77.hex_46.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPowerSeriesLimitOfCompatibleJetPoints
import Theorems.hex_6f.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_exists_ps_of_jets
import Theorems.hex_bd.hex_f2.Thm_GlobalTheory_FrameBiextId_ps_ext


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
theorem _root_.solution {A : Type} [CommRing A] (φ : ∀ m, A →+* Jet V κ m)
    (h : ∀ m a, (jetTrunc : Jet V κ (m + 1) →ₐ[V] Jet V κ m) (φ (m + 1) a) = φ m a) :
    ∃ ψ : A →+* MvPowerSeries κ V, ∀ m a, jetA κ m (ψ a) = φ m a := by
  choose f hf using fun a => GermD.exists_ps_of_jets (fun m => φ m a) (fun m => h m a)
  have hf' : ∀ a m, jetA κ m (f a) = φ m a := hf
  have ext : ∀ {p q : MvPowerSeries κ V}, (∀ m, jetA κ m p = jetA κ m q) → p = q :=
    fun hpq => FrameBiextId.ps_ext hpq
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, fun m a => hf' a m⟩
  · exact ext fun m => by rw [hf', map_one, map_one]
  · exact fun a b => ext fun m => by rw [map_mul, hf', hf', hf', map_mul]
  · exact ext fun m => by rw [hf', map_zero, map_zero]
  · exact fun a b => ext fun m => by rw [map_add, hf', hf', hf', map_add]
end GlobalTheory.TransUnit.LimEx
