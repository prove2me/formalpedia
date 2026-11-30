-- Prove2me | solution 1 for GlobalTheory.PlaceInt.ShiftPf.addV_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:36:43.433708+00:00
-- url     : https://prove2.me/submissions/7491d77e-71c0-4dca-92eb-2fc051c5e89c

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpecStatement
import Definitions.hex_9c.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MaximalIdealFormalPointsFormModuleStatement
import Definitions.hex_0e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLawsStatement
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupTranslateAutomorphismAndMatrixKernel
import Theorems.hex_c8.hex_17.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_cpt
import Theorems.hex_2e.hex_fe.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_cpt
import Theorems.hex_61.hex_b3.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_addV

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
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.ShiftPf
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
variable {d : ℕ} {O : Type} [CommRing O] [StarRing O]
namespace GlobalTheory.PlaceInt.ShiftPf
theorem _root_.solution (F : Fin d → PS V 2 d) {α β δ : Fin d → V} (hα : Small α) (hβ : Small β)
    (h : (cpt δ : Pt V 0 d) = addV F (cpt α) (cpt β)) (n : ℕ) :
    (cpt δ : Pt V n d) = addV F (cpt α) (cpt β) := by
  let c : Fin 0 → Pt V n d := fun b => b.elim0
  have hc : Sm c := fun b => b.elim0
  rw [← evV_cpt hc δ, h, evV_addV F hc (sm_cpt hα) (sm_cpt hβ), evV_cpt hc α, evV_cpt hc β]
end GlobalTheory.PlaceInt.ShiftPf
