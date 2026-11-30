-- Prove2me | solution 1 for GlobalTheory.PlaceInt.ShiftPf.shift_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:30:31.228129+00:00
-- url     : https://prove2.me/submissions/b2831120-c474-4654-b0b5-264e2c6a6eef

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpecStatement
import Definitions.hex_9c.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MaximalIdealFormalPointsFormModuleStatement
import Definitions.hex_0e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLawsStatement
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupTranslateAutomorphismAndMatrixKernel
import Theorems.hex_79.hex_fb.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_pt
import Theorems.hex_ba.hex_dd.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_id
import Theorems.hex_5b.hex_b5.Thm_GlobalTheory_PlaceInt_ShiftPf_cpt_zero
import Theorems.hex_f2.hex_62.Thm_GlobalTheory_PlaceInt_MatAct_sm_pt
import Theorems.hex_cb.hex_4d.Thm_GlobalTheory_T_maximal_ideal_formal_points_form_module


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
theorem _root_.solution (B : FB V d O) {n : ℕ} (f : PS V n d) : shift B.G.F 0 f = f := by
  have e : (fun b => addV B.G.F (pt V d b) (cpt ((0 : Fin n → Fin d → V) b))) = fun b => pt V d b := by
    funext b
    have h1 : (cpt ((0 : Fin n → Fin d → V) b) : Pt V n d) = 0 := cpt_zero
    rw [h1]
    exact (GlobalTheory.T.maximal_ideal_formal_points_form_module V d O B n (pt V d b) (pt V d b) (pt V d b) (sm_pt b) (sm_pt b) (sm_pt b)).2.2.2.1
  show evV _ f = f
  rw [e]
  exact evV_id f
end GlobalTheory.PlaceInt.ShiftPf
