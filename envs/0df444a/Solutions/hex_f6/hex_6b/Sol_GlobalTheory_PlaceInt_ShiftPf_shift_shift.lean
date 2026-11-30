-- Prove2me | solution 1 for GlobalTheory.PlaceInt.ShiftPf.shift_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:02:31.670501+00:00
-- url     : https://prove2.me/submissions/b5223779-f672-4fb7-aefb-4676db96690d

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpecStatement
import Definitions.hex_9c.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MaximalIdealFormalPointsFormModuleStatement
import Definitions.hex_0e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLawsStatement
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupTranslateAutomorphismAndMatrixKernel
import Theorems.hex_bc.hex_be.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_pt
import Theorems.hex_c8.hex_17.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_cpt
import Theorems.hex_55.hex_58.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_comp
import Theorems.hex_79.hex_fb.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_pt
import Theorems.hex_2e.hex_fe.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_cpt
import Theorems.hex_61.hex_b3.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_addV
import Theorems.hex_d8.hex_6f.Thm_GlobalTheory_PlaceInt_ShiftPf_addV_cpt
import Theorems.hex_77.hex_1b.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_shift
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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
theorem _root_.solution (B : FB V d O) {n : ℕ} {α β δ : Fin n → Fin d → V} (hα : ∀ b, Small (α b)) (hβ : ∀ b, Small (β b))
    (h : ∀ b, (cpt (δ b) : Pt V 0 d) = addV B.G.F (cpt (α b)) (cpt (β b))) (f : PS V n d) :
    shift B.G.F α (shift B.G.F β f) = shift B.G.F δ f := by
  have hA := sm_shift B hα
  have hB := sm_shift B hβ
  have key : (fun j i => evV (fun b => addV B.G.F (pt V d b) (cpt (α b)))
      (addV B.G.F (pt V d j) (cpt (β j)) i)) = fun b => addV B.G.F (pt V d b) (cpt (δ b)) := by
    funext j
    rw [evV_addV B.G.F hA (sm_pt j) (sm_cpt (hβ j)), evV_pt hA j, evV_cpt hA (β j),
      (GlobalTheory.T.maximal_ideal_formal_points_form_module V d O B n (pt V d j) (cpt (α j)) (cpt (β j)) (sm_pt j) (sm_cpt (hα j))
        (sm_cpt (hβ j))).2.2.1,
      ← addV_cpt B.G.F (hα j) (hβ j) (h j) n]
  show evV _ (evV _ f) = evV _ f
  rw [evV_comp hB hA, key]
end GlobalTheory.PlaceInt.ShiftPf
