-- Prove2me | solution 1 for GlobalTheory.PlaceInt.ShiftPf.mem_kerM_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:13:43.683079+00:00
-- url     : https://prove2.me/submissions/92a080e1-c3be-4237-9c5a-e57c872ea692

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpecStatement
import Definitions.hex_9c.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MaximalIdealFormalPointsFormModuleStatement
import Definitions.hex_0e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLawsStatement
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupTranslateAutomorphismAndMatrixKernel
import Theorems.hex_3b.hex_de.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_X
import Theorems.hex_bc.hex_be.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_pt
import Theorems.hex_c8.hex_17.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_cpt
import Theorems.hex_b8.hex_c6.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_zero
import Theorems.hex_55.hex_58.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_comp
import Theorems.hex_79.hex_fb.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_pt
import Theorems.hex_2f.hex_ea.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_zero
import Theorems.hex_2e.hex_fe.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_cpt
import Theorems.hex_11.hex_84.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_matV
import Theorems.hex_98.hex_6d.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_matV
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_PlaceInt_ShiftPf_matV_zero
import Theorems.hex_77.hex_1b.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_shift
import Theorems.hex_8b.hex_79.Thm_GlobalTheory_PlaceInt_ShiftPf_germSubstZero_formalGroupTranslate_point
import Theorems.hex_d3.hex_48.Thm_GlobalTheory_PlaceInt_MatAct_evV_matV
import Theorems.hex_f2.hex_62.Thm_GlobalTheory_PlaceInt_MatAct_sm_pt
import Theorems.hex_c4.hex_03.Thm_GlobalTheory_T_formalModuleMatrixApplyPoints_action_laws
import Theorems.hex_cb.hex_4d.Thm_GlobalTheory_T_maximal_ideal_formal_points_form_module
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
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.ShiftPf
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
variable {d : ℕ} {O : Type} [CommRing O] [StarRing O]
namespace GlobalTheory.PlaceInt.ShiftPf
theorem _root_.solution (B : FB V d O) {n : ℕ} (p : Matrix (Fin n) (Fin n) O) {α : Fin n → Fin d → V}
    (hα : ∀ b, Small (α b)) : α ∈ kerM B p ↔ ∀ f, shift B.G.F α (pullM B p f) = pullM B p f := by
  have hA := sm_shift B hα
  have hP : Sm (fun j => (pt V d j : Pt V n d)) := fun j => sm_pt j
  have h0 : Sm (0 : Fin n → Pt V 0 d) := fun _ => sm_zero
  have e5 : ∀ b i, evV (fun b => addV B.G.F (pt V d b) (cpt (α b)))
      (matV B p (fun j => pt V (n := n) d j) b i)
      = matV B p (fun b => addV B.G.F (pt V d b) (cpt (α b))) b i :=
    (GlobalTheory.T.formalModuleMatrixApplyPoints_action_laws V d O B n n p p _ _ (fun b i => hA b i) (fun b i => hA b i)).2.2.2.2.1
  have hM : ∀ f, shift B.G.F α (pullM B p f) =
      evV (matV B p (fun b => addV B.G.F (pt V d b) (cpt (α b)))) f := by
    intro f
    show evV _ (evV _ f) = _
    rw [evV_comp (sm_matV B p hP) hA]
    exact congrArg (fun a => evV a f) (funext fun b => funext fun i => e5 b i)
  unfold kerM
  rw [Set.mem_setOf_eq]
  constructor
  · rintro ⟨-, hk⟩ f
    let c : Fin 0 → Pt V n d := fun b => b.elim0
    have hc : Sm c := fun b => b.elim0
    have hx : Sm (fun j => (cpt (α j) : Pt V 0 d)) := fun j => sm_cpt (hα j)
    have e := evV_matV B p hx hc
    have eL : (fun b i => evV c (matV B (m := 0) p (fun j => cpt (α j)) b i)) = 0 := by
      rw [hk]
      exact funext fun b => funext fun i => evV_zero hc
    have eR : (fun b i => evV c ((cpt (α b) : Pt V 0 d) i)) = fun j => (cpt (α j) : Pt V n d) :=
      funext fun b => evV_cpt hc (α b)
    rw [eL, eR] at e
    have e3 : matV B p (fun b => addV B.G.F (pt V d b) (cpt (α b)))
        = fun b => addV B.G.F (matV B p (fun j => pt V d j) b) (matV B p (fun j => (cpt (α j) : Pt V n d)) b) :=
      (GlobalTheory.T.formalModuleMatrixApplyPoints_action_laws V d O B n n p p (fun j => pt V d j) (fun j => cpt (α j)) (fun b i => hP b i)
        (fun b i => sm_cpt (hα b) i)).2.2.1
    rw [hM, e3, ← e]
    show evV _ f = evV _ f
    exact congrArg (fun a => evV a f) (funext fun b =>
      (GlobalTheory.T.maximal_ideal_formal_points_form_module V d O B n _ _ _ (sm_matV B p hP b) (sm_matV B p hP b) (sm_matV B p hP b)).2.2.2.1)
  · intro h
    refine ⟨hα, ?_⟩
    have hMA : matV B p (fun b => addV B.G.F (pt V d b) (cpt (α b))) = matV B p (fun j => (pt V d j : Pt V n d)) := by
      funext b i
      have := h (MvPowerSeries.X (b, i))
      rw [hM] at this
      exact (evV_X (sm_matV B p hA) b i).symm.trans (this.trans (evV_X (sm_matV B p hP) b i))
    have e1 := evV_matV B p hA h0
    have e2 := evV_matV B p hP h0
    have e3 : (fun b i => evV (0 : Fin n → Pt V 0 d) (addV B.G.F (pt V d b) (cpt (α b)) i)) =
        fun j => (cpt (α j) : Pt V 0 d) := germSubstZero_formalGroupTranslate_point B hα
    have e4 : (fun b i => evV (0 : Fin n → Pt V 0 d) ((pt V d b : Pt V n d) i)) = 0 :=
      funext fun b => evV_pt h0 b
    rw [hMA, e2, e4, matV_zero B p, e3] at e1
    exact e1.symm
end GlobalTheory.PlaceInt.ShiftPf
