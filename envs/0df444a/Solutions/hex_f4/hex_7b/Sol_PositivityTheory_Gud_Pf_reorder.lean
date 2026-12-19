-- Prove2me | solution 1 for PositivityTheory.Gud.Pf.reorder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T09:36:49.100988+00:00
-- url     : https://prove2.me/submissions/8865d655-4486-4095-b514-37a4384d4393

import Mathlib
import Definitions.hex_09.hex_fe.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_AddOneLeOfPrecedes
import Definitions.hex_f8.hex_46.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentProductEquivalence_CsReorderord
import Definitions.hex_55.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnitaryDualGLOfTwo
import Definitions.hex_a7.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ConjDual
import Definitions.hex_e8.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LanglandsQuotientOfSpehTypeProductIsL
import Definitions.hex_ec.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PReorder
import Theorems.hex_61.hex_d0.Thm_GlobalTheory_LocGL_UnitaryOrder_add_one_le_of_precedes
import Theorems.hex_ed.hex_d2.Thm_GlobalTheory_RgGu_Holds_lUnlinkedComm_holds
import Theorems.hex_08.hex_a7.Thm_GlobalTheory_isLSeg_nu
import Theorems.hex_c5.hex_b8.Thm_P2M_PositivityTheory_RgGu_NR_ConjDual_irrAdm__ea9a1537800d
import Theorems.hex_c4.hex_8e.Thm_PositivityTheory_PfEss_Zc2_cs_reorderord
import Theorems.hex_04.hex_da.Thm_PositivityTheory_UdReth2_add_one_le_of_precedes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open PositivityTheory PositivityTheory.Gud PositivityTheory.Gud.Pf
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Gud.Pf
theorem _root_.solution {h N : ℕ} (δ : Fin h → IrrGL k) (Δ : Fin h → Segment k) (s : Fin h → ℝ)
    (hL : ∀ j, IsLSeg (Δ j) (δ j).rep) (hc : ∀ j, PositivityTheory.UdReth2.IsCentred (Δ j)) (hs : ∀ j, |s j| < 1 / 2)
    (σ : Equiv.Perm (Fin h)) (hd : ∑ j, ((δ j).nu (s j)).1 = N) (hd' : ∑ j, ((δ (σ j)).nu (s (σ j))).1 = N) :
    Nonempty ((prodIrr (fun j => (δ j).nu (s j)) hd).Equiv (prodIrr (fun j => (δ (σ j)).nu (s (σ j))) hd')) := by
  have hnp : ∀ i j, ¬ ((Δ i).nu ((s i : ℝ) : ℂ)).Precedes ((Δ j).nu ((s j : ℝ) : ℂ)) := by
    intro i j hp
    have h1 := PositivityTheory.UdReth2.add_one_le_of_precedes (Δ i) (Δ j) (hc i) (hc j) (s i) (s j) hp
    have := hs i
    have := hs j
    rw [abs_lt] at *
    linarith
  exact PositivityTheory.PfEss.Zc2.cs_reorderord PositivityTheory.RgGu.NR.ConjDual.irrAdm' (GlobalTheory.RgGu.Holds.lUnlinkedComm_holds k)
    (fun j => (Δ j).nu ((s j : ℝ) : ℂ)) σ (fun j => (δ j).nu (s j)) hd hd'
    (fun i j _ => hnp i j) (fun i j _ => hnp (σ i) (σ j)) (fun j => GlobalTheory.isLSeg_nu (hL j) _)
end PositivityTheory.Gud.Pf
