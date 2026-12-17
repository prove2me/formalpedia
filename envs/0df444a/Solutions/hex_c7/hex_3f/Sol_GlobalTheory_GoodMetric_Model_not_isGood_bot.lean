-- Prove2me | solution 1 for GlobalTheory.GoodMetric.Model.not_isGood_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:05:32.672744+00:00
-- url     : https://prove2.me/submissions/2c338fac-e499-4b34-8762-2df62758ebab

import Mathlib
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothOfAlgClosedUnif
import Definitions.hex_8f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGradedLineDivisorsFullFlag
import Definitions.hex_9e.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointThree_9b6de36c8751b777
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory MvPolynomial
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.Model
namespace GlobalTheory.GoodMetric.Model
theorem _root_.solution {F : Type} [Field F] {σ : F →+* ℂ} {X : Var F} {ι : Type} {m : ι → ℕ} (E : Fr (ratOf X) m 0)
    (H : Mat m X.Fn → CxPts X.str σ → Mat m ℂ) (y : CxPts X.str σ) : ¬ IsGood E ⊥ H := fun h => by
  have hb (z : CxPts X.str σ) : z ∉ ptsIn X.str σ ⊥ := fun hz => mem_ptsIn.1 hz
  obtain ⟨e, S, -, hy, -, h4, -⟩ := h y (hb y)
  have hd : Dense (⋂ a : Fin X.dim, {v : V X.dim | v a ≠ 0}) := by
    refine dense_iInter_of_isOpen (fun a => isOpen_ne_fun (by fun_prop) continuous_const) fun a => ?_
    exact (dense_compl_singleton (0 : ℂ)).preimage (PiLp.isOpenMap_apply 2 _ a)
  obtain ⟨v, hv, hv'⟩ := hd.inter_open_nonempty _ e.open_target ⟨_, e.map_source hy⟩
  obtain ⟨a, -, ha⟩ := (h4 _ (e.map_target hv)).1 (hb _)
  rw [e.right_inv hv] at ha
  exact Set.mem_iInter.1 hv' a ha
end GlobalTheory.GoodMetric.Model
