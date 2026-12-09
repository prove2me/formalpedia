-- Prove2me | solution 2 for GlobalTheory.HorizontalChange.rat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T17:39:09.836289+00:00
-- url     : https://prove2.me/submissions/346d6149-b88a-40c4-b469-f4d0b0ca9e84

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_b6.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCubicalStatement
import Definitions.hex_30.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartTransitionHolomorphic
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_bc.hex_5b.Thm_GlobalTheory_PPAS_IsHodge_flat
import Theorems.hex_aa.hex_0a.Thm_GlobalTheory_Published_BismutKoehlerTorsionWith_flat
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov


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
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0 dflat herm flat flatOf FlatFormProps)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.HorizontalChange
namespace GlobalTheory.HorizontalChange
theorem _root_.solution {J : Type} [Fintype J] (x : J → ℝ) :
    (∀ i, ∃ r : ℚ, x i = r) ↔ ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ n : ℤ, (N • x) i = n := by
  constructor
  · intro h
    choose r hr using h
    refine ⟨∏ i, (r i).den, Finset.prod_pos fun i _ => (r i).pos, fun i => ?_⟩
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun i => (r i).den) (Finset.mem_univ i)
    refine ⟨(r i).num * m, ?_⟩
    have := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num (r i))
    push_cast at this
    rw [hm, Pi.smul_apply, hr, nsmul_eq_mul]
    push_cast
    rw [← this]
    ring
  · rintro ⟨N, hN, h⟩ i
    obtain ⟨n, hn⟩ := h i
    refine ⟨n / N, ?_⟩
    have : (N : ℝ) ≠ 0 := by positivity
    rw [Pi.smul_apply, nsmul_eq_mul] at hn
    push_cast
    rw [← hn]
    field_simp
end GlobalTheory.HorizontalChange
