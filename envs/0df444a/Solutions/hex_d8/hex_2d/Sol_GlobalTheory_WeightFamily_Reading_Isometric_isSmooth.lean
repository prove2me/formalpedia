-- Prove2me | solution 1 for GlobalTheory.WeightFamily.Reading.Isometric.isSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:21:11.021811+00:00
-- url     : https://prove2.me/submissions/c735cd17-8112-4e11-a514-89caa688f837

import Mathlib
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_b9.hex_1b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatLocA
import Definitions.hex_fe.hex_b9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_DerivDerivNonposOfIsLocalMax
import Definitions.hex_b0.hex_bc.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_OfRealNormSqSumMul
import Definitions.hex_b3.hex_b5.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_LogNormSq
import Definitions.hex_ce.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictPosOfExists
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_50.hex_15.Thm_GlobalTheory_CxPts_rv_ne_zero
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff
open GlobalTheory
open CxPts
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ}
open GlobalTheory.WeightFamily GlobalTheory.WeightFamily.Reading
variable [SmoothOfRelativeDimension D p] {R : AnRead p σ D} {κ : Type} [Fintype κ] [DecidableEq κ]
  [T2Space (CxPts p σ)] [SecondCountableTopology (CxPts p σ)] {F : WeightFamily R κ} {B : LB Y}
  {m : Option κ → ℤ} {r : F.Reading B m} {φ : Weight p σ B}
namespace GlobalTheory.WeightFamily.Reading
namespace Isometric
theorem _root_.solution (h : r.Isometric φ) : φ.IsSmooth R := fun i =>
  AnRead.smoothOn_of_cover (fun c => (F.atlas.chart c).open_source)
    (fun y _ => ⟨_, F.atlas.mem_pick y⟩) fun c => by
    have hS := (F.atlas.chart c).open_source.inter (isOpen_ptsIn (p := p) (σ := σ) (B.U i))
    have h₁ : R.SmoothOn (F.atlas.chart c).source (F.atlas.ph m c) := fun j =>
      ContDiffOn.sum (f := fun o v => m o * F.ph₀ o c ((R.chart j).e.symm v)) fun o _ =>
        contDiffOn_const.mul (by
          rcases o with _ | a
          · exact ((F.smoothK c.2.1).mono (fun _ => mem_K) j).add
              ((AnRead.holoOn_ev_of_subset _ fun _ hz =>
                mem_ptsIn_inf.2 ⟨mem_U hz, mem_K hz⟩).smoothOn_log (F.atlas.chart c).open_source
                (fun _ hz => rv_ne_zero _ _ (mem_U hz) (mem_K hz)) j)
          · exact (F.smooth a _).mono (fun _ hz => mem_L hz a) j)
    rw [inter_comm]
    exact AnRead.SmoothOn.congr
      (f := fun z => F.atlas.ph m c z - Real.log (‖r.u c i z‖ ^ 2))
      (fun j => (h₁.mono inter_subset_left j).sub
        ((r.holo c i).smoothOn_log hS (fun z hz => r.ne c i z hz.1 hz.2) j))
      fun z hz => eq_sub_of_add_eq (h c i z hz.1 hz.2).symm
end Isometric
end GlobalTheory.WeightFamily.Reading
