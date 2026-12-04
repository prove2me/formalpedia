-- Prove2me | solution 1 for GlobalTheory.WeightFamily.Reading.Isometric.topDens_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:41:16.431634+00:00
-- url     : https://prove2.me/submissions/981c70c9-ab00-4db9-8cb8-5dab083e0bb8

import Mathlib
import Definitions.hex_83.hex_ba.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_LintegralBallRpowLtTop
import Definitions.hex_67.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_APrimeI
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NoCommonZeroCombVal
import Definitions.hex_13.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOnEqZeroOfEqOne
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Theorems.hex_68.hex_aa.Thm_GlobalTheory_normSq_mul_exp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5b.hex_1a.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_nsq_eq_chart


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
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff TensorProduct
open MeasureTheory ReciprocityTheory.L2DbarEstimates.Y
open scoped ENNReal
open GlobalTheory
variable {k : Type} [CommRing k] {Y : Scheme.{0}}
open CxPts
variable {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ}
open GlobalTheory.WeightFamily
open AnRead
variable [SmoothOfRelativeDimension D p] {R : AnRead p σ D} {κ : Type} (F : WeightFamily R κ)
variable [Fintype κ]
variable {F} {c c' : F.Idx} {y : CxPts p σ}
variable (F)
variable [DecidableEq κ] [T2Space (CxPts p σ)] [SecondCountableTopology (CxPts p σ)]
open GlobalTheory.WeightFamily.Reading
variable {F} {A B : LB Y} {m m' : Option κ → ℤ} (r : F.Reading B m) {s t : B.ι → CxPts p σ → ℂ}
variable {r}
namespace GlobalTheory.WeightFamily.Reading
namespace Isometric
theorem _root_.solution {φ : Weight p σ B} (h : r.Isometric φ) (K : CanonLB p D)
    {f : (CechPic.tens K.bundle B).ι → CxPts p σ → ℂ} (hf : f ∈ R.holSec (CechPic.tens K.bundle B))
    (hy : y ∈ (F.atlas.chart c).source) : (F.refine.chart c).topDens K φ f y =
      2 ^ D * (F.atlas.nsq (F.atlas.kap + m) (((canon F K).tens r).read f) y *
        Real.exp (F.atlas.ph F.atlas.kap c y)) := by
  have ha := mem_pick K.isLB y
  have hb := mem_pick φ.isLB y
  rw [F.atlas.nsq_eq_chart (isSec_read _ hf) hy, read_eq _ hf.1 hy (i := (_, _))
    (mem_ptsIn_inf.2 ⟨ha, hb⟩), F.atlas.ph_add _ _ _ _ hy, mul_assoc (_ ^ 2), ← Real.exp_add,
    neg_add_rev, neg_add_cancel_right, h c _ y hy hb, AlgChart.topDens,
    ← normSq_mul_exp (r.ne c _ y hy hb)]
  congr 4
  exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_comm _ _))
end Isometric
end GlobalTheory.WeightFamily.Reading
