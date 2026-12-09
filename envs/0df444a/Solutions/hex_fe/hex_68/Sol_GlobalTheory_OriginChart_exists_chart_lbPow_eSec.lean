-- Prove2me | solution 1 for GlobalTheory.OriginChart.exists_chart_lbPow_eSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T20:38:44.796381+00:00
-- url     : https://prove2.me/submissions/b1b33743-5ab0-450f-afba-665a3e1d21aa

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_da.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionIndexCovering
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_21.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cover
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
open GlobalTheory GlobalTheory.OriginChart
namespace GlobalTheory.OriginChart
theorem _root_.solution : ∀ (K'' : Type) [Field K''] (P : Out.PolAV (Sp K'')) (N : ℕ),
    ∃ i₀ : (lbPow P.L N).ι, ⊤ ≤ (eSec P.A) ⁻¹ᵁ (lbPow P.L N).U i₀ := by
  intro K'' _ P N
  obtain ⟨y⟩ : Nonempty (PrimeSpectrum K'') := inferInstance
  have hy : (eSec P.A) y ∈ ⨆ i, P.L.U i := by rw [P.isLB.cover]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
  refine ⟨fun _ => i, fun w _ => ?_⟩
  rw [GlobalTheory.Cartier.lbPow_U]
  have hw : w = y := Subsingleton.elim (α := PrimeSpectrum K'') _ _
  rw [hw]
  exact hi
end GlobalTheory.OriginChart
