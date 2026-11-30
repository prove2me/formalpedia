-- Prove2me | solution 1 for GlobalTheory.nonzeroLocus_secOfPowOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:19:16.910961+00:00
-- url     : https://prove2.me/submissions/fbb8883e-7de2-4ce4-a4af-0c20fb0abb12

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_19.hex_69.Thm_GlobalTheory_nonzeroLocus_inf_powSecFn
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_powSecMk

set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
variable {L : LB X} {l m n : ℕ}
namespace GlobalTheory
theorem _root_.solution (s : (lbPow L 1).Sec) : nonzeroLocus (secOfPowOne s) = nonzeroLocus s := by
  refine SetLike.ext fun y => ?_
  change y ∈ ⨆ i, X.basicOpen (powSecFn s i) ↔ y ∈ nonzeroLocus s
  rw [Opens.mem_iSup]
  constructor
  · rintro ⟨i, hi⟩
    rw [← nonzeroLocus_inf_powSecFn] at hi
    exact (Opens.mem_inf.1 hi).1
  · intro hy
    obtain ⟨J, hJ⟩ := exists_chart_of_mem_nonzeroLocus hy
    refine ⟨J PUnit.unit, ?_⟩
    rw [← nonzeroLocus_inf_powSecFn]
    exact Opens.mem_inf.2 ⟨hy, mem_powChart.1 hJ⟩
end GlobalTheory
