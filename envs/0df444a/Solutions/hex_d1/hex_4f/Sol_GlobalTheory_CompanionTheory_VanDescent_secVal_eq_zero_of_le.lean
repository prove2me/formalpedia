-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.VanDescent.secVal_eq_zero_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:21:04.086495+00:00
-- url     : https://prove2.me/submissions/72fc6ea3-230b-4f1a-a1ff-cff89a6e3074

import Mathlib
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NoCommonZeroCombVal
import Definitions.hex_61.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsResidueEval
import Definitions.hex_c2.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LinIndepDescent
import Definitions.hex_d6.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexSectionFiniteCombination
import Theorems.hex_77.hex_ea.Thm_GlobalTheory_CxPts_ev_of_notMem
import Theorems.hex_0a.hex_85.Thm_GlobalTheory_CxPts_secVal_apply
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CxPts
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.VanDescent
namespace GlobalTheory.CompanionTheory.VanDescent
theorem _root_.solution {F : Type} [Field F] {Y : Scheme.{0}} {p : Y ⟶ Sp F} {σ : F →+* ℂ}
    {B : LB Y} {O : Y.Opens} (s : B.Sec) (hs : nonzeroLocus s ≤ O) (i : B.ι) (y : CxPts p σ)
    (hy : y ∉ ptsIn p σ O) : secVal p σ s i y = 0 := by
  by_contra h
  by_cases hi : y ∈ ptsIn p σ (B.U i)
  · exact hy (ptsIn_mono hs ((secVal_ne_zero_iff s hi).1 h))
  · exact h (by rw [secVal_apply]; exact ev_of_notMem hi _)
end GlobalTheory.CompanionTheory.VanDescent
