-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisTestSph.intF_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:07:19.270525+00:00
-- url     : https://prove2.me/submissions/44e3e2a4-c8d8-4c29-8665-a1c0fa161658

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_ef.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalTestFunctionExists
import Theorems.hex_0f.hex_52.Thm_GlobalTheory_CompanionTheory_RgEisTestSph_mem_intAd_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap ContDiff Classical nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisTestSph
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix PositivityTheory.RgEis
variable {k : Type} [Field k] [NumberField k]
namespace GlobalTheory.CompanionTheory.RgEisTestSph
theorem _root_.solution {ι : Type} [Fintype ι] (v m : ι → 𝔸[k]) (hv : ∀ i, v i ∈ intAd k)
    (hm : ∀ i, m i ∈ intAd k) (h1 : ∑ i, m i * v i = 1) (t : 𝔸[k]) :
    (∀ i, IntF ((t * v i).2)) ↔ IntF t.2 := by
  constructor
  · intro h
    have ht : t = ∑ i, m i * (t * v i) := by
      rw [show ∑ i, m i * (t * v i) = t * ∑ i, m i * v i by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring, h1, mul_one]
    have htm : t ∈ intAd k := by
      rw [ht]
      exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hm i) ((mem_intAd_iff _).mpr (h i))
    exact (mem_intAd_iff t).mp htm
  · intro h i
    exact (mem_intAd_iff _).mp (Subring.mul_mem _ ((mem_intAd_iff t).mpr h) (hv i))
end GlobalTheory.CompanionTheory.RgEisTestSph
