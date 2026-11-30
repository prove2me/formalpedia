-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_RgEisTestSph_isBounded_q__d21d50483d37
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:04:42.719849+00:00
-- url     : https://prove2.me/submissions/007075c9-b32a-45ff-8f48-d17f0e8fe615

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_ef.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalTestFunctionExists
import Theorems.hex_4c.hex_9e.Thm_P2M_GlobalTheory_CompanionTheory_RgEisTestSph_norm_le_sqrt_q__38ebe3ba5f03
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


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
theorem _root_.solution (c : ℝ) : Bornology.IsBounded {u : mixedSpace k | q₀ u ≤ c} := by
  refine (Metric.isBounded_closedBall (x := (0 : mixedSpace k)) (r := Real.sqrt c)).subset ?_
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_sqrt_q₀ u).trans (Real.sqrt_le_sqrt hu)
end GlobalTheory.CompanionTheory.RgEisTestSph
