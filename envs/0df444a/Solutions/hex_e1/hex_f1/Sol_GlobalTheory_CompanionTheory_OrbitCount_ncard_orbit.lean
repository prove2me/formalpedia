-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OrbitCount.ncard_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:19:54.221358+00:00
-- url     : https://prove2.me/submissions/8fa547f6-eba7-4154-a5d0-d0f72ea652fb

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_f7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets
import Theorems.hex_9e.hex_d4.Thm_GlobalTheory_CompanionTheory_OrbitCount_mem_cj
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbitCount
variable {H : Type} [Group H]
variable {Z L : Subgroup H} {Δ M : Subgroup (H × H)}
namespace GlobalTheory.CompanionTheory.OrbitCount
theorem _root_.solution (L B : Subgroup H) (h : H) :
    (MulAction.orbit B (QuotientGroup.mk h : H ⧸ L)).ncard = (B ⊓ cj L h).relIndex B := by
  rw [← MulAction.index_stabilizer, Subgroup.relIndex]
  congr 1
  ext b
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, Subgroup.mem_inf, mem_cj]
  change (QuotientGroup.mk ((b : H) * h) : H ⧸ L) = QuotientGroup.mk h ↔ _
  rw [eq_comm, QuotientGroup.eq]
  have e : h⁻¹ * ((b : H) * h) = h⁻¹ * b * h := by group
  rw [e]
  exact ⟨fun hh => ⟨b.2, hh⟩, fun hh => hh.2⟩
end GlobalTheory.CompanionTheory.OrbitCount
