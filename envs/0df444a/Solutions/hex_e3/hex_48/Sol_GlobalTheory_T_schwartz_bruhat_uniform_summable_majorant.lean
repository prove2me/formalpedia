-- Prove2me | solution 1 for GlobalTheory.T.schwartz_bruhat_uniform_summable_majorant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:38.656696+00:00
-- url     : https://prove2.me/submissions/c9b2b642-1757-49d4-bcc0-c7f5ca1c72de

import Mathlib
import Definitions.hex_8f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatUniformSummableMajorant
import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
import Definitions.hex_83.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatUniformSummableMajorantStatement
import Theorems.hex_ec.hex_1b.Thm_GlobalTheory_CompanionTheory_EisRk1Bound_exists_summable_bound_theta2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.EisRk1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2 GroundTheory.Automorphic.GodementSection IdeleGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type _} [Field K] [NumberField K], ∀ {F : (Fin 2 → 𝔸[K]) → ℂ} (hF : F ∈ schwartzBruhat2 K) {C : Set (GL (Fin 2) 𝔸[K])} (hC : IsCompact C), ∃ u : (Fin 2 → K) → ℝ, Summable u ∧ ∀ h ∈ C, ∀ ξ : Fin 2 → K,
      ‖F ((fun i ↦ algebraMap K 𝔸[K] (ξ i)) ᵥ* (h : Matrix (Fin 2) (Fin 2) 𝔸[K]))‖ ≤ u ξ := by
  first | exact @GlobalTheory.CompanionTheory.EisRk1Bound.exists_summable_bound_theta2 | exact GlobalTheory.CompanionTheory.EisRk1Bound.exists_summable_bound_theta2 | (intros; apply GlobalTheory.CompanionTheory.EisRk1Bound.exists_summable_bound_theta2 <;> assumption)
end _root_.GlobalTheory.T
