-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealWeil.Fr_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:33:33.26455+00:00
-- url     : https://prove2.me/submissions/038d4507-26d5-43da-8c5f-0c52b8cbdb5e

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_f2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierTransformMatrixSpaceInvolution
import Definitions.hex_67.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilRepresentationHypothesis
import Theorems.hex_d5.hex_75.Thm_GlobalTheory_CompanionTheory_RealWeil_const_mem
import Theorems.hex_ea.hex_65.Thm_GlobalTheory_CompanionTheory_RealWeil_dil_mem
import Theorems.hex_a5.hex_62.Thm_GlobalTheory_CompanionTheory_RealWeil_Fr_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Ad3.K Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealWeil
open Filter Topology
open scoped FourierTransform
namespace GlobalTheory.CompanionTheory.RealWeil
theorem _root_.solution {Φ : ℂ → ℂ} (hΦ : Φ ∈ SchC) : Fr Φ ∈ SchC := by
  obtain ⟨f, rfl⟩ := hΦ
  have e : Fr ⇑f = fun z => 2 * 𝓕 (⇑f) (((-2 : ℝ) : ℂ) * z) := funext (Fr_eq _)
  rw [e]
  exact const_mem 2 (dil_mem (by norm_num) ⟨(𝓕 f : SchwartzMap ℂ ℂ), SchwartzMap.fourier_coe f⟩)
end GlobalTheory.CompanionTheory.RealWeil
