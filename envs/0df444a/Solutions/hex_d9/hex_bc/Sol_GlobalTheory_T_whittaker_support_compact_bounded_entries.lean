-- Prove2me | solution 1 for GlobalTheory.T.whittaker_support_compact_bounded_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:04:44.410616+00:00
-- url     : https://prove2.me/submissions/ae4d8a39-cc7e-4b14-986b-233e037604de

import Mathlib
import Definitions.hex_47.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSupportCompactBoundedEntries
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_04.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSupportCompactBoundedEntriesStatement
import Theorems.hex_7e.hex_34.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Cpt_support_compact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle), IsStd ψ → ∀ (ν : Fˣ →* ℂˣ) (V' : Submodule ℂ (GL (Fin 2) F → ℂ)), WhittakerModelGL2 ψ ν ν⁻¹ V' → ∀ W₀ ∈ V', ∀ R : ℝ, ∃ C : Set (GL (Fin 2) F), IsCompact C ∧ ∀ z : GL (Fin 2) F, W₀ z ≠ 0 → (∀ i j, (modulus (z.val i j) : ℝ) ≤ R) → (∀ i, (modulus (((z⁻¹ : GL (Fin 2) F).val *ᵥ e1) i) : ℝ) ≤ R) → z ∈ C := by
  first | exact @GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Cpt.support_compact | exact GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Cpt.support_compact | (intros; apply GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Cpt.support_compact <;> assumption)
end _root_.GlobalTheory.T
