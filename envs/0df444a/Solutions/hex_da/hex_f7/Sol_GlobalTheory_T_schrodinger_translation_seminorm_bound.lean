-- Prove2me | solution 1 for GlobalTheory.T.schrodinger_translation_seminorm_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:17:20.171567+00:00
-- url     : https://prove2.me/submissions/a3fa9542-6105-469b-b102-44b6b5d3c8be

import Mathlib
import Definitions.hex_f0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerTranslationSeminormBound
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_a9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerTranslationSeminormBoundStatement
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_cc.hex_60.Thm_GlobalTheory_SchrGrowth_schrF_seminorm_growth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (P : V → V → ℝ), GlobalTheory.ArchUniq.IsPairing P → ∀ (s₀ : Finset (ℕ × ℕ)), ∃ (M : ℕ) (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ (w : V × V) (h : 𝓢(V, ℂ)), ∃ g : 𝓢(V, ℂ), ⇑g = GlobalTheory.ArchUniq.schrF P w ⇑h ∧ (s₀.sup (schwartzSeminormFamily ℂ V ℂ)) g ≤ C * (1 + ‖w‖) ^ M * (s.sup (schwartzSeminormFamily ℂ V ℂ)) h := by
  first | exact @GlobalTheory.SchrGrowth.schrF_seminorm_growth | exact GlobalTheory.SchrGrowth.schrF_seminorm_growth | (intros; apply GlobalTheory.SchrGrowth.schrF_seminorm_growth <;> assumption)
end _root_.GlobalTheory.T
