-- Prove2me | solution 1 for GlobalTheory.T.schrodinger_invariant_operator_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:41:33.967881+00:00
-- url     : https://prove2.me/submissions/e1c7b020-afb5-4365-80d6-2dc5546a042e

import Mathlib
import Definitions.hex_07.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerInvariantOperatorBound
import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_04.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerInvariantOperatorBoundStatement
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_52.hex_dd.Thm_GlobalTheory_ArchUniq_rapidDecay_omega_of_invariant
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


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
theorem _root_.solution : ∀ {V V₁ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] (P : V → V → ℝ), GlobalTheory.ArchUniq.IsPairing P →
    ∀ (T : SchwartzMap V ℂ →L[ℂ] SchwartzMap V₁ ℂ) {ι : Type} [Fintype ι] (U : ι → V × V),
    (∀ (j : ι) (s : ℝ) (f g : SchwartzMap V ℂ), ⇑g = GlobalTheory.ArchUniq.schrF P (s • U j) ⇑f → T g = T f) →
    ∀ (a n : ℕ), ∃ M : ℕ, ∀ N : ℕ, ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), ∀ (w : V × V) (h g : SchwartzMap V ℂ),
      ⇑g = GlobalTheory.ArchUniq.schrF P w ⇑h →
      (1 + ∑ j, |GlobalTheory.ArchUniq.omega P w (U j)|) ^ N * SchwartzMap.seminorm ℂ a n (T g) ≤
        C * (1 + ‖w‖) ^ M * (s.sup (schwartzSeminormFamily ℂ V ℂ)) h := by
  first | exact @GlobalTheory.ArchUniq.rapidDecay_omega_of_invariant | exact GlobalTheory.ArchUniq.rapidDecay_omega_of_invariant | (intros; apply GlobalTheory.ArchUniq.rapidDecay_omega_of_invariant <;> assumption)
end _root_.GlobalTheory.T
