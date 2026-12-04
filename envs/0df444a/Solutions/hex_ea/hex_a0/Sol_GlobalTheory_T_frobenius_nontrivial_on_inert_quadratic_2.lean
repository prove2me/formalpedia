-- Prove2me | solution 2 for GlobalTheory.T.frobenius_nontrivial_on_inert_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:30:00.003538+00:00
-- url     : https://prove2.me/submissions/212315ad-ff3f-4a8e-8229-2af6e4ae5a2b

import Mathlib
import Definitions.hex_b6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusNontrivialOnInertQuadratic
import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_bd.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusNontrivialOnInertQuadraticStatement
import Theorems.hex_d1.hex_e1.Thm_GlobalTheory_frobenius_moves_quadratic_subfield_of_inert


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (M : Subfield E) (p : ℕ) (Q : HeightOneSpectrum (𝓞 E)) (φ : E ≃ₐ[ℚ] E), p.Prime → Module.finrank ℚ M = 2 → (Ideal.span {((p : ℕ) : 𝓞 M)}).IsPrime → ((p : ℕ) : 𝓞 E) ∈ Q.asIdeal → (∀ x : 𝓞 E, φ • x - x ^ p ∈ Q.asIdeal) → ∃ x ∈ M, φ x ≠ x := by
  first | exact @GlobalTheory.frobenius_moves_quadratic_subfield_of_inert | exact GlobalTheory.frobenius_moves_quadratic_subfield_of_inert | (intros; apply GlobalTheory.frobenius_moves_quadratic_subfield_of_inert <;> assumption)
end _root_.GlobalTheory.T
