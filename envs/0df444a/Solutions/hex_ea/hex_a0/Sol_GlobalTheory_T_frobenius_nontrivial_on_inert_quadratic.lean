-- Prove2me | solution 1 for GlobalTheory.T.frobenius_nontrivial_on_inert_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T02:00:53.637529+00:00
-- url     : https://prove2.me/submissions/a6b53826-5033-4aa7-8c35-8b56d41b0ba7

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
theorem solution : ∀ (E : Type) [Field E] [NumberField E] (M : Subfield E) (p : ℕ) (Q : HeightOneSpectrum (𝓞 E)) (φ : E ≃ₐ[ℚ] E), p.Prime → Module.finrank ℚ M = 2 → (Ideal.span {((p : ℕ) : 𝓞 M)}).IsPrime → ((p : ℕ) : 𝓞 E) ∈ Q.asIdeal → (∀ x : 𝓞 E, φ • x - x ^ p ∈ Q.asIdeal) → ∃ x ∈ M, φ x ≠ x := by
  first | exact @GlobalTheory.frobenius_moves_quadratic_subfield_of_inert | (intros; apply GlobalTheory.frobenius_moves_quadratic_subfield_of_inert <;> all_goals assumption)
