-- Prove2me | solution 2 for GlobalTheory.T.integral_gl_reduction_mod_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:54:10.533982+00:00
-- url     : https://prove2.me/submissions/43f7706c-f159-4bcd-8e13-56fce6147222

import Mathlib
import Definitions.hex_ff.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrime
import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrimeStatement
import Theorems.hex_02.hex_b4.Thm_GlobalTheory_exists_GL_redV_of_mem_GLint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (n : ℕ) (P : HeightOneSpectrum (𝓞 E)) (κ : Sp E n ≃ₗ[E] Sp E n), κ ∈ GLint E n P → ∃ h : GL (Fin n) (𝓞 E ⧸ P.asIdeal), ∀ x ∈ stdAt E n P, redV P (κ x) = h.1.mulVec (redV P x) := by
  first | exact @GlobalTheory.exists_GL_redV_of_mem_GLint | exact GlobalTheory.exists_GL_redV_of_mem_GLint | (intros; apply GlobalTheory.exists_GL_redV_of_mem_GLint <;> assumption)
end _root_.GlobalTheory.T
