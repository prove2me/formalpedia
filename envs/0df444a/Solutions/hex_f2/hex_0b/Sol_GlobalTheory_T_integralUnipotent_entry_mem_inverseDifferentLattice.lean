-- Prove2me | solution 1 for GlobalTheory.T.integralUnipotent_entry_mem_inverseDifferentLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:19:12.04694+00:00
-- url     : https://prove2.me/submissions/6399bf74-1572-4a52-8750-1494ce431ecb

import Mathlib
import Definitions.hex_95.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentEntryMemInverseDifferentLattice
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_87.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentEntryMemInverseDifferentLatticeStatement
import Theorems.hex_07.hex_5e.Thm_GlobalTheory_SnMass_VolN_gM_entry_mem_ideLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (k r : ℕ) (J : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E) (Λ : Submodule (𝓞 E) (Fin (2 * r + k + 1) → E)) (P : Matrix (Fin (2 * r + k + 1)) (Fin (r + 1)) E) (f : Matrix (Fin (2 * r + k + 1)) (Fin r) E) (T : F) (A : InfinitePlace E → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (s : Fin r → ℝ), IsVolData σ J Λ P f T A s → ∀ γ ∈ GN (σ : E →+* E) J Λ P, ∀ p : UTr r, (fun w => gM A γ w (eI k r p.1.1) (eI k r p.1.2)) ∈ ideLat (dInv E (r - p.1.1.val) * (dInv E (r - p.1.2.val))⁻¹) (s p.1.1 / s p.1.2) := by
  first | exact @GlobalTheory.SnMass.VolN.gM_entry_mem_ideLat | exact GlobalTheory.SnMass.VolN.gM_entry_mem_ideLat | (intros; apply GlobalTheory.SnMass.VolN.gM_entry_mem_ideLat <;> assumption)
end _root_.GlobalTheory.T
