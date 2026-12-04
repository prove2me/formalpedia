-- Prove2me | solution 1 for GlobalTheory.T.norm_from_kummer_unramified_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:32:58.275746+00:00
-- url     : https://prove2.me/submissions/d5ba8612-a21f-428d-ba02-a1885f5400aa

import Mathlib
import Definitions.hex_1e.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFromKummerUnramifiedUnit
import Definitions.hex_68.hex_91.Def_GroundTheory_LocalFields_MainTheorem
import Definitions.hex_6b.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFromKummerUnramifiedUnitStatement
import Theorems.hex_53.hex_bc.Thm_GlobalTheory_CompanionTheory_LocalField_exists_norm_fixedField_ker_eq_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (N : ℕ), N ≠ 0 → ∀ ξ : Ω, IsPrimitiveRoot ξ (Nat.card 𝓀[K] ^ N - 1) → ∀ ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod N), IsOpen (ψ.ker : Set (Ω ≃ₐ[K] Ω)) → (∀ g : Ω ≃ₐ[K] Ω, g ξ = ξ → ψ g = 1) → ∀ U : Kˣ, GroundTheory.LocalField.ord (U : K) = 0 → ∃ y : IntermediateField.fixedField ψ.ker, Algebra.norm K y = (U : K) := by
  first | exact @GlobalTheory.CompanionTheory.LocalField.exists_norm_fixedField_ker_eq_unit | exact GlobalTheory.CompanionTheory.LocalField.exists_norm_fixedField_ker_eq_unit | (intros; apply GlobalTheory.CompanionTheory.LocalField.exists_norm_fixedField_ker_eq_unit <;> assumption)
end _root_.GlobalTheory.T
