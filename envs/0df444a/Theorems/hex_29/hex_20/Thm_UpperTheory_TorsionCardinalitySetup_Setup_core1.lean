-- Prove2me | Theorems.hex_29.hex_20.Thm_UpperTheory_TorsionCardinalitySetup_Setup_core1
-- name    : UpperTheory.TorsionCardinalitySetup.Setup.core1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:23:08.458817+00:00
-- url     : https://prove2.me/theorems/29208ad5-7a59-5786-9b8a-79d74f348e3c
-- title:
--   Setup: core1
-- statement:
--   The Setup construction uses the core1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L206-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L206-L243

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorEqNsmulOfAdelicNsmulStatement
import Definitions.hex_23.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDvdOfEqNatMulIntegralAdeleAwayFromPStatement
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionEqLatticeVectorAddNsmulStatement
import Definitions.hex_35.hex_d5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TraceIdentityOfTjElement
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_AmpleLocal_kill
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.TorsionCardinalitySetup
variable {R La V P : Type} [CommRing R] [AddCommGroup La] [Module R La] [AddCommGroup V] [Module R V] [Group P]
variable {Λ : Submodule R V} {ι : La →ₗ[R] V} {H₀ U U' J : V →ₗ[R] V} {M : ℕ}

theorem UpperTheory.TorsionCardinalitySetup.Setup.core1 [IsDedekindDomain R] [IsNoetherian R La] (S : Setup Λ ι H₀ U U' J M) (ev : La → P) (act : R → P → P) (Kp : P → Prop)
    (ev_lin : ∀ c x, ev (c • x) = act c (ev x))
    (ev_ker : ∀ x, ev x = 1 → ∃ y, x = M • y)
    (ev_ker' : ∀ y, ev (M • y) = 1)
    (ev_K : ∀ x, Kp (ev x) ↔ ∃ v ∈ Λ, H₀ (U (ι x)) = M • v)
    (K_ev : ∀ g, Kp g → ∃ x, g = ev x)
    (𝔴 𝔟 : Ideal R) [h𝔴 : 𝔴.IsMaximal] (h𝔟 : 𝔟 ≠ ⊥) (s : R) (hs : s ∉ 𝔴)
    (kill : ∀ y ∈ 𝔴, ∀ v ∈ Λ, ∃ v' ∈ Λ, H₀ v' = (s * y) • v)
    (other : ∀ 𝔞 : Ideal R, 𝔞 ⊔ 𝔴 = ⊤ → 𝔟 ≤ 𝔞 → ∀ v ∈ Λ, H₀ v - v ∈ 𝔞 • Λ)
    (g : P) (hg : Kp g) (hb : ∀ b ∈ 𝔟, act b g = 1) : ∀ y ∈ 𝔴, act y g = 1 := by sorry
