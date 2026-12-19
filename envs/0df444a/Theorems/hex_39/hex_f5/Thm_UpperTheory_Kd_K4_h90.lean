-- Prove2me | Theorems.hex_39.hex_f5.Thm_UpperTheory_Kd_K4_h90
-- name    : UpperTheory.Kd.K4.h90
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T17:36:27.534219+00:00
-- url     : https://prove2.me/theorems/39f5c280-281c-5b09-97c9-7ff276f03278
-- title:
--   K4: h90
-- statement:
--   The K4 construction uses the h90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/GamMono.lean#L142-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/GamMono.lean#L142-L320

import Definitions.hex_da.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_LUnH
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_85.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecialLinearGroupIntMapZmodSurjective
import Definitions.hex_88.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_GamMono
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.Kd.K4 Polynomial
open scoped Matrix MatrixGroups

theorem UpperTheory.Kd.K4.h90 :
    ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), ∀ (H : Subgroup SL(2, ℤ)) (M L m : ℕ) (a : X.Kˣ), 0 < M → 0 < m → L.Prime → CongruenceSubgroup.Gamma M ≤ H → -1 ∉ H → InvH X H m a → ∀ v N : ℕ, 0 < N → Nat.Coprime L N →
      ∃ z : SL(2, ℤ), -z ∈ CongruenceSubgroup.Gamma (L ^ v) ∧ z ∈ CongruenceSubgroup.Gamma N ∧ (∀ γ : SL(2, ℤ), γ * z * γ⁻¹ * z⁻¹ ∈ H) ∧
        (∀ γ : SL(2, ℤ), X.sl (ofSL (γ * z)) (a : X.K) = X.sl (ofSL (z * γ)) (a : X.K)) ∧
        ∃ f ∈ lev X H, ∃ h : X.K, h ≠ 0 ∧ (a : X.K) / X.sl (ofSL z) (a : X.K) = f * h ^ m := by sorry
