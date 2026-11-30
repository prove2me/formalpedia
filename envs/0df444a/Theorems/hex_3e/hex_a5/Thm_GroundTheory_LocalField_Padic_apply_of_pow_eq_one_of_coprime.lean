-- Prove2me | Theorems.hex_3e.hex_a5.Thm_GroundTheory_LocalField_Padic_apply_of_pow_eq_one_of_coprime
-- name    : GroundTheory.LocalField.Padic.apply_of_pow_eq_one_of_coprime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:13:11.674202+00:00
-- url     : https://prove2.me/theorems/3ea5bc40-c043-5e5c-a811-aac4482e6d63
-- title:
--   Padic: apply of pow eq one of coprime
-- statement:
--   The Padic construction uses the apply of pow eq one of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ExplicitQp.lean#L385-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ExplicitQp.lean#L385-L410

import Mathlib
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup
open GroundTheory.LocalField.Padic
variable (p : ℕ) [hp : Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω] [IsSepClosure ℚ_[p] Ω]

theorem GroundTheory.LocalField.Padic.apply_of_pow_eq_one_of_coprime (x : ℚ_[p]ˣ) (u : ℤ_[p]ˣ) (r : ℤ)
    (hx : (x : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ r) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : (σ : TopologicalAbelianization (Ω ≃ₐ[ℚ_[p]] Ω)) = localReciprocityLimit ℚ_[p] Ω x)
    {m : ℕ} (hm : m.Coprime p) {ζ : Ω} (hζ : ζ ^ m = 1) :
    σ ζ = ζ ^ (((ZMod.unitOfCoprime p hm.symm ^ r : (ZMod m)ˣ) : ZMod m)).val := by sorry
