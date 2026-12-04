-- Prove2me | Theorems.hex_25.hex_a6.Thm_GroundTheory_Global_RationalSymbol_localSymbol_apply_of_pow_eq_one_of_coprime
-- name    : GroundTheory.Global.RationalSymbol.localSymbol_apply_of_pow_eq_one_of_coprime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:28:30.973761+00:00
-- url     : https://prove2.me/theorems/25a62089-4920-5c32-97f2-7f43f560f615
-- title:
--   Rational Symbol: local Symbol apply of pow eq one of coprime
-- statement:
--   The Rational Symbol construction uses the local Symbol apply of pow eq one of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalLocal.lean#L146-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalLocal.lean#L146-L160

import Mathlib
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField
noncomputable section
open GroundTheory.Global.RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ))
open SemiLocal
variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] [IsMulCommutative (L ≃ₐ[ℚ] L)]

theorem GroundTheory.Global.RationalSymbol.localSymbol_apply_of_pow_eq_one_of_coprime (x : (v.adicCompletion ℚ)ˣ) (u : ℤ_[prime v]ˣ)
    (r : ℕ)
    (hx : padicRingEquiv v x = ((u : ℤ_[prime v]) : ℚ_[prime v]) * (prime v : ℚ_[prime v]) ^ r)
    {m : ℕ} (hm : m.Coprime (prime v)) {ζ : L} (hζ : ζ ^ m = 1) :
    localSymbol L v x ζ = ζ ^ (prime v ^ r) := by sorry
