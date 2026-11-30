-- Prove2me | Theorems.hex_1d.hex_1f.Thm_UpperTheory_locallyConstant_comap_bijective
-- name    : UpperTheory.locallyConstant_comap_bijective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:17:52.488817+00:00
-- url     : https://prove2.me/theorems/1d1fa922-23f2-5b67-8042-3210fc967a7c
-- title:
--   Upper Theory: locally Constant comap bijective
-- statement:
--   The Upper Theory construction uses the locally Constant comap bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LocallyConstantComapBijective.lean#L25-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LocallyConstantComapBijective.lean#L25-L90

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_8a.hex_43.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LocallyConstantComapBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC

theorem UpperTheory.locallyConstant_comap_bijective :
    ∀ (B B' : Type) [CommRing B] [CommRing B'] (φ : B →+* B') (Y : Type), (∀ e' : B', IsIdempotentElem e' → ∃! e : B, IsIdempotentElem e ∧ φ e = e') → Function.Bijective (fun a : LocallyConstant (PrimeSpectrum B) Y => a.comap ⟨PrimeSpectrum.comap φ, PrimeSpectrum.continuous_comap φ⟩) := by sorry
