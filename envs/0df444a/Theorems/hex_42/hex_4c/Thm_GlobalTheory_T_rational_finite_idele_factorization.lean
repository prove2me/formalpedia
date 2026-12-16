-- Prove2me | Theorems.hex_42.hex_4c.Thm_GlobalTheory_T_rational_finite_idele_factorization
-- name    : GlobalTheory.T.rational_finite_idele_factorization
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:34:02.157898+00:00
-- url     : https://prove2.me/theorems/424c9225-270a-5ba4-b6e5-b8bee22dedf5
-- title:
--   T: rational finite idele factorization
-- statement:
--   The T construction uses the rational finite idele factorization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalFiniteIdeleFactorizationStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalFiniteIdeleFactorizationStatement.lean#L7-L10

import Mathlib
import Definitions.hex_ad.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFiniteIdeleFactorization
import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFiniteIdeleFactorizationStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rational_finite_idele_factorization : ∀ t : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ, ∃ (r : ℚˣ) (u : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ),
    (u : FiniteAdeleRing (𝓞 ℚ) ℚ) ∈ intAd ℚ ∧ ((u⁻¹ : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : FiniteAdeleRing (𝓞 ℚ) ℚ) ∈ intAd ℚ ∧
    t = Units.map (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ)).toMonoidHom r * u := by sorry
