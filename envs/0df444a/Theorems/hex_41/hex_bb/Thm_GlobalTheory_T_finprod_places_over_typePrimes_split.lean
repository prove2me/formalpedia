-- Prove2me | Theorems.hex_41.hex_bb.Thm_GlobalTheory_T_finprod_places_over_typePrimes_split
-- name    : GlobalTheory.T.finprod_places_over_typePrimes_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:34:12.08674+00:00
-- url     : https://prove2.me/theorems/41bba37e-d47d-5efc-89ad-cf683f84743b
-- title:
--   T: finprod places over type Primes split
-- statement:
--   The T construction uses the finprod places over type Primes split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FinprodPlacesOverTypePrimesSplitStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FinprodPlacesOverTypePrimesSplitStatement.lean#L7-L8

import Mathlib
import Definitions.hex_07.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinprodPlacesOverTypePrimesSplit
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_e4.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinprodPlacesOverTypePrimesSplitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finprod_places_over_typePrimes_split : ∀ (D : D7) (φ : ℝ → ℝ), (∀ i, StandardLattice.SplitsF D (D.host.g i)) → (∏ᶠ p ∈ {p : HeightOneSpectrum (𝓞 D.host.F) | ((D.host.g 0 : ℕ) : 𝓞 D.host.F) ∈ p.asIdeal ∨ ((D.host.g 1 : ℕ) : 𝓞 D.host.F) ∈ p.asIdeal}, φ (Ideal.absNorm p.asIdeal : ℝ)) = φ (D.host.g 0) ^ D.R.f * φ (D.host.g 1) ^ D.R.f := by sorry
