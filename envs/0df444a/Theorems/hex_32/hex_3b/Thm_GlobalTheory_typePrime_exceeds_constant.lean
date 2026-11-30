-- Prove2me | Theorems.hex_32.hex_3b.Thm_GlobalTheory_typePrime_exceeds_constant
-- name    : GlobalTheory.typePrime_exceeds_constant
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:41:21.975752+00:00
-- url     : https://prove2.me/theorems/323ba7d2-c0cf-515e-b964-3cc4faffe9ad
-- title:
--   Global Theory: type Prime exceeds constant
-- statement:
--   The Global Theory construction uses the type Prime exceeds constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TypePrimeExceedsConstant.lean#L28-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TypePrimeExceedsConstant.lean#L28-L59

import Mathlib
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypePrimeExceedsConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory

theorem GlobalTheory.typePrime_exceeds_constant :
    ∀ (D : D7) (L : SizeData₂ D), ParameterChoice' D L → L.etaSz + D.R.t + L.Sc ≤ L.sc.b → 1 ≤ L.sc.b → ∀ CT : ℕ, (CT : ℝ) ≤ L.sc.b → (⌊L.etaSz⌋₊ + D.R.t + 1 < ⌊3 * L.sc.b⌋₊ + 2) ∧ ((⌊L.etaSz⌋₊ : ℝ) ≤ 2 * L.etaSz) ∧ ∀ k : Fin 2, CT * ((⌊3 * L.sc.b⌋₊ + 2 + 0) * (D.R.nV + 1) ^ 2 + (D.R.nV + 1) ^ 3) < D.host.g k := by sorry
