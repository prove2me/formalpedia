-- Prove2me | Theorems.hex_05.hex_d5.Thm_GlobalTheory_T_firstCharacter_trivial_wildInertia_typePrime
-- name    : GlobalTheory.T.firstCharacter_trivial_wildInertia_typePrime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:36:22.893307+00:00
-- url     : https://prove2.me/theorems/05d528c9-383c-5f59-a55a-1c1cfb90a36e
-- title:
--   T: first Character trivial wild Inertia type Prime
-- statement:
--   The T construction uses the first Character trivial wild Inertia type Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FirstCharacterTrivialWildInertiaTypePrimeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FirstCharacterTrivialWildInertiaTypePrimeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstCharacterTrivialWildInertiaTypePrime
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstCharacterTrivialWildInertiaTypePrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.firstCharacter_trivial_wildInertia_typePrime : ∀ (D : D7) (i : D.nd.Loc) (k : Fin 2) (v : D.nd.PlG k), D.nd.l i ≠ D.host.g k → ∀ s ∈ wildSet D.nd (D.nd.plOm.1 (D.naut.plGw k v)), D.nd.chi i 1 s = 1 := by sorry
