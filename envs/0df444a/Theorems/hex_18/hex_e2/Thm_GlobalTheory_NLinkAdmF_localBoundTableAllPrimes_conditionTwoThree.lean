-- Prove2me | Theorems.hex_18.hex_e2.Thm_GlobalTheory_NLinkAdmF_localBoundTableAllPrimes_conditionTwoThree
-- name    : GlobalTheory.NLinkAdmF.localBoundTableAllPrimes_conditionTwoThree
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:34:10.332789+00:00
-- url     : https://prove2.me/theorems/18e22391-b61a-5c1d-a3f1-c6db62c09370
-- title:
--   NLink Adm F: local Bound Table All Primes condition Two Three
-- statement:
--   The NLink Adm F construction uses the local Bound Table All Primes condition Two Three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalBoundTableAllPrimesConditionTwoThree.lean#L33-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalBoundTableAllPrimesConditionTwoThree.lean#L33-L64

import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_1b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableAllPrimesConditionTwoThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory GlobalTheory.NLinkAdmF

theorem GlobalTheory.NLinkAdmF.localBoundTableAllPrimes_conditionTwoThree : ∀ (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (X : KillingConditions.HubData D) (C : ℝ) (tf : TwistedPlaces.Tab L), Concl L P X C → TwistedPlaces.SmallPrimeLengthBound L tf C → TwistedPlaces.SmallPrimeLengthBound L (tab L X tf C) C := by sorry
