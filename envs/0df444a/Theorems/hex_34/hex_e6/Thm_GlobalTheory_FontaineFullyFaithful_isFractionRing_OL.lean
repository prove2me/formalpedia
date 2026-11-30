-- Prove2me | Theorems.hex_34.hex_e6.Thm_GlobalTheory_FontaineFullyFaithful_isFractionRing_OL
-- name    : GlobalTheory.FontaineFullyFaithful.isFractionRing_OL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:29:35.443478+00:00
-- url     : https://prove2.me/theorems/34e6c7fd-a1aa-509c-8e82-45e6b7dbf1a4
-- title:
--   Fontaine Fully Faithful: is Fraction Ring OL
-- statement:
--   The Fontaine Fully Faithful construction uses the is Fraction Ring OL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachFunctorFullyFaithful.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachFunctorFullyFaithful.lean#L123-L125

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_74.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFunctorFullyFaithful
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module

theorem GlobalTheory.FontaineFullyFaithful.isFractionRing_OL (l : ℕ) [Fact l.Prime] (LL : FinExt l) : IsFractionRing ↥(OL LL) ↥LL.1 := by sorry
