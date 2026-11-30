-- Prove2me | Theorems.hex_14.hex_3b.Thm_GlobalTheory_ConjDual_iso_conj_dual
-- name    : GlobalTheory.ConjDual.iso_conj_dual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:32:57.037028+00:00
-- url     : https://prove2.me/theorems/143b0f59-9c99-547b-a935-1a026157b419
-- title:
--   Conj Dual: iso conj dual
-- statement:
--   The Conj Dual construction uses the iso conj dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsoUnitaryIrrepConjDual.lean#L67-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsoUnitaryIrrepConjDual.lean#L67-L77

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_59.hex_4e.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LFocksLemmas
import Definitions.hex_dc.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsoUnitaryIrrepConjDual
import Theorems.hex_aa.hex_f0.Thm_GlobalTheory_OneFunctional_Iso_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching Formalism.GradedWeylDivisibility Formalism.REAL
open scoped TensorProduct DirectSum Matrix
open GlobalTheory GlobalTheory.ConjDual

theorem GlobalTheory.ConjDual.iso_conj_dual : ∀ (n : ℕ) (lam : DomWeight n),
    Iso ((irr n lam).comp (conjU n) : Representation ℂ (U n) (nablaSq ℂ n lam)) (irr n lam).dual := by sorry
