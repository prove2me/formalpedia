-- Prove2me | Theorems.hex_15.hex_4c.Thm_GlobalTheory_ConjRegroup_finsum_eq_finsum_classes
-- name    : GlobalTheory.ConjRegroup.finsum_eq_finsum_classes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:34:26.904681+00:00
-- url     : https://prove2.me/theorems/154c965a-9450-5a14-bfee-7f8deb67f3e5
-- title:
--   Conj Regroup: finsum eq finsum classes
-- statement:
--   The Conj Regroup construction uses the finsum eq finsum classes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumEqFinsumConjugacyClassesCentraliserCosets.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumEqFinsumConjugacyClassesCentraliserCosets.lean#L76-L81

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_d8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumEqFinsumConjugacyClassesCentraliserCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT
open GlobalTheory GlobalTheory.ConjRegroup

theorem GlobalTheory.ConjRegroup.finsum_eq_finsum_classes {H : Type} [Group H] (a : H → ℂ) (ha : (Function.support a).Finite) :
    ∑ᶠ γ, a γ = ∑ᶠ c : TwCl (MonoidHom.id H), ∑ᶠ δ : H ⧸ twCent (MonoidHom.id H) c.rep,
      a (Quotient.out δ * c.rep * (Quotient.out δ)⁻¹) := by sorry
