-- Prove2me | Theorems.hex_30.hex_17.Thm_GlobalTheory_T_finsum_eq_finsum_conjugacyClasses_centraliserCosets
-- name    : GlobalTheory.T.finsum_eq_finsum_conjugacyClasses_centraliserCosets
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:06:53.02162+00:00
-- url     : https://prove2.me/theorems/3017ace8-bdce-5728-bcc1-9b282f632e02
-- title:
--   T: finsum eq finsum conjugacy Classes centraliser Cosets
-- statement:
--   The T construction uses the finsum eq finsum conjugacy Classes centraliser Cosets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumEqFinsumConjugacyClassesCentraliserCosetsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumEqFinsumConjugacyClassesCentraliserCosetsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumEqFinsumConjugacyClassesCentraliserCosets
import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_aa.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumEqFinsumConjugacyClassesCentraliserCosetsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finsum_eq_finsum_conjugacyClasses_centraliserCosets : ∀ {H : Type} [Group H] (a : H → ℂ), (Function.support a).Finite → ∑ᶠ γ, a γ = ∑ᶠ c : TwCl (MonoidHom.id H), ∑ᶠ δ : H ⧸ twCent (MonoidHom.id H) c.rep, a (Quotient.out δ * c.rep * (Quotient.out δ)⁻¹) := by sorry
