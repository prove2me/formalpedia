-- Prove2me | Theorems.hex_0b.hex_4e.Thm_GlobalTheory_T_maximalIsotropic_doubled_graph_or_isotropic
-- name    : GlobalTheory.T.maximalIsotropic_doubled_graph_or_isotropic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:42:44.627818+00:00
-- url     : https://prove2.me/theorems/0b4ed471-8876-56dd-95b8-f84f033c2ee3
-- title:
--   T: maximal Isotropic doubled graph or isotropic
-- statement:
--   The T construction uses the maximal Isotropic doubled graph or isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MaximalIsotropicDoubledGraphOrIsotropicStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MaximalIsotropicDoubledGraphOrIsotropicStatement.lean#L8-L9

import Mathlib
import Definitions.hex_1f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MaximalIsotropicDoubledGraphOrIsotropic
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MaximalIsotropicDoubledGraphOrIsotropicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.maximalIsotropic_doubled_graph_or_isotropic : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r), (∀ γ γ' : GL (Fin r) E, IsUn X γ → IsUn X γ' → botSpan (iota X 1 γ) = botSpan (iota X 1 γ') → γ = γ') ∧ ∀ U : Lag E r, (∃ γ : GL (Fin r) E, IsUn X γ ∧ botSpan (iota X 1 γ) = U.1) ∨ ∃ ξ : Fin r → E, ξ ≠ 0 ∧ herm X.Gm ξ ξ = 0 ∧ Sum.elim ξ 0 ᵥ* dblT X ∈ U.1 := by sorry
