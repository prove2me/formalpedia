-- Prove2me | Theorems.hex_05.hex_47.Thm_GlobalTheory_T_relIndex_sup_span_singleton_eq_absNorm_of_isMaximal
-- name    : GlobalTheory.T.relIndex_sup_span_singleton_eq_absNorm_of_isMaximal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T18:57:11.365126+00:00
-- url     : https://prove2.me/theorems/0547154c-b74a-5e8f-9e9c-832d1babfe5f
-- title:
--   T: rel Index sup span singleton eq abs Norm of is Maximal
-- statement:
--   The T construction uses the rel Index sup span singleton eq abs Norm of is Maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexSupSpanSingletonEqAbsNormStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexSupSpanSingletonEqAbsNormStatement.lean#L8-L9

import Mathlib
import Definitions.hex_7b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexSupSpanSingletonEqAbsNorm
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_a5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexSupSpanSingletonEqAbsNormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.relIndex_sup_span_singleton_eq_absNorm_of_isMaximal : ∀ (F V : Type) [Field F] [NumberField F] [AddCommGroup V] [Module F V] [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V] (N₀ : Submodule (𝓞 F) V) (u : V) (p : Ideal (𝓞 F)), p.IsMaximal → u ∉ N₀ → (∀ π ∈ p, π • u ∈ N₀) → N₀.toAddSubgroup.relIndex (N₀ ⊔ Submodule.span (𝓞 F) {u}).toAddSubgroup = Ideal.absNorm p := by sorry
