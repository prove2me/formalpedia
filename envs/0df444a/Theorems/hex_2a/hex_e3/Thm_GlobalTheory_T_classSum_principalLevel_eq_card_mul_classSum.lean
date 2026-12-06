-- Prove2me | Theorems.hex_2a.hex_e3.Thm_GlobalTheory_T_classSum_principalLevel_eq_card_mul_classSum
-- name    : GlobalTheory.T.classSum_principalLevel_eq_card_mul_classSum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:54:02.916489+00:00
-- url     : https://prove2.me/theorems/2ae391ea-cc02-5afc-88e0-da40d3ab619b
-- title:
--   T: class Sum principal Level eq card mul class Sum
-- statement:
--   The T construction uses the class Sum principal Level eq card mul class Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSumPrincipalLevelEqCardMulClassSumStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSumPrincipalLevelEqCardMulClassSumStatement.lean#L8-L9

import Mathlib
import Definitions.hex_82.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumPrincipalLevelEqCardMulClassSum
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_11.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumPrincipalLevelEqCardMulClassSumStatement
import Theorems.hex_3d.hex_b3.Thm_Formalism_L2_Col_mtildeKOk
import Theorems.hex_4a.hex_8f.Thm_Formalism_L2_Col_mtildeOk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Matrix
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.classSum_principalLevel_eq_card_mul_classSum : ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (W : Formalism.L2.Col.Wts X Pr.Word R) (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (P : LevFam X.E X.K R.r Pr.vGs) (hX : X.Ok) (v : InfinitePlace X.K) (F' : (mtildeKGSD W Ch sel mu).EqFun), F'.1 ∈ (mtildeGSD W Ch sel mu P).EqFun → (mtildeKGSD W Ch sel mu).ipAt (mtildeKOk W Ch sel mu hX) v F'.1 F'.1 = (Nat.card P.grp : ℂ) * (mtildeGSD W Ch sel mu P).ipAt (mtildeOk W Ch sel mu hX P) v F'.1 F'.1 := by sorry
