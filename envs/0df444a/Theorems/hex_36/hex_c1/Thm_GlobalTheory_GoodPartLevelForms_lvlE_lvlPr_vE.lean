-- Prove2me | Theorems.hex_36.hex_c1.Thm_GlobalTheory_GoodPartLevelForms_lvlE_lvlPr_vE
-- name    : GlobalTheory.GoodPartLevelForms.lvlE_lvlPr_vE
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:11:49.133477+00:00
-- url     : https://prove2.me/theorems/36c1f2dd-1c4f-50ff-aa48-4a480f42b571
-- title:
--   Good Part Level Forms: lvl E lvl Pr v E
-- statement:
--   The Good Part Level Forms construction uses the lvl E lvl Pr v E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelIdempotentMulLevelProjMulGoodPartEq.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelIdempotentMulLevelProjMulGoodPartEq.lean#L10-L12

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_9d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelIdempotentMulLevelProjMulGoodPartEq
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
open GlobalTheory GlobalTheory.GoodPartLevelForms

theorem GlobalTheory.GoodPartLevelForms.lvlE_lvlPr_vE : ∀ {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type} (B : BlockDat K G Pl0) (ℓ : Lvl K G) (v0 : InfinitePlace K) (s : ℕ), BlockHyp B ℓ v0 s → B.S.lvlE B.r ℓ.P ℓ.ψ * B.S.lvlPr B.r ℓ.P ℓ.ψ * B.vE ℓ = B.vE ℓ := by sorry
