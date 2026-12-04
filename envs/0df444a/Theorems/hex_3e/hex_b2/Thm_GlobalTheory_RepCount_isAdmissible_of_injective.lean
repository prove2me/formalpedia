-- Prove2me | Theorems.hex_3e.hex_b2.Thm_GlobalTheory_RepCount_isAdmissible_of_injective
-- name    : GlobalTheory.RepCount.isAdmissible_of_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:34:35.325814+00:00
-- url     : https://prove2.me/theorems/3eb2206c-7935-5256-a605-39d929cb45c0
-- title:
--   Rep Count: is Admissible of injective
-- statement:
--   The Rep Count construction uses the is Admissible of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankKilledEqOfEqualMultiplicities.lean#L35-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankKilledEqOfEqualMultiplicities.lean#L35-L49

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_7a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroOfRankEq
import Definitions.hex_73.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKilledEqOfEqualMultiplicities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CuspMult
open GlobalTheory GlobalTheory.RepCount
variable {H W X : Type} [Group H] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
variable [TopologicalSpace H]

theorem GlobalTheory.RepCount.isAdmissible_of_injective {σ : Representation ℂ H W} {ρ : Representation ℂ H X}
    (f : W →ₗ[ℂ] X) (hf : ∀ g s, f (σ g s) = ρ g (f s)) (hi : Function.Injective f)
    (h : GlobalTheory.PRep.IsAdmissible ρ) : GlobalTheory.PRep.IsAdmissible σ := by sorry
