-- Prove2me | Theorems.hex_45.hex_a9.Thm_GlobalTheory_BaseChangeIndep_indep_pi
-- name    : GlobalTheory.BaseChangeIndep.indep_pi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T18:47:41.150078+00:00
-- url     : https://prove2.me/theorems/45a94cd8-7abb-5668-bd6b-a75cde0ddce9
-- title:
--   Base Change Indep: indep pi
-- statement:
--   The Base Change Indep construction uses the indep pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearIndependentFrameFormsBaseChange.lean#L12-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearIndependentFrameFormsBaseChange.lean#L12-L84

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_61.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentFrameFormsBaseChange
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative
open GlobalTheory GlobalTheory.BaseChangeIndep

theorem GlobalTheory.BaseChangeIndep.indep_pi {O : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] {L : Type} [Field L] (emb : O →+* L)
    (hemb : Function.Injective emb) {M V : Type} [AddCommGroup M] [Module O M] [AddCommGroup V] [Module L V]
    (b : M →ₛₗ[emb] V) (hbinj : Function.Injective b)
    (hb : ∀ (n : ℕ) (x : Fin n → M), LinearIndependent O x → LinearIndependent L fun a => b (x a))
    {T : Type} [Finite T] (n : ℕ) (y : Fin n → T → M) (hy : LinearIndependent O y) :
    LinearIndependent L fun a t => b (y a t) := by sorry
