-- Prove2me | Theorems.hex_2e.hex_95.Thm_GlobalTheory_KapOrb_PullInj_mem_KGL_of_int
-- name    : GlobalTheory.KapOrb.PullInj.mem_KGL_of_int
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:01:27.241742+00:00
-- url     : https://prove2.me/theorems/2e95af20-abe4-5ee1-b5e2-a5dd8f841240
-- title:
--   Pull Inj: mem KGL of int
-- statement:
--   The Pull Inj construction uses the mem KGL of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackLatticeEqIffSameIntegralGLCoset.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackLatticeEqIffSameIntegralGLCoset.lean#L13-L25

import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackLatticeEqIffSameIntegralGLCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat GlobalTheory.KapOrb
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.KapOrb GlobalTheory.KapOrb.PullInj
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.KapOrb.PullInj.mem_KGL_of_int {n : ℕ} (w : Pl E) (g : GLw n w)
    (h1 : ∀ a b, g.val a b ∈ w.adicCompletionIntegers E)
    (h2 : ∀ a b, (g⁻¹).val a b ∈ w.adicCompletionIntegers E) : g ∈ GlobalTheory.LFun.KGL w n := by sorry
