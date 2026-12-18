-- Prove2me | Theorems.hex_20.hex_2c.Thm_GlobalTheory_BrTame_mul_mem_ballSub
-- name    : GlobalTheory.BrTame.mul_mem_ballSub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T12:13:40.860495+00:00
-- url     : https://prove2.me/theorems/202cb4e2-0b2d-5887-84a7-8f0f9fabb7d6
-- title:
--   Br Tame: mul mem ball Sub
-- statement:
--   The Br Tame construction uses the mul mem ball Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameCochainCocycleExtension.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameCochainCocycleExtension.lean#L22-L25

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_03.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTorsionQuotientConjInvariantDecompositionStatement
import Definitions.hex_02.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CyclotomicCharCongruentOneOnDecompositionGroupStatement
import Definitions.hex_29.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImportsAlt
import Definitions.hex_f1.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameCochainCocycleExtension
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.BrTame
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.BrTame.mul_mem_ballSub {r : ℝ} {hr : 0 ≤ r} {k x : PadicAlgCl l} (hk : ‖k‖ ≤ 1) (hx : x ∈ ballSub r hr) :
    k * x ∈ ballSub r hr := by sorry
