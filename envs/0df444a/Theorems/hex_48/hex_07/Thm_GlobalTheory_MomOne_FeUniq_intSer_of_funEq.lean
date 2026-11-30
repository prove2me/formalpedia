-- Prove2me | Theorems.hex_48.hex_07.Thm_GlobalTheory_MomOne_FeUniq_intSer_of_funEq
-- name    : GlobalTheory.MomOne.FeUniq.intSer_of_funEq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:00:19.982499+00:00
-- url     : https://prove2.me/theorems/4807d2ce-29dd-4835-ae36-6e762bc714c4
-- title:
--   Fe Uniq: int Ser of fun Eq
-- statement:
--   The Fe Uniq construction uses the int Ser of fun Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConstantCoeffSubstEq.lean#L37-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConstantCoeffSubstEq.lean#L37-L104

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_f0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffSubstEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.FeUniq
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.FeUniq.intSer_of_funEq (f h A B : ℂ_[q]⟦X⟧) (N : ℕ) (hf : constantCoeff f = 1) (hh : Bd 1 h)
    (hh0 : constantCoeff h = 0) (hh1 : ‖coeff 1 h‖ = 1) (hN : ‖(N : ℂ_[q])‖ < 1) (hA : Bd 1 A)
    (hA0 : constantCoeff A = 1) (hB : Bd 1 B) (hB0 : constantCoeff B = 1)
    (e : (PowerSeries.subst h f : ℂ_[q]⟦X⟧) * A = f ^ N * B) : Bd 1 f := by sorry
