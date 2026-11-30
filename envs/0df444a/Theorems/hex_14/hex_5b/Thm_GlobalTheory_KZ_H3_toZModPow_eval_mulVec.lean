-- Prove2me | Theorems.hex_14.hex_5b.Thm_GlobalTheory_KZ_H3_toZModPow_eval_mulVec
-- name    : GlobalTheory.KZ.H3.toZModPow_eval_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:01:28.051434+00:00
-- url     : https://prove2.me/theorems/145b6e2d-cf1b-52b8-8e49-5eb881ba8afa
-- title:
--   H3: to ZMod Pow eval mul Vec
-- statement:
--   The H3 construction uses the to ZMod Pow eval mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerPotentialRelationTrivialEqZero.lean#L25-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerPotentialRelationTrivialEqZero.lean#L25-L38

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_f4.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerClassEvalEqZeroOfVanishingOnCongruenceStatement
import Definitions.hex_fa.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusBasicLawsStatement
import Definitions.hex_90.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerPotentialRelationTrivialEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3

theorem GlobalTheory.KZ.H3.toZModPow_eval_mulVec {l : ℕ} [Fact l.Prime] (n : ℕ) {δ : SL(2, ℤ)}
    (hδ : δ ∈ CongruenceSubgroup.Gamma (l ^ n)) (u : Fin 2 → ℤ_[l]) (q : MvPolynomial (Fin 2) ℤ_[l]) :
    PadicInt.toZModPow n (MvPolynomial.eval
      (((δ : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.castRingHom ℤ_[l]) *ᵥ u) q) =
      PadicInt.toZModPow n (MvPolynomial.eval u q) := by sorry
