-- Prove2me | Theorems.hex_08.hex_83.Thm_GlobalTheory_T_subst_groupLaw_eq_mul_of_dualTateCharacter
-- name    : GlobalTheory.T.subst_groupLaw_eq_mul_of_dualTateCharacter
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:35:34.482333+00:00
-- url     : https://prove2.me/theorems/0883589a-5ec9-512c-b2e5-6b7062135c10
-- title:
--   T: subst group Law eq mul of dual Tate Character
-- statement:
--   The T construction uses the subst group Law eq mul of dual Tate Character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstGroupLawEqMulOfDualTateCharacterStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstGroupLawEqMulOfDualTateCharacterStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstGroupLawEqMulOfDualTateCharacter
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_97.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstGroupLawEqMulOfDualTateCharacterStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.subst_groupLaw_eq_mul_of_dualTateCharacter : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (χ : G.dual.Tate) (u : MvPowerSeries (Fin d) O), (∀ n, c.ev n u = charElem χ n) → subst c.μ u = inL u * inR u := by sorry
