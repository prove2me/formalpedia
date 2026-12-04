-- Prove2me | Theorems.hex_16.hex_6a.Thm_GlobalTheory_EvMul_ev_subst_of_gen
-- name    : GlobalTheory.EvMul.ev_subst_of_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:41:22.595194+00:00
-- url     : https://prove2.me/theorems/166af07c-030d-5228-96f1-a26e46bbd23b
-- title:
--   Ev Mul: ev subst of gen
-- statement:
--   The Ev Mul construction uses the ev subst of gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSubstEqZeroOfDegree.lean#L84-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSubstEqZeroOfDegree.lean#L84-L104

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_17.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousMvPowerSeriesAlgHomExtStatement
import Definitions.hex_cd.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstEqZeroOfDegree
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
open MvPowerSeries TensorProduct GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup WithConv
open GlobalTheory GlobalTheory.EvMul
variable {p : ℕ} {O : Type} [CommRing O]
variable [IsAdicComplete (Ideal.span {(p : O)}) O] {G : PDivGroup p O} {d : ℕ} (c : QLog.Chart G d)

theorem GlobalTheory.EvMul.ev_subst_of_gen (n k : ℕ)
    (hk : ∀ i, c.ev n (nmul c.μ k i) = PDiv.mulBy O (G.A n) k (c.x n i))
    (h : MvPowerSeries (Fin d) O) :
    c.ev n (subst (nmul c.μ k) h) = PDiv.mulBy O (G.A n) k (c.ev n h) := by sorry
