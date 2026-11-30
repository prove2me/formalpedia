-- Prove2me | Theorems.hex_44.hex_98.Thm_GlobalTheory_StabFin_iM_conj
-- name    : GlobalTheory.StabFin.iM_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:15:17.440555+00:00
-- url     : https://prove2.me/theorems/4498d22f-a95d-51ce-8ccd-fe8da2c80901
-- title:
--   Stab Fin: i M conj
-- statement:
--   The Stab Fin construction uses the i M conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BetaTwistedInvolutionEqComplexConjOfMarked.lean#L9-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BetaTwistedInvolutionEqComplexConjOfMarked.lean#L9-L37

import Mathlib
import Definitions.hex_d3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMemConj
import Definitions.hex_ff.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkedSimilitudePairMinpolyRootsNormSqEq
import Definitions.hex_b0.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BetaTwistedInvolutionEqComplexConjOfMarked
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.StabFin
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.StabFin

theorem GlobalTheory.StabFin.iM_conj : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (P : Pair G) (μ : ℂ), G.a = 1 → P.Mark μ →
    ∀ (τ : FM P →+* ℂ) (a : FM P), τ (iM P a) = (starRingEnd ℂ) (τ a) := by sorry
