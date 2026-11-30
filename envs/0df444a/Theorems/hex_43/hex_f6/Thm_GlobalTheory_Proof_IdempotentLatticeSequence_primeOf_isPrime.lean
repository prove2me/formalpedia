-- Prove2me | Theorems.hex_43.hex_f6.Thm_GlobalTheory_Proof_IdempotentLatticeSequence_primeOf_isPrime
-- name    : GlobalTheory.Proof.IdempotentLatticeSequence.primeOf_isPrime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:01:48.686704+00:00
-- url     : https://prove2.me/theorems/43f61264-636f-5f31-8e3b-c32827cd93d4
-- title:
--   Idempotent Lattice Sequence: prime Of is Prime
-- statement:
--   The Idempotent Lattice Sequence construction uses the prime Of is Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NatCastMemPrimeOf.lean#L81-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NatCastMemPrimeOf.lean#L81-L91

import Mathlib
import Definitions.hex_44.hex_de.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_IntegralJetsPairing
import Definitions.hex_34.hex_a3.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_DualBasesOfSeries
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_24.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemPrimeOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.IdempotentLatticeSequence

theorem GlobalTheory.Proof.IdempotentLatticeSequence.primeOf_isPrime {p : ℕ} [Fact p.Prime] {E : Type} [Field E] (φ : E →+* ℂ_[p]) : (primeOf φ).IsPrime := by sorry
