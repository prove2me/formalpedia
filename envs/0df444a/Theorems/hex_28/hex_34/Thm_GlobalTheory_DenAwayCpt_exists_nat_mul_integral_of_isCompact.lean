-- Prove2me | Theorems.hex_28.hex_34.Thm_GlobalTheory_DenAwayCpt_exists_nat_mul_integral_of_isCompact
-- name    : GlobalTheory.DenAwayCpt.exists_nat_mul_integral_of_isCompact
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T02:56:01.868155+00:00
-- url     : https://prove2.me/theorems/2834088c-626d-54a7-9912-56dab1871c2a
-- title:
--   Den Away Cpt: exists nat mul integral of is Compact
-- statement:
--   The Den Away Cpt construction uses the exists nat mul integral of is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactFiniteAdelesAwayPBoundedDenominators.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactFiniteAdelesAwayPBoundedDenominators.lean#L13-L28

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_84.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HopfOrderPullbackAlongHom
import Definitions.hex_6c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactFiniteAdelesAwayPBoundedDenominators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.DenAwayCpt
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum GlobalTheory.DenAway

theorem GlobalTheory.DenAwayCpt.exists_nat_mul_integral_of_isCompact : ∀ (p : ℕ) [Fact p.Prime] (Q : Set (AfP p)), IsCompact Q →
    ∃ D : ℕ, 0 < D ∧ ∀ a ∈ Q, ∀ v : AwayP p, AfP.eval v ((D : AfP p) * a) ∈ v.1.adicCompletionIntegers ℚ := by sorry
