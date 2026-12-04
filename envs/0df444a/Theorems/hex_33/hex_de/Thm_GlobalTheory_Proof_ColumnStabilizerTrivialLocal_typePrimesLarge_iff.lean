-- Prove2me | Theorems.hex_33.hex_de.Thm_GlobalTheory_Proof_ColumnStabilizerTrivialLocal_typePrimesLarge_iff
-- name    : GlobalTheory.Proof.ColumnStabilizerTrivialLocal.typePrimesLarge_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:40:11.778596+00:00
-- url     : https://prove2.me/theorems/33de1170-dd57-5b8d-8743-f6ceb49a5f43
-- title:
--   Column Stabilizer Trivial Local: type Primes Large iff
-- statement:
--   The Column Stabilizer Trivial Local construction uses the type Primes Large iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ColumnStabilizerTrivialLocal.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ColumnStabilizerTrivialLocal.lean#L58-L60

import Mathlib
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_ff.hex_5b.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TypePrimesOfLevel
import Definitions.hex_99.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ConjugacyRepresentativeSystems
import Definitions.hex_55.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnStabilizerTrivialLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ColumnStabilizerTrivialLocal
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col
open GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.Proof.ColumnStabilizerTrivialLocal.typePrimesLarge_iff (D : D7) :
    UnipotentLevelStabilisers.TypePrimesLarge D ↔ ∀ i, 2 * D.R.f * D.R.k < D.host.g i - 1 := by sorry
