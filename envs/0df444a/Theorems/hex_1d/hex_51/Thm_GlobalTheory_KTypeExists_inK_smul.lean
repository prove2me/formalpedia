-- Prove2me | Theorems.hex_1d.hex_51.Thm_GlobalTheory_KTypeExists_inK_smul
-- name    : GlobalTheory.KTypeExists.inK_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:06:25.101788+00:00
-- url     : https://prove2.me/theorems/1d51bdb2-d27f-573a-8171-a81e6c8233cf
-- title:
--   KType Exists: in K smul
-- statement:
--   The KType Exists construction uses the in K smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactTypeInCompactStableSubmodule.lean#L132-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactTypeInCompactStableSubmodule.lean#L132-L138

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_10.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDerivedActionFiniteDimUnitaryRep
import Definitions.hex_f9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightCompactDominanceOfMemHighestWeightSpan
import Definitions.hex_78.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHighestWeightIrreducibleUnitaryRepU
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.KTypeExists
open Formalism.REAL GlobalTheory.UnitaryDerived GlobalTheory.UnitaryHighestWeight
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.KTypeExists.inK_smul {X : Matrix (Fin n) (Fin n) ℂ} (hX : inK ε X) (t : ℝ) : inK ε ((t : ℂ) • X) := by sorry
