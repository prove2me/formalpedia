-- Prove2me | Theorems.hex_16.hex_84.Thm_GlobalTheory_HarmonicShape_weight_eq_wtK
-- name    : GlobalTheory.HarmonicShape.weight_eq_wtK
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:07:01.431453+00:00
-- url     : https://prove2.me/theorems/16844b9a-496f-4bba-8378-c9598a1fe331
-- title:
--   Harmonic Shape: weight eq wt K
-- statement:
--   The Harmonic Shape construction uses the weight eq wt K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HarmonicHighestWeightEqLowestKTypeHighestWeight.lean#L12-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HarmonicHighestWeightEqLowestKTypeHighestWeight.lean#L12-L45

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_b8.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FockSingularValues
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
import Definitions.hex_a5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HarmonicHighestWeightEqLowestKTypeHighestWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.HarmonicShape

theorem GlobalTheory.HarmonicShape.weight_eq_wtK (p q n : ℕ) (hn : p + q < n) (ap : Fin p → ℕ) (am : Fin q → ℕ)
    (μ : Ix p q → ℚ) (P : Pol p q n 0) (h1 : IsHW (fockAct1 p q n 0) μ P)
    (h2 : P ∈ hwSub (fockAct2 p q n 0) (wtH n ap am))
    (h3 : KilledByLower (fockAct1 p q n 0) P) : μ = wtK n ap am := by sorry
