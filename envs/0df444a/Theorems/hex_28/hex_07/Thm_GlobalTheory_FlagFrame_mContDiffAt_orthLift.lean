-- Prove2me | Theorems.hex_28.hex_07.Thm_GlobalTheory_FlagFrame_mContDiffAt_orthLift
-- name    : GlobalTheory.FlagFrame.mContDiffAt_orthLift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:01:57.228251+00:00
-- url     : https://prove2.me/theorems/2807e62b-1379-459c-9700-cb702877a60b
-- title:
--   Flag Frame: m Cont Diff At orth Lift
-- statement:
--   The Flag Frame construction uses the m Cont Diff At orth Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L124-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L124-L135

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlagFrame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ}

theorem GlobalTheory.FlagFrame.mContDiffAt_orthLift {m l : Type} [Fintype m] [DecidableEq m] [Fintype l]
    [DecidableEq l] {S : E → Matrix (m ⊕ l) (m ⊕ l) ℂ} {y : E} {k : WithTop ℕ∞}
    (h : MContDiffAt k S y) (hu : IsUnit (subGram (S y)).det) :
    MContDiffAt k (fun x => orthLift (S x)) y := by sorry
