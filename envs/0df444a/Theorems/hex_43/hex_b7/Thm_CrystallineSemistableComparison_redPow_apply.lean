-- Prove2me | Theorems.hex_43.hex_b7.Thm_CrystallineSemistableComparison_redPow_apply
-- name    : CrystallineSemistableComparison.redPow_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:16:05.321518+00:00
-- url     : https://prove2.me/theorems/43b7520a-a86f-4c50-8131-3746ebdb6006
-- title:
--   Crystalline Semistable Comparison: red Pow apply
-- statement:
--   The Crystalline Semistable Comparison construction uses the red Pow apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TiltSectionUnits/ResAbs.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TiltSectionUnits/ResAbs.lean#L19-L21

import Mathlib
import Definitions.hex_09.hex_5b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TiltSectionUnits_ResAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open CrystallineSemistableComparison
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
  {R : Type*} [CommRing R] [IsLocalRing R] [CharP (IsLocalRing.ResidueField R) p]
  [PerfectRing (IsLocalRing.ResidueField R) p]

theorem CrystallineSemistableComparison.redPow_apply (f : R →+* O) (n : ℕ) (y : R) :
    redPow (p := p) f n y = Ideal.Quotient.mk (span {(p : O)}) (f y ^ p ^ n) := by sorry
