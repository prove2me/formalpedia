-- Prove2me | Theorems.hex_35.hex_1a.Thm_P2M_PositivityTheory_LocInh__B_mul_8c19ad827003
-- name    : P2M_PositivityTheory_LocInh__B_mul_8c19ad827003
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:26:18.325882+00:00
-- url     : https://prove2.me/theorems/351a7fc9-c814-55d2-a1ac-a5ff90b56ed2
-- title:
--   P2 M Positivity Theory Loc Inh  B mul 8c19ad827003: P2 M Positivity Theory Loc Inh  B mul 8c19ad827003
-- statement:
--   The P2 M Positivity Theory Loc Inh  B mul 8c19ad827003 construction uses the P2 M Positivity Theory Loc Inh  B mul 8c19ad827003 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L88-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L88-L90

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open GaloisCommutant
variable {l : ℕ} [Fact l.Prime]

theorem P2M_PositivityTheory_LocInh__B_mul_8c19ad827003 (g h : GQ l) (b : Per6.Bcris l) : Per6.σB (g * h) b = Per6.σB g (Per6.σB h b) := by sorry

alias «PositivityTheory».«LocInh».«σB_mul» := P2M_PositivityTheory_LocInh__B_mul_8c19ad827003
