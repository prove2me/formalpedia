-- Prove2me | Theorems.hex_2b.hex_be.Thm_P2M_PositivityTheory_LocInh__B__B_bfebaffccc69
-- name    : P2M_PositivityTheory_LocInh__B__B_bfebaffccc69
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:25:36.595896+00:00
-- url     : https://prove2.me/theorems/2bbed6c7-e7a8-5622-92a6-b2bcb9f3bad3
-- title:
--   P2 M Positivity Theory Loc Inh  B  B bfebaffccc69: P2 M Positivity Theory Loc Inh  B  B bfebaffccc69
-- statement:
--   The P2 M Positivity Theory Loc Inh  B  B bfebaffccc69 construction uses the P2 M Positivity Theory Loc Inh  B  B bfebaffccc69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L105-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L105-L109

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

theorem P2M_PositivityTheory_LocInh__B__B_bfebaffccc69 (g : GQ l) (b : Per6.Bcris l) : Per6.φB l (Per6.σB g b) = Per6.σB g (Per6.φB l b) := by sorry

alias «PositivityTheory».«LocInh».«φB_σB» := P2M_PositivityTheory_LocInh__B__B_bfebaffccc69
