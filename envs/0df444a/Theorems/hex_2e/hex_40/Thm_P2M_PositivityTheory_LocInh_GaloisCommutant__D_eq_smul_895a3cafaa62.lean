-- Prove2me | Theorems.hex_2e.hex_40.Thm_P2M_PositivityTheory_LocInh_GaloisCommutant__D_eq_smul_895a3cafaa62
-- name    : P2M_PositivityTheory_LocInh_GaloisCommutant__D_eq_smul_895a3cafaa62
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:26:13.256466+00:00
-- url     : https://prove2.me/theorems/2e404b30-ef7d-5b6f-8f91-637dd8b45b02
-- title:
--   P2 M Positivity Theory Loc Inh Galois Commutant  D eq smul 895a3cafaa62: P2 M Positivity Theory Loc Inh Galois Commutant  D eq smul 895a3cafaa62
-- statement:
--   The P2 M Positivity Theory Loc Inh Galois Commutant  D eq smul 895a3cafaa62 construction uses the P2 M Positivity Theory Loc Inh Galois Commutant  D eq smul 895a3cafaa62 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L35-L36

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
open PositivityTheory.LocInh.GaloisCommutant
variable {l : ℕ} [Fact l.Prime]

theorem P2M_PositivityTheory_LocInh_GaloisCommutant__D_eq_smul_895a3cafaa62 (g : GQ l) (x : Per6.BdR l) : Per6.σD g x = Per6.toBot g • x := by sorry

alias «PositivityTheory».«LocInh».«GaloisCommutant».«σD_eq_smul» := P2M_PositivityTheory_LocInh_GaloisCommutant__D_eq_smul_895a3cafaa62
