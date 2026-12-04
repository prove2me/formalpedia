-- Prove2me | Theorems.hex_10.hex_95.Thm_P2M_GlobalTheory_QLog_Window_map_smul__a8723e4853eb
-- name    : P2M_GlobalTheory_QLog_Window_map_smul__a8723e4853eb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:55:10.247555+00:00
-- url     : https://prove2.me/theorems/10955270-8c82-5b55-bf5b-91788d1923f9
-- title:
--   P2 M Global Theory QLog Window map smul  a8723e4853eb: P2 M Global Theory QLog Window map smul  a8723e4853eb
-- statement:
--   The P2 M Global Theory QLog Window map smul  a8723e4853eb construction uses the P2 M Global Theory QLog Window map smul  a8723e4853eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffFrob.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffFrob.lean#L80-L83

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffFrob
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.Window
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] (p : ℕ) [hp : Fact p.Prime]
  {σ : Type} [Finite σ] (s : Q →+* Q)

theorem P2M_GlobalTheory_QLog_Window_map_smul__a8723e4853eb {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (r : R)
    (f : MvPowerSeries σ R) : map φ (r • f) = φ r • map φ f := by sorry

alias «GlobalTheory».«QLog».«Window».«map_smul'» := P2M_GlobalTheory_QLog_Window_map_smul__a8723e4853eb
