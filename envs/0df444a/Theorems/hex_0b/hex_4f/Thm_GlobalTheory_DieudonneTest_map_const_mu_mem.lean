-- Prove2me | Theorems.hex_0b.hex_4f.Thm_GlobalTheory_DieudonneTest_map_const_mu_mem
-- name    : GlobalTheory.DieudonneTest.map_const_mu_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:27:59.095289+00:00
-- url     : https://prove2.me/theorems/0b4fd992-923c-5668-83d9-910d1805cd00
-- title:
--   Dieudonne Test: map const mu mem
-- statement:
--   The Dieudonne Test construction uses the map const mu mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SettingInhabited.lean#L173-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SettingInhabited.lean#L173-L183

import Mathlib
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_1d.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SettingInhabited_bf38ba281c486211
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal CategoryTheory Opposite Function
open GlobalTheory GlobalTheory.DieudonneTest
open PDivGroup Sandwich Dieudonne
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]

theorem GlobalTheory.DieudonneTest.map_const_mu_mem {ε : PreTilt O p} (h : CovariantDieudonneAt ε) :
    ∃ M : PDivGroup p O ⥤ ModuleCat.{0} (Ainf p O),
      Module.finrank (Ainf p O) (M.obj (const p O)) = 1 ∧
      Module.finrank (Ainf p O) (M.obj (PDivGroup.mu p O)) = 1 ∧
      ∀ (f : const p O ⟶ PDivGroup.mu p O) (m : M.obj (const p O)),
        ∃ n, M.map f m = xi ε • n := by sorry
