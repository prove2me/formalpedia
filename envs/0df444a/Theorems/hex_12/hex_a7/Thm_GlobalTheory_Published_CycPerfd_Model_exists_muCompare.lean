-- Prove2me | Theorems.hex_12.hex_a7.Thm_GlobalTheory_Published_CycPerfd_Model_exists_muCompare
-- name    : GlobalTheory.Published.CycPerfd.Model.exists_muCompare
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:56:42.559772+00:00
-- url     : https://prove2.me/theorems/12a7e729-b70d-5f0e-9418-ce597537a0ef
-- title:
--   Model: exists mu Compare
-- statement:
--   The Model construction uses the exists mu Compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/BaseChangeClauseInhabited.lean#L50-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/BaseChangeClauseInhabited.lean#L50-L67

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_5b.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BaseChangeClauseInhabited_ea626e8b773844a4
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange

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
open CategoryTheory WittVector Ideal TensorProduct
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.CycPerfd GlobalTheory.Published.CycPerfd.Model
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.Published.CycPerfd.Model.exists_muCompare (O O' : Type) [CommRing O] [CommRing O'] [Algebra O O'] :
    ∃ j : PDivGroup.mu p O' ⟶ (PDivGroup.mu p O).baseChange O',
      ∀ n, j.app n (1 ⊗ₜ AddMonoidAlgebra.single 1 1) = AddMonoidAlgebra.single 1 1 := by sorry
