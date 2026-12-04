-- Prove2me | solution 1 for GlobalTheory.Published.CycPerfd.Model.baseChange_clause_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:53:13.086598+00:00
-- url     : https://prove2.me/submissions/80c27308-f9cd-4bc4-816b-5e80563273df

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_5b.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BaseChangeClauseInhabited_ea626e8b773844a4
import Theorems.hex_62.hex_8a.Thm_GlobalTheory_Published_CycPerfd_Model_eps_ne_one
import Theorems.hex_12.hex_a7.Thm_GlobalTheory_Published_CycPerfd_Model_exists_muCompare
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d8.hex_f7.Thm_GlobalTheory_Published_CycPerfd_nonempty
import Theorems.hex_5a.hex_c2.Thm_GlobalTheory_Published_CycPerfd_over_refl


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
namespace GlobalTheory.Published.CycPerfd.Model
theorem _root_.solution : ∃ (S : CycPerfd p) (α : Ainf p S.R →+* Ainf p S.R), S.Over S α ∧ S.ε ≠ 1 ∧
    ∃ j : PDivGroup.mu p S.R ⟶ (PDivGroup.mu p S.R).baseChange S.R,
      ∀ n, j.app n (1 ⊗ₜ AddMonoidAlgebra.single 1 1) = AddMonoidAlgebra.single 1 1 := by
  obtain ⟨S, -⟩ := CycPerfd.nonempty p
  exact ⟨S, _, S.over_refl, eps_ne_one S, exists_muCompare _ _⟩
end GlobalTheory.Published.CycPerfd.Model
