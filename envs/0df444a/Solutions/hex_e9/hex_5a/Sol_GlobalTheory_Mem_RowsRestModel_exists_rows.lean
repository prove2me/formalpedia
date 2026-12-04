-- Prove2me | solution 1 for GlobalTheory.Mem.RowsRestModel.exists_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:43:13.722245+00:00
-- url     : https://prove2.me/submissions/ef7c835b-bfa5-4802-aaa5-418bf6bee79a

import Mathlib
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTuple
import Definitions.hex_89.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemberFormsNonempty
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ModelLamPDef
import Theorems.hex_f5.hex_d4.Thm_GlobalTheory_Mem_RowsRestModel_two_lt_alt
import Theorems.hex_ea.hex_57.Thm_GlobalTheory_Mem_RowsRestModel_tcols_fits
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_2d.hex_95.Thm_GlobalTheory_Mem_card_Tau
import Theorems.hex_02.hex_12.Thm_GlobalTheory_MemberTorsor_mram_ne_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RowsRestModel
open Formalism.BasicNotions NumberField
variable {B : Base}
namespace GlobalTheory.Mem.RowsRestModel
theorem _root_.solution (C₀ : Cols B) (n n₀ a : ℕ) : ∃ (C : Cols B) (W : RowsRest B C),
    W.what₂.Drows = n ∧ W.what₂.D0 = n₀ ∧ (∀ μ j, Module.finrank ℂ (W.what₂.Mt μ j) = a) ∧
      (∀ μ, Module.finrank ℂ (W.what₂.Amb μ) = 1) ∧ (∀ u, Nontrivial (W.what₂.Mu u)) ∧ W.what₂.muStar ≠ W.what₂.mu0 := by
  refine ⟨tcols C₀, model (tcols_fits C₀) n n₀ a, rfl, rfl, fun _ _ => ?_, fun _ => ?_, fun u => ?_, ?_⟩
  · exact finrank_euclideanSpace_fin
  · exact finrank_euclideanSpace_fin
  · classical
    haveI : Fact (B.T u).Prime := ⟨B.T_prime u⟩
    exact Submodule.nontrivial_iff_ne_bot.2
      (GlobalTheory.MemberTorsor.mram_ne_bot B.R (Tau B.R) (B.hcW u) (B.T u) (card_Tau B.host) (two_lt_alt B.toPre u))
  · exact Bool.noConfusion
end GlobalTheory.Mem.RowsRestModel
