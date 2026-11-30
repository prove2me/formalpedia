-- Prove2me | solution 1 for GlobalTheory.BadShare.FirstRows.exists_unit_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:51:49.512787+00:00
-- url     : https://prove2.me/submissions/41b61019-a658-42ee-aa11-027676fe409b

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_81.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubgroupCharacterIdempotentPropertiesStatement
import Definitions.hex_76.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumSubgroupCharacterPropertiesStatement
import Definitions.hex_64.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShapeStatement
import Definitions.hex_94.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependentStatement
import Definitions.hex_99.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialEqOfUpperUnipotentDoubleCosetStatement
import Definitions.hex_37.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRelevantBruhatCellsLevelDatumStatement
import Definitions.hex_54.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumIdempotentRankGeOfGenericFreeRowsFirst
import Theorems.hex_41.hex_b7.Thm_GlobalTheory_BadShare_FirstRows_mem_iff_isUp
import Theorems.hex_e8.hex_61.Thm_GlobalTheory_BadShare_FirstRows_card_le_rk
import Theorems.hex_a4.hex_6c.Thm_GlobalTheory_T_levelDatum_submonoid_chi_mul_unipotent
import Theorems.hex_c2.hex_74.Thm_GlobalTheory_T_rank_levelDatum_idempotent_eq_of_same_shape
import Theorems.hex_63.hex_61.Thm_GlobalTheory_T_subgroupCharacterIdempotent_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.FirstRows
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
variable {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ (GG g N) M)
namespace GlobalTheory.BadShare.FirstRows
theorem _root_.solution [FiniteDimensional ℂ M] (hρ : IsGeneric ρ) :
    ∃ L : Lev g N, L.sharp = false ∧ (∀ a, L.co a = 1) ∧
      ∃ x : M, x ≠ 0 ∧ ∀ u, IsUp g N u → ρ u x = L.chi u • x := by
  obtain ⟨L, hL, x, hx0, hx⟩ := hρ
  let L₁ : Lev g N := { L with co := fun _ => 1 }
  have hL₁ : L₁.sharp = false := hL
  refine ⟨L₁, hL₁, fun _ => rfl, ?_⟩
  have h1 := card_le_rk ρ L (fun _ : Unit => x) (linearIndependent_unique_iff.2 hx0)
    fun _ u hu => hx u hu.1
  rw [GlobalTheory.T.rank_levelDatum_idempotent_eq_of_same_shape g N M ρ L L₁ rfl rfl rfl, Fintype.card_unit] at h1
  obtain ⟨⟨y, hy⟩, hy0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 h1
  obtain ⟨h1, hm, hc1, hc, -⟩ := GlobalTheory.T.levelDatum_submonoid_chi_mul_unipotent g N L₁
  refine ⟨y, fun h => hy0 (Subtype.ext h), fun u hu => ?_⟩
  exact ((GlobalTheory.T.subgroupCharacterIdempotent_properties (GG g N) M ρ L₁.Mem L₁.chi h1 hm hc1 hc).2.2.1 y).1 hy u ((mem_iff_isUp hL₁ u).2 hu)
end GlobalTheory.BadShare.FirstRows
