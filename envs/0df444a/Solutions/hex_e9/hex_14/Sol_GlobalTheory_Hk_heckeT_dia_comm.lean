-- Prove2me | solution 1 for GlobalTheory.Hk.heckeT_dia_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:51:39.668131+00:00
-- url     : https://prove2.me/submissions/7afebadf-f2b2-4233-9ed0-d3f55384b633

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulOfDetZero
import Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond
import Theorems.hex_65.hex_c0.Thm_GlobalTheory_Hk_CommTD_perm
import Theorems.hex_a8.hex_0e.Thm_GlobalTheory_Hk_CommTD_heckeT_eq
import Theorems.hex_74.hex_9c.Thm_GlobalTheory_Hk_CommTD_slash_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
noncomputable section
namespace GlobalTheory.Hk
theorem _root_.solution : ∀ (N l q : ℕ) (k d : ℤ) (σ ρ : SL(2, ℤ)), 0 < N → q.Prime → ¬ q ∣ N * l →
    GlobalTheory.Hk.IsDia N l q σ → GlobalTheory.Hk.IsDia N l d ρ → ∀ f : ModularForm (GlobalTheory.Hk.lev N l) k,
    GlobalTheory.Hk.heckeT k q σ (GlobalTheory.Hk.dia k ρ ⇑f) = GlobalTheory.Hk.dia k ρ (GlobalTheory.Hk.heckeT k q σ ⇑f) := by
  intro N l q k d σ ρ _ hq hqN hσ hρ f
  obtain ⟨s, δ, hs, h⟩ := GlobalTheory.Hk.CommTD.perm hq hqN hσ ρ hρ.1
  rw [GlobalTheory.Hk.CommTD.heckeT_eq hq.pos, GlobalTheory.Hk.CommTD.heckeT_eq hq.pos, GlobalTheory.Hk.dia, GlobalTheory.Hk.dia,
    SlashAction.sum_slash, ← hs.sum_comp (fun y => (⇑f ∣[k] GlobalTheory.Hk.CommTD.repG hq.pos σ y) ∣[k] ρ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hinv : (⇑f) ∣[k] (δ x) = ⇑f := by
    rw [SL_slash]
    exact SlashInvariantFormClass.slash_action_eq f _ ⟨δ x, (h x).1, rfl⟩
  rw [GlobalTheory.Hk.CommTD.slash_conj hq.pos k σ ρ (δ x) ⇑f (h x).2, hinv]
end GlobalTheory.Hk
