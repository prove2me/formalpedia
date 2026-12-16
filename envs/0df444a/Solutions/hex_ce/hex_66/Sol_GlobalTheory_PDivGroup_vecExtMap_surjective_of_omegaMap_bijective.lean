-- Prove2me | solution 1 for GlobalTheory.PDivGroup.vecExtMap_surjective_of_omegaMap_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:33:00.657133+00:00
-- url     : https://prove2.me/submissions/89c6b370-3707-4249-8ea4-52104b51cda8

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_a1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharPStatement
import Definitions.hex_a3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorExtensionSurjectiveField
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_PDivGroup_exists_prim_pow
import Theorems.hex_da.hex_46.Thm_GlobalTheory_PDivGroup_mem_sup_span_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_57.hex_5a.Thm_GlobalTheory_PDivGroup_extChar_vecExtMap
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] (h : (p : K) = 0) {G H : PDivGroup p K}
  (f : G ⟶ H)
include h
omit h hp
namespace GlobalTheory.PDivGroup
theorem _root_.solution (hW : Published.BarsottiTateDieudonne.WittModule)
    (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (h : (p : K) = 0) (G H : PDivGroup p K) (f : G ⟶ H)
    (h₁ : Function.Surjective (f.app 1)) (h₂ : Function.Bijective (omegaMap G H f)) :
    Function.Surjective (vecExtMap f) := fun x => by
  obtain ⟨n, hn⟩ := exists_prim_pow h f h₁
  have k := mem_sup_span_pow h f hW h₂.2 n _ (G.extChar h x).2
  rw [sup_eq_left.2 (Submodule.span_le.2 (by
    rintro _ ⟨b, hb, rfl⟩
    exact hn b hb))] at k
  obtain ⟨c, hc, e⟩ := k
  obtain ⟨y, hy⟩ := (H.extChar_bijective h).2 ⟨c, hc⟩
  exact ⟨y, (G.extChar_bijective h).1 (Subtype.ext (by rw [extChar_vecExtMap h, hy]; exact e))⟩
end GlobalTheory.PDivGroup
