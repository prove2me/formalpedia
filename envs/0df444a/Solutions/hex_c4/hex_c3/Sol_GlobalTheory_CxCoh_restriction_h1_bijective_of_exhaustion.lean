-- Prove2me | solution 1 for GlobalTheory.CxCoh.restriction_h1_bijective_of_exhaustion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:36:42.923915+00:00
-- url     : https://prove2.me/submissions/394e3c0c-bb02-4598-ba11-a7e9aabe56a6

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
import Definitions.hex_e9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1BijectiveOfExhaustingFiltration
import Theorems.hex_93.hex_b8.Thm_GlobalTheory_CxCoh_TowerOne_tower
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_e5.hex_fd.Thm_GlobalTheory_CxCoh_CxMap_cohomOne_pullback_comp
import Theorems.hex_df.hex_be.Thm_GlobalTheory_CxCoh_CxMap_cohomZero_pullback_comp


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
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxCoh
open ObjectProperty
namespace GlobalTheory.CxCoh
theorem _root_.solution : ∀ (C : Type 1) [Category.{0} C] (D : Type) [Category.{0} D] (K : Cx C)
    (P : ℕ → ObjectProperty C) (ℓ : D ⥤ C) (N₀ : ℕ), (∀ m n T, m ≤ n → P m T → P n T) →
    (∀ T, ∃ n, P n T) →
    (∀ N, N₀ ≤ N → ∃ h : ∀ U, P N (ℓ.obj U), ((K.res (P N).ι).resMap ((P N).lift ℓ h)).Bij) →
    Function.Bijective (K.resMap ℓ).h1 := by
  intro C _ D _ K P ℓ N₀ hmono hex hB
  let Q : ℕ → ObjectProperty C := fun n ↦ P (N₀ + n)
  have hQ : ∀ n, Q n ≤ Q (n + 1) := fun n T h ↦ hmono _ _ T (Nat.le_succ _) h
  have hex' : ∀ T, ∃ n, Q n T := fun T ↦
    let ⟨n, h⟩ := hex T
    ⟨n, hmono _ _ T (Nat.le_add_left n N₀) h⟩
  have hB' : ∀ n, ∃ h : ∀ U, Q n (ℓ.obj U), ((K.res (Q n).ι).resMap ((Q n).lift ℓ h)).Bij :=
    fun n ↦ hB (N₀ + n) (Nat.le_add_right _ _)
  choose hl hbij using hB'
  have key : ∀ n, Function.Surjective ((K.res (Q (n + 1)).ι).resMap (ιOfLE (hQ n))).h0 ∧
      Function.Bijective ((K.res (Q (n + 1)).ι).resMap (ιOfLE (hQ n))).h1 := by
    intro n
    have e0 : ∀ c, ((K.res (Q (n + 1)).ι).resMap ((Q (n + 1)).lift ℓ (hl (n + 1)))).h0 c =
        ((K.res (Q n).ι).resMap ((Q n).lift ℓ (hl n))).h0
          (((K.res (Q (n + 1)).ι).resMap (ιOfLE (hQ n))).h0 c) :=
      fun c ↦ ((K.res (Q (n + 1)).ι).resMap (ιOfLE (hQ n))).cohomZero_pullback_comp
        ((K.res (Q n).ι).resMap ((Q n).lift ℓ (hl n))) c
    have e1 : ∀ c, ((K.res (Q (n + 1)).ι).resMap ((Q (n + 1)).lift ℓ (hl (n + 1)))).h1 c =
        ((K.res (Q n).ι).resMap ((Q n).lift ℓ (hl n))).h1
          (((K.res (Q (n + 1)).ι).resMap (ιOfLE (hQ n))).h1 c) :=
      fun c ↦ ((K.res (Q (n + 1)).ι).resMap (ιOfLE (hQ n))).cohomOne_pullback_comp
        ((K.res (Q n).ι).resMap ((Q n).lift ℓ (hl n))) c
    have A0 := (hbij (n + 1)).1
    have B0 := (hbij n).1
    have A1 := (hbij (n + 1)).2.1
    have B1 := (hbij n).2.1
    refine ⟨fun y ↦ ?_, fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨c, hc⟩ := A0.2 (((K.res (Q n).ι).resMap ((Q n).lift ℓ (hl n))).h0 y)
      exact ⟨c, B0.1 ((e0 c).symm.trans hc)⟩
    · apply A1.1
      rw [e1, e1, hab]
    · obtain ⟨c, hc⟩ := A1.2 (((K.res (Q n).ι).resMap ((Q n).lift ℓ (hl n))).h1 y)
      exact ⟨c, B1.1 ((e1 c).symm.trans hc)⟩
  have e : ⇑(K.resMap ℓ).h1 =
      ((K.res (Q 0).ι).resMap ((Q 0).lift ℓ (hl 0))).h1 ∘ (K.resMap (Q 0).ι).h1 :=
    funext fun c ↦ (K.resMap (Q 0).ι).cohomOne_pullback_comp ((K.res (Q 0).ι).resMap ((Q 0).lift ℓ (hl 0))) c
  rw [e]
  exact (hbij 0).2.1.comp
    (TowerOne.tower K Q hQ hex' (fun n ↦ (key n).1) (fun n ↦ (key n).2))
end GlobalTheory.CxCoh
