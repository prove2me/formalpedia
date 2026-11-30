-- Prove2me | solution 1 for GlobalTheory.HL.DualInter.dual_inter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:11:16.627779+00:00
-- url     : https://prove2.me/submissions/2e9347e3-5bac-450a-9c98-ea9e5954aec3

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_82.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualInterSelfDualHermitianLatticeSubspace
import Theorems.hex_c5.hex_6f.Thm_GlobalTheory_HL_DualInter_sub_l
import Theorems.hex_bd.hex_9f.Thm_GlobalTheory_HL_DualInter_smul_l
import Theorems.hex_d2.hex_88.Thm_GlobalTheory_HL_DualInter_sum_l
import Theorems.hex_e0.hex_a6.Thm_GlobalTheory_HL_DualInter_sub_r
import Theorems.hex_e3.hex_5c.Thm_GlobalTheory_HL_DualInter_sum_r
import Theorems.hex_7d.hex_c6.Thm_GlobalTheory_HL_DualInter_smul_r
import Theorems.hex_75.hex_9b.Thm_GlobalTheory_HL_DualInter_cj_hf
import Theorems.hex_20.hex_02.Thm_GlobalTheory_HL_DualInter_eq_zero_of_hf
import Theorems.hex_3a.hex_7a.Thm_GlobalTheory_HL_DualInter_hf_eq_zero_of_span
import Theorems.hex_7e.hex_1b.Thm_GlobalTheory_HL_DualInter_exists_dual_family
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0f.hex_7d.Thm_GlobalTheory_UnramOrder_cj_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.DualInter
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable (L : LocE F E) {n : ℕ} (Hm : Matrix (Fin n) (Fin n) E)
variable {L Hm}
variable [IsNonarchimedeanLocalField F]
namespace GlobalTheory.HL.DualInter
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] (L : LocE F E), ∀ {n : ℕ} (Hm : Matrix (Fin n) (Fin n) E), IsHermND L Hm → ∀ Λ, IsSD L Hm Λ → ∀ (m : ℕ) (y : Fin m → Fin n → E), LinearIndependent E y → perp L Hm (perp L Hm (Submodule.span E (Set.range y))) = (Submodule.span E (Set.range y)) ∧ (∀ v, (∀ x ∈ Λ, x ∈ perp L Hm (Submodule.span E (Set.range y)) → hf L Hm x v ∈ L.O) ↔ ∃ a ∈ Λ, v - a ∈ (Submodule.span E (Set.range y))) ∧ (∀ v, (∀ x ∈ Λ, x ∈ (Submodule.span E (Set.range y)) → hf L Hm x v ∈ L.O) ↔ ∃ a ∈ Λ, v - a ∈ perp L Hm (Submodule.span E (Set.range y))) ∧ ∃ b : Fin m → Fin n → E, ∃ c : Fin m → Fin n → E, Λ ⊓ (Submodule.span E (Set.range y)).restrictScalars L.O = Submodule.span L.O (Set.range b) ∧ (∀ j, c j ∈ Λ) ∧ ∀ i j, hf L Hm (b i) (c j) = if i = j then 1 else 0 := by
  intro F _ _ _ _ _ E _ _ _ L n Hm h Λ hΛ m y hy
  obtain ⟨b, c, hb, hc, hspan, hbc⟩ := exists_dual_family h hΛ m y hy
  rw [← hspan]
  set Y := Submodule.span E (Set.range b) with hY
  have hbY : ∀ j, b j ∈ Y := fun j => Submodule.subset_span ⟨j, rfl⟩
  have hsym : ∀ x v, hf L Hm x v = 0 → hf L Hm v x = 0 := fun x v hx => by
    rw [← cj_hf h, hx, map_zero]
  have hperp : ∀ x, (∀ i, hf L Hm (b i) x = 0) → x ∈ perp L Hm Y := fun x hx v hv =>
    hsym _ _ (hf_eq_zero_of_span (by rintro _ ⟨i, rfl⟩; exact hx i) v hv)
  have hproj : ∀ x, x - ∑ j, hf L Hm x (b j) • c j ∈ perp L Hm Y := fun x =>
    hperp _ fun i => by simp [sub_r, sum_r, smul_r, hbc, cj_hf h]
  have hadj : ∀ x v, hf L Hm x (v - ∑ j, hf L Hm v (c j) • b j)
      = hf L Hm (x - ∑ j, hf L Hm x (b j) • c j) v := fun x v => by
    simp [sub_r, sum_r, smul_r, sub_l, sum_l, smul_l, cj_hf h, mul_comm]
  have hsum : ∀ v, ∑ j, hf L Hm v (c j) • b j ∈ Y := fun v =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hbY j)
  have hpp : ∀ v, (∀ x ∈ perp L Hm Y, hf L Hm x v = 0) → v = ∑ j, hf L Hm v (c j) • b j :=
    fun v hv => sub_eq_zero.1 (eq_zero_of_hf h fun x => by rw [hadj]; exact hv _ (hproj x))
  refine ⟨?_, fun v => ⟨fun hv => ?_, ?_⟩, fun v => ⟨fun hv => ?_, ?_⟩, b, c, ?_, hc, hbc⟩
  · ext v
    refine ⟨fun hv => ?_, fun hv x hx => hsym _ _ (hx v hv)⟩
    rw [hpp v fun x hx => hsym _ _ (hv x hx)]
    exact hsum v
  · refine ⟨v - ∑ j, hf L Hm v (c j) • b j, (hΛ.2 _).1 fun x hx => ?_, by simpa using hsum v⟩
    rw [hadj]
    refine hv _ (Λ.sub_mem hx (Λ.sum_mem fun j _ => ?_)) (hproj x)
    exact Λ.smul_mem ⟨_, (hΛ.2 _).2 (hb j) _ hx⟩ (hc j)
  · rintro ⟨a, ha, hva⟩ x hx hxp
    have := hxp _ hva
    rw [sub_r, sub_eq_zero] at this
    rw [this]
    exact (hΛ.2 _).2 ha x hx
  · refine ⟨_, Λ.sum_mem fun j _ => ?_, hproj v⟩
    have : hf L Hm v (b j) ∈ L.O := by
      rw [← cj_hf h]
      exact GlobalTheory.UnramOrder.cj_mem L (hv _ (hb j) (hbY j))
    exact Λ.smul_mem ⟨_, this⟩ (hc j)
  · rintro ⟨a, ha, hva⟩ x hx hxp
    have := hsym _ _ (hva x hxp)
    rw [sub_r, sub_eq_zero] at this
    rw [this]
    exact (hΛ.2 _).2 ha x hx
  · refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro v ⟨hv, hvY⟩
      rw [hpp v fun x hx => hx v hvY]
      refine Submodule.sum_mem _ fun j _ => ?_
      exact Submodule.smul_mem (Submodule.span L.O (Set.range b))
        ⟨_, (hΛ.2 _).2 (hc j) _ hv⟩ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩
      exact ⟨hb j, hbY j⟩
end GlobalTheory.HL.DualInter
