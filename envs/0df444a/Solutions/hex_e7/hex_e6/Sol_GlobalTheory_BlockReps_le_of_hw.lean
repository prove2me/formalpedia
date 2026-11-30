-- Prove2me | solution 1 for GlobalTheory.BlockReps.le_of_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:40:32.591161+00:00
-- url     : https://prove2.me/submissions/ccaaa8a9-a5be-4fc0-ae5f-f19a18d87260

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Theorems.hex_10.hex_2d.Thm_GlobalTheory_BlockReps_decomp
import Theorems.hex_9a.hex_f1.Thm_GlobalTheory_BlockReps_exists_max
import Theorems.hex_6b.hex_a1.Thm_GlobalTheory_BlockReps_dominant
import Theorems.hex_c1.hex_29.Thm_GlobalTheory_BlockReps_casK_mem
import Theorems.hex_f9.hex_b6.Thm_GlobalTheory_BlockReps_casK_wt
import Theorems.hex_f8.hex_1e.Thm_GlobalTheory_BlockReps_casK_mod
import Theorems.hex_af.hex_51.Thm_GlobalTheory_BlockReps_hw_of_ker
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.TensorHW
noncomputable section
open GlobalTheory GlobalTheory.BlockReps
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {act : Mat p q →ₗ[ℂ] Module.End ℂ V}
namespace GlobalTheory.BlockReps
theorem _root_.solution (hL : IsKLieAct act) {W : Submodule ℂ V} [FiniteDimensional ℂ W] (hW : KStable act W)
    (hd : ∀ v ∈ W, v ∈ ⨆ μ, wtSub act μ) {S : Submodule ℂ V} (hS : KStable act S)
    (h : ∀ μ v, v ∈ W → IsHW act μ v → v ∈ S) : W ≤ S := by
  by_contra hn
  obtain ⟨μ, -, h2, h3⟩ := exists_max hL hW S (fun _ => True) (fun _ _ _ _ _ => trivial) (by
    by_contra hh
    push Not at hh
    exact hn fun x hx => (iSup_le fun μ => hh μ trivial : (⨆ μ, W ⊓ wtSub act μ) ≤ S)
      (decomp hW hx (hd x hx)))
  obtain ⟨x, hx, hxS⟩ := SetLike.not_le_iff_exists.1 h2
  have hμ : ∀ a b, posC a b → ∃ k : ℕ, μ a - μ b = k := fun a b hab =>
    dominant hL hW hS hx hxS hab (h3 x hx a b hab)
  set Y := W ⊓ wtSub act μ with hY
  haveI : FiniteDimensional ℂ Y := Submodule.finiteDimensional_of_le inf_le_left
  set T : Module.End ℂ V := casK act - ((casVal μ : ℚ) : ℂ) • 1 with hT
  have hTY : ∀ y ∈ Y, T y ∈ Y := fun y hy =>
    Y.sub_mem ⟨casK_mem hW hy.1, casK_wt hL hy.2⟩ (Y.smul_mem _ hy)
  have hTS : ∀ y ∈ Y, T y ∈ S := fun y hy => casK_mod hL hS hy.2 (h3 y hy)
  obtain ⟨n, hc, hn1⟩ := ((LinearMap.eventually_codisjoint_ker_pow_range_pow (T.restrict hTY)).and
    (Filter.eventually_ge_atTop 1)).exists
  have hm : (⟨x, hx⟩ : Y) ∈ LinearMap.ker (T.restrict hTY ^ n) ⊔ LinearMap.range (T.restrict hTY ^ n) := by
    rw [codisjoint_iff.1 hc]; trivial
  obtain ⟨y, hy, z, ⟨t, rfl⟩, hyz⟩ := Submodule.mem_sup.1 hm
  have hz : ((T.restrict hTY ^ n) t : V) ∈ S := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    rw [pow_succ', Module.End.mul_apply]
    exact hTS _ (Subtype.prop _)
  have hy' : (y : V) ∈ hwSub act μ := by
    refine hw_of_ker hL hW hμ y.2 (n := n) ?_
    rw [LinearMap.mem_ker, Module.End.pow_restrict] at hy
    exact congrArg Subtype.val hy
  have hyS : (y : V) ∈ S := by
    by_cases h0 : (y : V) = 0
    · rw [h0]; exact S.zero_mem
    · exact h μ y y.2.1 ⟨h0, hy'⟩
  have := S.add_mem hyS hz
  rw [← Submodule.coe_add, hyz] at this
  exact hxS this
end GlobalTheory.BlockReps
