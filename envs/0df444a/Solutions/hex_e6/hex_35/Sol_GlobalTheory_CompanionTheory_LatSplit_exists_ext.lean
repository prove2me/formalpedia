-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatSplit.exists_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:46:14.193194+00:00
-- url     : https://prove2.me/submissions/62b312c8-6064-489a-b502-e691a66fa088

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverLatticeBase
import Theorems.hex_6e.hex_aa.Thm_GlobalTheory_CompanionTheory_LatSplit_mem_of_pow_smul_mem
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatSplit
variable {O M M' : Type} [CommRing O] [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
namespace GlobalTheory.CompanionTheory.LatSplit
theorem _root_.solution (c : O) (W : Submodule O M) (ρ₀ : W →ₗ[O] M')
    (h1 : ∀ x : M, ∃ w ∈ W, ∃ z, x = w + c • z) (h2 : ∀ x : M, c • x ∈ W → x ∈ W)
    (hS : ∀ y : M', (∀ k : ℕ, ∃ z, y = c ^ k • z) → y = 0)
    (hC : ∀ y : ℕ → M', (∀ k, ∃ z, y (k + 1) - y k = c ^ k • z) → ∃ L, ∀ k, ∃ z, L - y k = c ^ k • z) :
    ∃ ρ : M →ₗ[O] M', ∀ w : W, ρ w = ρ₀ w := by
  have hD : ∀ (k : ℕ) (w w' : W) (t : M), (w : M) - w' = c ^ k • t → ∃ z, ρ₀ w - ρ₀ w' = c ^ k • z := by
    intro k w w' t h
    have ht : t ∈ W := mem_of_pow_smul_mem c W h2 k t (h ▸ W.sub_mem w.2 w'.2)
    refine ⟨ρ₀ ⟨t, ht⟩, ?_⟩
    rw [← map_sub, ← map_smul]
    congr 1
    exact Subtype.ext (by simpa using h)
  have hA : ∀ (k : ℕ) (x : M), ∃ (w : W) (z : M), x = w + c ^ k • z := by
    intro k
    induction k with
    | zero => exact fun x => ⟨0, x, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨w, z, e⟩ := ih x
      obtain ⟨w', hw', z', e'⟩ := h1 z
      refine ⟨w + c ^ k • ⟨w', hw'⟩, z', ?_⟩
      rw [e]
      nth_rw 1 [e']
      simp only [Submodule.coe_add, Submodule.coe_smul]
      module
  let Rel : M → M' → Prop := fun x y =>
    ∀ (k : ℕ) (w : W) (z : M), x = w + c ^ k • z → ∃ z', y - ρ₀ w = c ^ k • z'
  have hE : ∀ x, ∃ y, Rel x y := by
    intro x
    choose w z hwz using fun k => hA k x
    obtain ⟨L, hL⟩ := hC (fun k => ρ₀ (w k)) (fun k => hD k _ _ (z k - c • z (k + 1)) (by
      have e : (w (k + 1) : M) + c ^ (k + 1) • z (k + 1) = w k + c ^ k • z k := (hwz (k + 1)).symm.trans (hwz k)
      linear_combination (norm := module) e))
    refine ⟨L, fun k v t e => ?_⟩
    obtain ⟨a, ha⟩ := hL k
    obtain ⟨b, hb⟩ := hD k (w k) v (t - z k) (by
      have e' : (w k : M) + c ^ k • z k = v + c ^ k • t := (hwz k).symm.trans e
      linear_combination (norm := module) e')
    refine ⟨a + b, ?_⟩
    rw [smul_add, ← ha, ← hb]
    abel
  have hU : ∀ x y y', Rel x y → Rel x y' → y = y' := by
    intro x y y' h h'
    refine sub_eq_zero.1 (hS _ fun k => ?_)
    obtain ⟨w, z, e⟩ := hA k x
    obtain ⟨a, ha⟩ := h k w z e
    obtain ⟨b, hb⟩ := h' k w z e
    refine ⟨a - b, ?_⟩
    rw [smul_sub, ← ha, ← hb]
    abel
  have hW : ∀ w : W, Rel w (ρ₀ w) := by
    intro w k v t e
    exact hD k w v t (by rw [e]; abel)
  have hL : ∀ (a : O) x x' y y', Rel x y → Rel x' y' → Rel (a • x + x') (a • y + y') := by
    intro a x x' y y' h h' k v t e
    obtain ⟨w, z, e1⟩ := hA k x
    obtain ⟨w', z', e2⟩ := hA k x'
    obtain ⟨p, hp⟩ := h k w z e1
    obtain ⟨p', hp'⟩ := h' k w' z' e2
    obtain ⟨b, hb⟩ := hD k (a • w + w') v (t - a • z - z') (by
      rw [e1, e2] at e
      simp only [Submodule.coe_add, Submodule.coe_smul]
      linear_combination (norm := module) e)
    refine ⟨a • p + p' + b, ?_⟩
    rw [map_add, map_smul] at hb
    rw [smul_add, smul_add, ← hb, smul_comm, ← hp, ← hp', smul_sub]
    abel
  choose ρ hρ using hE
  have h0 : ρ 0 = 0 := by
    have e : Rel 0 0 := by simpa using hW 0
    exact hU _ _ _ (hρ 0) e
  refine ⟨{ toFun := ρ, map_add' := ?_, map_smul' := ?_ }, fun w => hU _ _ _ (hρ w) (hW w)⟩
  · intro x x'
    have := hL 1 x x' _ _ (hρ x) (hρ x')
    simp only [one_smul] at this
    exact hU _ _ _ (hρ _) this
  · intro a x
    have := hL a x 0 _ _ (hρ x) (hρ 0)
    simp only [add_zero, h0] at this
    exact hU _ _ _ (hρ _) this
end GlobalTheory.CompanionTheory.LatSplit
