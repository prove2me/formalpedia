-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatSplit.exists_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:00:37.928952+00:00
-- url     : https://prove2.me/submissions/1d52cac7-f26c-43a0-9c87-a83ab3b6a7d4

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverLatticeBase
import Theorems.hex_e6.hex_35.Thm_GlobalTheory_CompanionTheory_LatSplit_exists_ext
import Theorems.hex_31.hex_f4.Thm_GlobalTheory_CompanionTheory_LatSplit_exists_basic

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
variable {O M : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup M] [Module O M]
namespace GlobalTheory.CompanionTheory.LatSplit
theorem _root_.solution (M' : Submodule O M) (c : O) (hc : c ≠ 0)
    (ht : ∀ (a : O) (x : M), a ≠ 0 → a • x ∈ M' → x ∈ M')
    (hS : ∀ y : M', (∀ k : ℕ, ∃ z : M', y = c ^ k • z) → y = 0)
    (hC : ∀ y : ℕ → M', (∀ k, ∃ z : M', y (k + 1) - y k = c ^ k • z) → ∃ L : M', ∀ k, ∃ z : M', L - y k = c ^ k • z) :
    ∃ s : (M ⧸ M') →ₗ[O] M, ∀ n, M'.mkQ (s n) = n := by
  obtain ⟨P, hF, h1, h2⟩ := exists_basic (N := M ⧸ M') (fun a n ha h => by
    obtain ⟨x, rfl⟩ := M'.mkQ_surjective n
    refine (Submodule.Quotient.mk_eq_zero _).2 (ht a x ha ((Submodule.Quotient.mk_eq_zero _).1 ?_))
    simpa using h) c hc
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property M'.mkQ P.subtype (Submodule.mkQ_surjective _)
  have hσ' : ∀ p : P, M'.mkQ (σ p) = p := fun p => LinearMap.congr_fun hσ p
  let W : Submodule O M := P.comap M'.mkQ
  let π : W →ₗ[O] P := M'.mkQ.restrict fun x hx => hx
  have hπ : ∀ w : W, (π w : M ⧸ M') = M'.mkQ w := fun w => rfl
  let ρ₀ : W →ₗ[O] M' := (W.subtype - σ ∘ₗ π).codRestrict M' fun w => by
    have : M'.mkQ ((w : M) - σ (π w)) = 0 := by rw [map_sub, hσ', hπ, sub_self]
    exact (Submodule.Quotient.mk_eq_zero _).1 this
  have hρ₀ : ∀ w : W, (ρ₀ w : M) = w - σ (π w) := fun w => rfl
  obtain ⟨ρ, hρ⟩ := exists_ext c W ρ₀ (fun x => by
      obtain ⟨p, hp, z, e⟩ := h1 (M'.mkQ x)
      obtain ⟨z', rfl⟩ := M'.mkQ_surjective z
      refine ⟨x - c • z', ?_, z', by abel⟩
      change M'.mkQ (x - c • z') ∈ P
      rw [map_sub, map_smul, e, add_sub_cancel_right]
      exact hp)
    (fun x hx => h2 _ (by
      have : M'.mkQ (c • x) ∈ P := hx
      rwa [map_smul] at this)) hS hC
  have hker : ∀ x ∈ M', ((ρ x : M') : M) = x := by
    intro x hx
    have hxW : x ∈ W := by
      change M'.mkQ x ∈ P
      rw [show M'.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).2 hx]
      exact P.zero_mem
    have h0 : π ⟨x, hxW⟩ = 0 := Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 hx)
    have h3 := hρ ⟨x, hxW⟩
    change ρ x = _ at h3
    rw [h3, hρ₀, h0]
    simp
  refine ⟨M'.liftQ (LinearMap.id - M'.subtype ∘ₗ ρ) ?_, fun n => ?_⟩
  · intro x hx
    simp [LinearMap.mem_ker, hker x hx, sub_eq_zero]
  · obtain ⟨x, rfl⟩ := M'.mkQ_surjective n
    have h4 : M'.mkQ ((ρ x : M') : M) = 0 := (Submodule.Quotient.mk_eq_zero _).2 (ρ x).2
    simp only [Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, map_sub]
    simpa using h4
end GlobalTheory.CompanionTheory.LatSplit
