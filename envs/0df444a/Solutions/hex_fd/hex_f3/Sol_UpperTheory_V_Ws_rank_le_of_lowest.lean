-- Prove2me | solution 1 for UpperTheory.V.Ws.rank_le_of_lowest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:56:09.701631+00:00
-- url     : https://prove2.me/submissions/45e5c257-e330-4334-b67b-76c627ede0ca

import Definitions.hex_40.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedTanDefs
import Definitions.hex_97.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedTanFlow
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws
namespace UpperTheory.V.Ws
theorem _root_.solution : ∀ {k V : Type} [Field k] [AddCommGroup V] [Module k V] (π : ℤ → V →ₗ[k] V) (T U : Submodule k V),
      (∀ p q x, π p (π q x) = if p = q then π q x else 0) → (∃ lo : ℤ, ∀ q < lo, π q = 0) →
      (∃ hi : ℤ, ∀ x, (∀ q < hi, π q x = 0) → x = 0) →
      (∀ p, ∀ x ∈ T, (∀ q < p, π q x = 0) → π p x ∈ U) → Module.rank k T ≤ Module.rank k U := by
  intro k V _ _ _ π T U h ⟨lo, hlo⟩ ⟨hi, hhi⟩ H
  let K : ℤ → Submodule k V := fun p => ⨅ q < p, LinearMap.ker (π q)
  have hK : ∀ p x, x ∈ K p ↔ ∀ q < p, π q x = 0 := fun p x => by simp [K, Submodule.mem_iInf]
  have step : ∀ (W : Submodule k V) p, Module.rank k ↥(W ⊓ K p) =
      Module.rank k ↥((W ⊓ K p).map (π p)) + Module.rank k ↥(W ⊓ K (p + 1)) := by
    intro W p
    rw [← LinearMap.rank_range_add_rank_ker ((π p).domRestrict (W ⊓ K p)), LinearMap.range_domRestrict]
    congr 1
    rw [LinearMap.ker_domRestrict]
    have e : W ⊓ K (p + 1) = (W ⊓ K p) ⊓ LinearMap.ker (π p) := by
      ext x
      simp only [Submodule.mem_inf, hK, LinearMap.mem_ker]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun q hq => h2 q (by omega)⟩, h2 p (by omega)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun q hq => ?_⟩
        rcases lt_or_eq_of_le (show q ≤ p by omega) with h4 | rfl
        exacts [h2 q h4, h3]
    rw [e, ← Submodule.map_comap_subtype (W ⊓ K p) (LinearMap.ker (π p))]
    exact (Submodule.equivMapOfInjective _ (W ⊓ K p).subtype_injective _).rank_eq
  have main : ∀ p ≤ max hi lo, Module.rank k ↥(T ⊓ K p) ≤ Module.rank k ↥(U ⊓ K p) := by
    intro p hp
    induction p, hp using Int.le_induction_down with
    | base =>
      have : T ⊓ K (max hi lo) = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        exact hhi x fun q hq => (hK _ _).1 hx.2 q (lt_max_of_lt_left hq)
      rw [this]; simp
    | pred n hn ih =>
      rw [step T, step U, sub_add_cancel]
      refine add_le_add (Submodule.rank_mono ?_) ih
      rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
      refine ⟨π (n - 1) x, ⟨H _ x h1 ((hK _ _).1 h2), (hK _ _).2 fun q hq => ?_⟩, ?_⟩
      · rw [h, if_neg hq.ne]
      · rw [h, if_pos rfl]
  have top : K lo = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact (hK _ _).2 fun q hq => by simp [hlo q hq]
  have := main lo (le_max_right _ _)
  rwa [top, inf_top_eq, inf_top_eq] at this
end UpperTheory.V.Ws
