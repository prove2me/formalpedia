-- Prove2me | solution 1 for ExoticMean.HahnBanach.exists_invariant_extension
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:19.055638+00:00
-- url     : https://prove2.me/submissions/7091b71a-8664-4221-8482-faf6ec6b6675

module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
public import Theorems.hex_f4.hex_e8.Thm_ExoticMean_HahnBanach_separation_sup_coboundaries
public import Theorems.hex_29.hex_9e.Thm_ExoticMean_HahnBanach_extend_from_separation

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open ExoticMean ExoticMean.HahnBanach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace ExoticMean.HahnBanach
theorem _root_.solution (R : Action E) (e : E) (V : Submodule ℝ E)
    (he : ∀ a, R.T a e = e)
    (hV : ∀ a x, x ∈ V → R.T a x ∈ V)
    (hsep : ∀ c : ℝ, ∀ v ∈ V, |c| ≤ ‖c • e + v‖) :
    ∃ m : E →L[ℝ] ℝ,
      ‖m‖ ≤ 1 ∧ m e = 1 ∧ (∀ v ∈ V, m v = 0) ∧
      ∀ a x, m (R.T a x) = m x := by
  obtain ⟨m, hnorm, he', hW⟩ := extend_from_separation e (V ⊔ coboundaries R)
    (separation_sup_coboundaries R e V he hV hsep)
  refine ⟨m, hnorm, he', ?_, ?_⟩
  · intro v hv
    exact hW v (Submodule.mem_sup.mpr ⟨v, hv, 0, (coboundaries R).zero_mem,
      by simp⟩)
  · intro a x
    have hd : R.T a x - x ∈ coboundaries R :=
      Submodule.subset_span ⟨a, x, rfl⟩
    have h := hW (R.T a x - x)
      (Submodule.mem_sup.mpr ⟨0, V.zero_mem, R.T a x - x, hd, by simp⟩)
    rw [map_sub] at h
    exact sub_eq_zero.mp h
end ExoticMean.HahnBanach
