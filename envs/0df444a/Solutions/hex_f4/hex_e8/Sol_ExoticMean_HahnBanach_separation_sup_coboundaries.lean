-- Prove2me | solution 1 for ExoticMean.HahnBanach.separation_sup_coboundaries
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:52.805536+00:00
-- url     : https://prove2.me/submissions/60c5a359-06d4-44e6-804e-f5c5f6b78844

module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
public import Theorems.hex_04.hex_17.Thm_ExoticMean_HahnBanach_coboundaries_le_annihilable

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
    ∀ c : ℝ, ∀ w ∈ V ⊔ coboundaries R, |c| ≤ ‖c • e + w‖ := by
  intro c w hw
  obtain ⟨v, hv, d, hd, rfl⟩ := Submodule.mem_sup.mp hw
  by_contra h
  have hgap : 0 < |c| - ‖c • e + (v + d)‖ := sub_pos.mpr (lt_of_not_ge h)
  have hd' := coboundaries_le_annihilable R e V he hV hd
  obtain ⟨Q, hQ⟩ := hd' (|c| - ‖c • e + (v + d)‖) hgap
  have hlow := hsep c (Q.op v) (Q.preserves v hv)
  have htriangle : ‖c • e + Q.op v‖ ≤
      ‖Q.op (c • e + (v + d))‖ + ‖Q.op d‖ := by
    calc
      ‖c • e + Q.op v‖ = ‖Q.op (c • e + (v + d)) - Q.op d‖ := by
        congr 1
        rw [map_add, map_add, map_smul, Q.fixes]
        abel
      _ ≤ _ := norm_sub_le _ _
  have hbound := Q.bound (c • e + (v + d))
  linarith
end ExoticMean.HahnBanach
