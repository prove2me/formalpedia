-- Prove2me | solution 1 for ConstRegretMatch.Upper.theta_uniform_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T20:51:09.776882+00:00
-- url     : https://prove2.me/submissions/cbb3e0d1-2813-4687-bb6e-3f4a4f882c0b

import Mathlib
import Definitions.hex_48.hex_f6.Def_ConstRegretMatch_Upper_Network
import Definitions.hex_4d.hex_a4.Def_ConstRegretMatch_Upper_SPP
import Theorems.hex_6e.hex_e1.Thm_ConstRegretMatch_Upper_dual_theta
import Theorems.hex_c1.hex_25.Thm_ConstRegretMatch_Upper_eq_4_basis_inverse

open ConstRegretMatch.Upper

namespace ThetaBounds

variable {n d : ℕ}

lemma spp_dual_congr (N : MatchingNetwork n d) (r : Fin d → ℝ) {z z' : Fin d → ℝ}
    {s s' : Fin n → ℝ} (hz : Mplus z = Mplus z') (hs : Qplus s = Qplus s') (θ : Fin n → ℝ)
    (h : IsSPPDual N r z s θ) : IsSPPDual N r z' s' θ := by
  refine ⟨fun j hj => h.1 j (hs ▸ hj), fun m hm => h.2 m (hz ▸ hm)⟩

/-- A GP instance with prescribed active/under-demanded sets. -/
def Witness (N : MatchingNetwork n d) (r : Fin d → ℝ) (pr : Finset (Fin d) × Finset (Fin n)) :
    Prop :=
  ∃ lam : Fin n → ℝ, ∃ z : Fin d → ℝ, ∃ s : Fin n → ℝ, ∃ θ : Fin n → ℝ,
    IsArrivalRates lam ∧ IsGP N r lam z s ∧ Mplus z = pr.1 ∧ Qplus s = pr.2 ∧ IsSPPDual N r z s θ

open Classical in
noncomputable def thetaOf (N : MatchingNetwork n d) (r : Fin d → ℝ)
    (pr : Finset (Fin d) × Finset (Fin n)) : Fin n → ℝ :=
  if h : Witness N r pr then h.choose_spec.choose_spec.choose_spec.choose else fun _ => 1

open Classical in
noncomputable def lowVal (N : MatchingNetwork n d) (r : Fin d → ℝ)
    (x : (Finset (Fin d) × Finset (Fin n)) × Fin n) : ℝ :=
  if Witness N r x.1 ∧ x.2 ∉ x.1.2 then thetaOf N r x.1 x.2 else 1

lemma lowVal_pos (N : MatchingNetwork n d) (r : Fin d → ℝ) (hr : IsMatchValues r) (x) :
    0 < lowVal N r x := by
  unfold lowVal
  split_ifs with h
  · obtain ⟨hw, hi⟩ := h
    unfold thetaOf
    rw [dif_pos hw]
    obtain ⟨hlam, hgp, hz, hs, hθ⟩ := hw.choose_spec.choose_spec.choose_spec.choose_spec
    have := (dual_theta N r hr _ hlam _ _ hgp).2 _ hθ
    apply this.2.2.2.2
    rw [← hs] at hi
    rw [Qzero, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun h => hi (by rw [Qplus, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩)⟩
  · exact one_pos

lemma thetaOf_eq (N : MatchingNetwork n d) (r : Fin d → ℝ) (hr : IsMatchValues r)
    (lam : Fin n → ℝ) (hlam : IsArrivalRates lam) (z : Fin d → ℝ) (s : Fin n → ℝ)
    (hgp : IsGP N r lam z s) (θ : Fin n → ℝ) (hθ : IsSPPDual N r z s θ) :
    thetaOf N r (Mplus z, Qplus s) = θ := by
  have hw : Witness N r (Mplus z, Qplus s) := ⟨lam, z, s, θ, hlam, hgp, rfl, rfl, hθ⟩
  unfold thetaOf
  rw [dif_pos hw]
  obtain ⟨_, _, hz, hs, hθ'⟩ := hw.choose_spec.choose_spec.choose_spec.choose_spec
  have h2 := spp_dual_congr N r hz hs _ hθ'
  obtain ⟨θ0, _, huniq⟩ := (dual_theta N r hr lam hlam z s hgp).1
  rw [huniq _ h2, huniq _ hθ]

end ThetaBounds

open ThetaBounds

theorem solution {n d : ℕ} (N : MatchingNetwork n d) (r : Fin d → ℝ)
    (hr : IsMatchValues r) :
    ∃ θlo : ℝ, 0 < θlo ∧ ∃ θhi : ℝ, 0 ≤ θhi ∧
      ∀ (lam : Fin n → ℝ), IsArrivalRates lam →
      ∀ (z : Fin d → ℝ) (s : Fin n → ℝ), IsGP N r lam z s →
      ∀ θ : Fin n → ℝ, IsSPPDual N r z s θ →
        (∀ i, 0 ≤ θ i ∧ θ i ≤ θhi) ∧ ∀ i ∈ Qzero s, θlo ≤ θ i := by
  classical
  obtain ⟨ω, hω, hY⟩ := eq_4_basis_inverse N
  let S : Finset ℝ := insert 1 (Finset.univ.image (lowVal N r))
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hSne, ?_, (∑ m, |r m|) * ω, ?_, ?_⟩
  · obtain hmem := Finset.min'_mem S hSne
    rw [Finset.mem_insert, Finset.mem_image] at hmem
    rcases hmem with h | ⟨x, _, hx⟩
    · rw [h]; exact one_pos
    · rw [← hx]; exact lowVal_pos N r hr x
  · exact mul_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hω.le
  · intro lam hlam z s hgp θ hθ
    have hd := (dual_theta N r hr lam hlam z s hgp).2 θ hθ
    refine ⟨fun i => ⟨hd.2.1 i, ?_⟩, fun i hi => ?_⟩
    · obtain ⟨Y, hY1, -, -, -, hYb⟩ := hY r hr lam hlam z s hgp
      rw [hd.1 Y hY1 i]
      calc ∑ m : {m // m ∈ Mplus z}, r m.1 * Y (Sum.inl m) i
          ≤ ∑ m : {m // m ∈ Mplus z}, |r m.1| * ω := by
            apply Finset.sum_le_sum; intro m _
            calc r m.1 * Y (Sum.inl m) i ≤ |r m.1 * Y (Sum.inl m) i| := le_abs_self _
              _ = |r m.1| * |Y (Sum.inl m) i| := abs_mul _ _
              _ ≤ |r m.1| * ω := mul_le_mul_of_nonneg_left (hYb _ _) (abs_nonneg _)
        _ = ∑ m ∈ Mplus z, |r m| * ω := by
            rw [Finset.sum_coe_sort (Mplus z) (fun m => |r m| * ω)]
        _ ≤ ∑ m, |r m| * ω :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => mul_nonneg (abs_nonneg _) hω.le)
        _ = (∑ m, |r m|) * ω := by rw [Finset.sum_mul]
    · have hle : S.min' hSne ≤ lowVal N r ((Mplus z, Qplus s), i) :=
        Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      have hw : Witness N r (Mplus z, Qplus s) := ⟨lam, z, s, θ, hlam, hgp, rfl, rfl, hθ⟩
      have hi' : i ∉ Qplus s := by
        intro h
        rw [Qzero, Finset.mem_filter] at hi
        rw [Qplus, Finset.mem_filter] at h
        exact hi.2 h.2
      have : lowVal N r ((Mplus z, Qplus s), i) = θ i := by
        unfold lowVal
        rw [if_pos ⟨hw, hi'⟩, thetaOf_eq N r hr lam hlam z s hgp θ hθ]
      linarith
