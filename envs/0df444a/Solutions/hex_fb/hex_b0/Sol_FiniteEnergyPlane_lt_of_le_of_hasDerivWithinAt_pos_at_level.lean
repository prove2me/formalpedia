-- Prove2me | solution 1 for FiniteEnergyPlane.lt_of_le_of_hasDerivWithinAt_pos_at_level
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T22:42:04.771567+00:00
-- url     : https://prove2.me/submissions/2ec5603b-fba6-4c43-b3c2-5b11bc42152d

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field



namespace FiniteEnergyPlane

open Set Filter Topology

/-- If `g` has a positive derivative within a set `D` at `x`, and `x` is a limit of points of `D`
lying in `D ∩ T`, then some `y ∈ D ∩ T`, `y ≠ x`, has `0 < slope g x y`. -/
private lemma llr_c1_exists_slope_pos {g : ℝ → ℝ} {D T : Set ℝ} {x d : ℝ} (hd : 0 < d)
    (h : HasDerivWithinAt g d D x) (hT : (𝓝[(D ∩ T) \ {x}] x).NeBot) :
    ∃ y ∈ D ∩ T, y ≠ x ∧ 0 < slope g x y := by
  have h1 : Tendsto (slope g x) (𝓝[D \ {x}] x) (𝓝 d) := hasDerivWithinAt_iff_tendsto_slope.mp h
  have h2 : Tendsto (slope g x) (𝓝[(D ∩ T) \ {x}] x) (𝓝 d) :=
    h1.mono_left (nhdsWithin_mono _ (fun y hy => ⟨hy.1.1, hy.2⟩))
  have h3 : ∀ᶠ y in 𝓝[(D ∩ T) \ {x}] x, 0 < slope g x y ∧ y ∈ (D ∩ T) \ {x} :=
    (h2.eventually (lt_mem_nhds hd)).and self_mem_nhdsWithin
  obtain ⟨y, hy, hyT⟩ := h3.exists
  exact ⟨y, hyT.1, hyT.2, hy⟩

/-- A real function, continuous on `[s, t]`, whose derivative within `[s, t]` is positive at every
point where it takes the value `q`, cannot go from a value `≥ q` at `s` to a value `≤ q` at `t`. -/
theorem lt_of_le_of_hasDerivWithinAt_pos_at_level_aux {g : ℝ → ℝ} {s t q : ℝ} (hst : s < t)
    (hg : ContinuousOn g (Icc s t))
    (hd : ∀ u ∈ Icc s t, g u = q → ∃ d, 0 < d ∧ HasDerivWithinAt g d (Icc s t) u)
    (hs : q ≤ g s) : q < g t := by
  -- Step A: starting strictly above `q` at any `s' ∈ [s, t)`.
  have stepA : ∀ s' ∈ Ico s t, q < g s' → q < g t := by
    intro s' hs' hgs'
    by_contra hcon
    push_neg at hcon
    set S : Set ℝ := Icc s' t ∩ g ⁻¹' Iic q with hS
    have hsub : Icc s' t ⊆ Icc s t := Icc_subset_Icc hs'.1 le_rfl
    have hSc : IsClosed S :=
      (hg.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have htS : t ∈ S := ⟨⟨hs'.2.le, le_rfl⟩, hcon⟩
    have hSne : S.Nonempty := ⟨t, htS⟩
    have hSbdd : BddBelow S := ⟨s', fun u hu => hu.1.1⟩
    set u₁ := sInf S with hu₁
    have hu₁S : u₁ ∈ S := hSc.csInf_mem hSne hSbdd
    have hu₁lb : ∀ u ∈ S, u₁ ≤ u := fun u hu => csInf_le hSbdd hu
    have hu₁gt : s' < u₁ := by
      rcases eq_or_lt_of_le hu₁S.1.1 with h | h
      · exfalso
        have : g u₁ ≤ q := hu₁S.2
        rw [← h] at this
        linarith
      · exact h
    -- `g u₁ = q` by the intermediate value theorem on `[s', u₁]`.
    have hgu₁ : g u₁ = q := by
      have hcont : ContinuousOn g (Icc s' u₁) :=
        hg.mono (Icc_subset_Icc hs'.1 hu₁S.1.2)
      have hmem : q ∈ Icc (g u₁) (g s') := ⟨hu₁S.2, hgs'.le⟩
      obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc' hu₁gt.le hcont hmem
      have huS : u ∈ S := ⟨⟨hu.1, hu.2.trans hu₁S.1.2⟩, by simp [hgu]⟩
      have := hu₁lb u huS
      have hu_eq : u = u₁ := le_antisymm hu.2 this
      rw [← hu_eq, hgu]
    have hu₁I : u₁ ∈ Icc s t := ⟨hs'.1.trans hu₁gt.le, hu₁S.1.2⟩
    obtain ⟨d, hdpos, hder⟩ := hd u₁ hu₁I hgu₁
    -- points just left of `u₁` in `[s', u₁)`
    have hne : (𝓝[(Icc s t ∩ Ico s' u₁) \ {u₁}] u₁).NeBot := by
      have heq : (Icc s t ∩ Ico s' u₁) \ {u₁} = Ico s' u₁ := by
        ext y
        simp only [mem_diff, mem_inter_iff, mem_Icc, mem_Ico, mem_singleton_iff]
        constructor
        · rintro ⟨⟨_, h⟩, _⟩
          exact h
        · rintro ⟨h1, h2⟩
          exact ⟨⟨⟨hs'.1.trans h1, h2.le.trans hu₁S.1.2⟩, ⟨h1, h2⟩⟩, h2.ne⟩
      rw [heq, ← mem_closure_iff_nhdsWithin_neBot, closure_Ico hu₁gt.ne]
      exact ⟨hu₁gt.le, le_rfl⟩
    obtain ⟨y, hy, hyne, hslope⟩ := llr_c1_exists_slope_pos hdpos hder hne
    have hyI : y ∈ Ico s' u₁ := hy.2
    have hgy : q < g y := by
      by_contra hle
      push_neg at hle
      have hyS : y ∈ S := ⟨⟨hyI.1, hyI.2.le.trans hu₁S.1.2⟩, hle⟩
      have := hu₁lb y hyS
      linarith [hyI.2]
    rw [slope_def_field] at hslope
    have hden : y - u₁ < 0 := by linarith [hyI.2]
    have hnum : 0 < g y - g u₁ := by linarith
    have : (g y - g u₁) / (y - u₁) < 0 := div_neg_of_pos_of_neg hnum hden
    linarith
  rcases lt_or_eq_of_le hs with hlt | heq
  · exact stepA s ⟨le_rfl, hst⟩ hlt
  · -- `g s = q`: the function rises right after `s`.
    obtain ⟨d, hdpos, hder⟩ := hd s ⟨le_rfl, hst.le⟩ heq.symm
    have hne : (𝓝[(Icc s t ∩ Ioc s t) \ {s}] s).NeBot := by
      have heq' : (Icc s t ∩ Ioc s t) \ {s} = Ioc s t := by
        ext y
        simp only [mem_diff, mem_inter_iff, mem_Icc, mem_Ioc, mem_singleton_iff]
        constructor
        · rintro ⟨⟨_, h⟩, _⟩
          exact h
        · rintro ⟨h1, h2⟩
          exact ⟨⟨⟨h1.le, h2⟩, ⟨h1, h2⟩⟩, h1.ne'⟩
      rw [heq', ← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hst.ne]
      exact ⟨le_rfl, hst.le⟩
    obtain ⟨y, hy, hyne, hslope⟩ := llr_c1_exists_slope_pos hdpos hder hne
    have hyI : y ∈ Ioc s t := hy.2
    rw [slope_def_field] at hslope
    have hden : 0 < y - s := by linarith [hyI.1]
    have hgy : q < g y := by
      have : 0 < g y - g s := by
        by_contra hle
        push_neg at hle
        have : (g y - g s) / (y - s) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hden.le
        linarith
      linarith
    rcases eq_or_lt_of_le hyI.2 with h | h
    · rw [← h]; exact hgy
    · exact stepA y ⟨hyI.1.le, h⟩ hgy

end FiniteEnergyPlane

open FiniteEnergyPlane

open Set Filter Topology

theorem solution {g : ℝ → ℝ} {s t q : ℝ} (hst : s < t)
    (hg : ContinuousOn g (Icc s t))
    (hd : ∀ u ∈ Icc s t, g u = q → ∃ d, 0 < d ∧ HasDerivWithinAt g d (Icc s t) u)
    (hs : q ≤ g s) : q < g t :=
  lt_of_le_of_hasDerivWithinAt_pos_at_level_aux hst hg hd hs
