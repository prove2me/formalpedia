-- Prove2me | solution 1 for MobilePromo.eq_A3
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:35:50.201278+00:00
-- url     : https://prove2.me/submissions/50f26f24-b0a8-4ac2-88c3-72d798905b5a

import Definitions.hex_f3.hex_9c.Def_MobilePromo_Assumption1
import Definitions.hex_ea.hex_a0.Def_MobilePromo_V

set_option autoImplicit false

open MobilePromo Set

/-- Adding the identity to a nondecreasing real function gives this lower distance bound. -/
private theorem bidDistance_le_scoreDistance {s : Set ℝ} {r : ℝ → ℝ}
    (hr : MonotoneOn r s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    |a - b| ≤ |(a + r a) - (b + r b)| := by
  rcases le_total a b with hab | hba
  · have hrab := hr ha hb hab
    rw [abs_of_nonpos (sub_nonpos.mpr hab),
      abs_of_nonpos (sub_nonpos.mpr (add_le_add hab hrab))]
    linarith
  · have hrba := hr hb ha hba
    rw [abs_of_nonneg (sub_nonneg.mpr hba),
      abs_of_nonneg (sub_nonneg.mpr (add_le_add hba hrba))]
    linarith

/-- Inequality (A-3) of Feng, Dawande, Janakiraman, and Qi. -/
theorem solution (M : Model) (h1 : Assumption1 M) (l : Fin M.L) :
    ∃ K₈ : ℝ, 0 < K₈ ∧ ∀ x ∈ UAΓ M l, ∀ y ∈ UAΓ M l,
      |bStarOf M l x.1 x.2 - bStarOf M l y.1 y.2| ≤ K₈ * (|x.1 - y.1| + ‖x.2 - y.2‖) := by
  classical
  let p : Param (M.n l) × ℝ → ℝ := fun z => M.p l z.1 z.2
  let S := M.Γ l ×ˢ M.B
  let S₀ := M.Γ₀ l ×ˢ M.B
  let d : Param (M.n l) × ℝ → ℝ := fun z => (fderivWithin ℝ p S z) (0, 1)
  let r : Param (M.n l) × ℝ → ℝ := fun z => p z / d z
  have hp : ContDiffOn ℝ 2 p S := h1.contDiffOn l
  have huB : UniqueDiffOn ℝ M.B := uniqueDiffOn_Icc M.bmin_lt_bmax
  have huS : UniqueDiffOn ℝ S := (M.isOpen_Γ l).uniqueDiffOn.prod huB
  have hS₀ : S₀ ⊆ S := Set.prod_mono (M.Γ₀_subset l) Subset.rfl
  -- The derivative of the bid slice is the joint derivative in the bid direction.
  have hslice (γ : Param (M.n l)) (hγ : γ ∈ M.Γ l) (b : ℝ) (hb : b ∈ M.B) :
      HasDerivWithinAt (M.p l γ) (d (γ, b)) M.B b := by
    have hpair : HasDerivWithinAt (fun t : ℝ => (γ, t)) (0, 1) M.B b :=
      ((hasDerivAt_const b γ).prodMk (hasDerivAt_id b)).hasDerivWithinAt
    have hz : (γ, b) ∈ S := ⟨hγ, hb⟩
    have hjoint := ((hp.differentiableOn (by norm_num)) (γ, b) hz).hasFDerivWithinAt
    exact hjoint.comp_hasDerivWithinAt b hpair (fun t ht => ⟨hγ, ht⟩)
  have hd_pos {γ : Param (M.n l)} (hγ : γ ∈ M.Γ₀ l) {b : ℝ} (hb : b ∈ M.B) :
      0 < d (γ, b) := by
    rw [← (hslice γ (M.Γ₀_subset l hγ) b hb).derivWithin (huB b hb)]
    exact h1.deriv_pos l γ hγ b hb
  have hd : ContDiffOn ℝ 1 d S :=
    (hp.fderivWithin huS (by norm_num)).clm_apply contDiffOn_const
  have hr : ContDiffOn ℝ 1 r S₀ :=
    ((hp.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).mono hS₀).div (hd.mono hS₀)
      (fun z hz => (hd_pos hz.1 hz.2).ne')
  obtain ⟨K, hK⟩ := hr.exists_lipschitzOnWith one_ne_zero
    ((M.convex_Γ₀ l).prod (convex_Icc _ _)) ((M.isCompact_Γ₀ l).prod isCompact_Icc)
  have hparam {γ δ : Param (M.n l)} (hγ : γ ∈ M.Γ₀ l) (hδ : δ ∈ M.Γ₀ l)
      {b : ℝ} (hb : b ∈ M.B) :
      |r (γ, b) - r (δ, b)| ≤ (K : ℝ) * ‖γ - δ‖ := by
    have h := hK.dist_le_mul (γ, b) (show (γ, b) ∈ S₀ from ⟨hγ, hb⟩)
      (δ, b) (show (δ, b) ∈ S₀ from ⟨hδ, hb⟩)
    have hdist : dist (γ, b) (δ, b) = ‖γ - δ‖ := by
      rw [Prod.dist_eq]
      change max (dist γ δ) (dist b b) = _
      rw [dist_self, max_eq_left dist_nonneg, dist_eq_norm]
    rwa [hdist, Real.dist_eq] at h
  -- The log derivative is positive and nonincreasing, so its reciprocal is nondecreasing.
  have hmono {γ : Param (M.n l)} (hγ : γ ∈ M.Γ₀ l) :
      MonotoneOn (fun b => r (γ, b)) M.B := by
    have hlog (b : ℝ) (hb : b ∈ M.B) :
        HasDerivWithinAt (fun t => Real.log (M.p l γ t)) (d (γ, b) / p (γ, b)) M.B b :=
      (hslice γ (M.Γ₀_subset l hγ) b hb).log (h1.pos l γ hγ b hb).ne'
    have hanti := (h1.logConcave l γ hγ).antitoneOn_derivWithin
      (fun b hb => (hlog b hb).differentiableWithinAt)
    intro a ha b hb hab
    have h := hanti ha hb hab
    rw [(hlog a ha).derivWithin (huB a ha), (hlog b hb).derivWithin (huB b hb)] at h
    change p (γ, a) / d (γ, a) ≤ p (γ, b) / d (γ, b)
    simpa only [inv_div] using
      inv_anti₀ (div_pos (hd_pos hγ hb) (h1.pos l γ hγ b hb)) h
  -- Compactness supplies a minimizer, and an interior minimizer has derivative zero.
  have hscore (x : ℝ × Param (M.n l)) (hx : x ∈ UAΓ M l) :
      bStarOf M l x.1 x.2 + r (x.2, bStarOf M l x.1 x.2) = M.e + x.1 := by
    rcases hx with ⟨_, hγ, hlow, hhigh⟩
    have hγ' := M.Γ₀_subset l hγ
    let b := bStarOf M l x.1 x.2
    have hb : b ∈ M.B := ⟨hlow.le, hhigh.le⟩
    have hderiv (t : ℝ) (ht : t ∈ M.B) :
        HasDerivWithinAt (fun u => f M l u x.1 x.2)
          (d (x.2, t) * (t - M.e - x.1) + p (x.2, t)) M.B t := by
      have hlinear := ((hasDerivAt_id t).sub_const M.e).sub_const x.1
      change HasDerivWithinAt ((M.p l x.2) * (fun u : ℝ => u - M.e - x.1))
        (d (x.2, t) * (t - M.e - x.1) + p (x.2, t)) M.B t
      simpa only [id_eq, mul_one, p, add_comm] using
        (hslice x.2 hγ' t ht).mul hlinear.hasDerivWithinAt
    have hc : ContinuousOn (fun u => f M l u x.1 x.2) M.B :=
      fun t ht => (hderiv t ht).continuousWithinAt
    obtain ⟨w, hw, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr M.bmin_lt_bmax.le) hc
    have hex : ∃ t ∈ M.B, ∀ u ∈ M.B, f M l t x.1 x.2 ≤ f M l u x.1 x.2 :=
      ⟨w, hw, fun u hu => hmin hu⟩
    have hbmin : IsMinOn (fun u => f M l u x.1 x.2) M.B b :=
      (Classical.epsilon_spec hex).2
    have hzero := (hbmin.isLocalMin (Icc_mem_nhds hlow hhigh)).hasDerivAt_eq_zero
      ((hderiv b hb).hasDerivAt (Icc_mem_nhds hlow hhigh))
    have hratio : p (x.2, b) / d (x.2, b) = -(b - M.e - x.1) := by
      apply (div_eq_iff (hd_pos hγ hb).ne').2
      linear_combination hzero
    change b + p (x.2, b) / d (x.2, b) = M.e + x.1
    rw [hratio]
    ring
  refine ⟨1 + (K : ℝ), by positivity, ?_⟩
  intro x hx y hy
  let a := bStarOf M l x.1 x.2
  let b := bStarOf M l y.1 y.2
  have ha : a ∈ M.B := ⟨hx.2.2.1.le, hx.2.2.2.le⟩
  have hb : b ∈ M.B := ⟨hy.2.2.1.le, hy.2.2.2.le⟩
  have hscorex : a + r (x.2, a) = M.e + x.1 := hscore x hx
  have hscorey : b + r (y.2, b) = M.e + y.1 := hscore y hy
  have hsplit : (a + r (x.2, a)) - (b + r (x.2, b)) =
      (x.1 - y.1) + (r (y.2, b) - r (x.2, b)) := by
    linear_combination hscorex - hscorey
  have hK₀ : 0 ≤ (K : ℝ) := K.coe_nonneg
  calc
    |a - b| ≤ |(a + r (x.2, a)) - (b + r (x.2, b))| :=
      bidDistance_le_scoreDistance (hmono hx.2.1) ha hb
    _ ≤ |x.1 - y.1| + |r (x.2, b) - r (y.2, b)| := by
      rw [hsplit, abs_sub_comm (r (x.2, b)) (r (y.2, b))]
      exact abs_add_le _ _
    _ ≤ |x.1 - y.1| + (K : ℝ) * ‖x.2 - y.2‖ :=
      add_le_add le_rfl (hparam hx.2.1 hy.2.1 hb)
    _ ≤ (1 + (K : ℝ)) * (|x.1 - y.1| + ‖x.2 - y.2‖) := by
      nlinarith [mul_nonneg hK₀ (abs_nonneg (x.1 - y.1)), norm_nonneg (x.2 - y.2)]
