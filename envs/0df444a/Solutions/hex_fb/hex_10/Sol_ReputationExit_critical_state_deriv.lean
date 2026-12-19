-- Prove2me | solution 1 for ReputationExit.critical_state_deriv
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:39:46.557038+00:00
-- url     : https://prove2.me/submissions/dd615099-4966-4cac-a13d-98906bddb228

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

-- ===== part P5A =====


namespace ReputationExit.P5

open MeasureTheory Set Filter Topology

noncomputable section

/-- `Q(t) = ∫_{(-∞,t)} q`. -/
def Qc (q : ℝ → ℝ) (t : ℝ) : ℝ := ∫ e in Iic t, q e

variable {q : ℝ → ℝ}

lemma Qc_sub (hqi : Integrable q) (a b : ℝ) : Qc q b - Qc q a = ∫ e in a..b, q e :=
  intervalIntegral.integral_Iic_sub_Iic hqi.integrableOn hqi.integrableOn

lemma Qc_cont (hqi : Integrable q) : Continuous (Qc q) := by
  have e : Qc q = fun b => Qc q 0 + ∫ e in (0 : ℝ)..b, q e := by
    funext b; rw [← Qc_sub hqi]; ring
  rw [e]
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun a b => hqi.intervalIntegrable) 0)

lemma Qc_strictMono (hqi : Integrable q) (hqpos : ∀ x, 0 < q x) : StrictMono (Qc q) := by
  intro a b hab
  have := intervalIntegral.intervalIntegral_pos_of_pos_on hqi.intervalIntegrable
    (fun x _ => hqpos x) hab
  rw [← Qc_sub hqi] at this; linarith

lemma Qc_nonneg (hqpos : ∀ x, 0 < q x) (t : ℝ) : 0 ≤ Qc q t :=
  setIntegral_nonneg measurableSet_Iic (fun x _ => (hqpos x).le)

lemma Qc_le_one (hqi : Integrable q) (hqpos : ∀ x, 0 < q x) (hq1 : ∫ x, q x = 1) (t : ℝ) :
    Qc q t ≤ 1 := by
  rw [← hq1]
  exact setIntegral_le_integral hqi (Eventually.of_forall (fun x => (hqpos x).le))

/-- The aggregate attack against a cutoff profile. -/
lemma attack_cutoff (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (x θ : ℝ) :
    G.attackMass ς (RegimeGame.cutoff x).1 θ = Qc G.q ((x - θ) / ς) := by
  unfold RegimeGame.attackMass RegimeGame.cutoff Qc
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
  congr 1; funext e
  simp only [Set.indicator, Set.mem_Iio]
  have : θ + ς * e < x ↔ e < (x - θ) / ς := by
    rw [lt_div_iff₀ hς]; constructor <;> intro h <;> linarith
  by_cases h : e < (x - θ) / ς
  · rw [if_pos (this.2 h), if_pos h, one_mul]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h, zero_mul]

/-- **Regime-change threshold of a cutoff profile.** If every dissident attacks exactly below
the signal `x`, the regime falls (`θ ≤ A(θ)`) exactly at the strengths `θ ≤ θ̂(x)`, and the
threshold `θ̂` is strictly increasing in the cutoff. -/
theorem cutoff_threshold (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqpos : ∀ x, 0 < G.q x)
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) :
    ∃ θh : ℝ → ℝ, StrictMono θh ∧
      ∀ x θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x := by
  -- `φ_x(θ) = Q((x-θ)/ς) - θ` is continuous and strictly decreasing
  set φ : ℝ → ℝ → ℝ := fun x θ => Qc G.q ((x - θ) / ς) - θ with hφ
  have hanti : ∀ x, StrictAnti (φ x) := by
    intro x a b hab
    have : (x - b) / ς < (x - a) / ς := div_lt_div_of_pos_right (by linarith) hς
    have := Qc_strictMono hqi hqpos this
    simp only [hφ]; linarith
  have hcont : ∀ x, Continuous (φ x) := fun x =>
    ((Qc_cont hqi).comp ((continuous_const.sub continuous_id).div_const ς)).sub continuous_id
  have hroot : ∀ x, ∃ θ, φ x θ = 0 := by
    intro x
    have h1 : 0 ≤ φ x (-1) := by
      simp only [hφ]; linarith [Qc_nonneg hqpos ((x - -1) / ς)]
    have h2 : φ x 2 ≤ 0 := by
      simp only [hφ]; linarith [Qc_le_one hqi hqpos hq1 ((x - 2) / ς)]
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' (show (-1 : ℝ) ≤ 2 by norm_num)
      (hcont x).continuousOn ⟨h2, h1⟩
    exact ⟨θ, hθ⟩
  choose θh hθh using hroot
  have hiff : ∀ x θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x := by
    intro x θ
    rw [attack_cutoff G hς]
    have : θ ≤ Qc G.q ((x - θ) / ς) ↔ 0 ≤ φ x θ := by
      simp only [hφ]; constructor <;> intro h <;> linarith
    rw [this, ← hθh x]
    exact (hanti x).le_iff_ge
  refine ⟨θh, fun x y hxy => ?_, hiff⟩
  -- `θ̂(x) < θ̂(y)`
  have h1 : φ y (θh x) > 0 := by
    have hx := hθh x
    have : (x - θh x) / ς < (y - θh x) / ς := div_lt_div_of_pos_right (by linarith) hς
    have := Qc_strictMono hqi hqpos this
    simp only [hφ] at hx ⊢; linarith
  by_contra hle; push Not at hle
  have := (hanti y).antitone hle
  rw [hθh y] at this; linarith

end

end ReputationExit.P5

-- ===== part T4G =====


namespace ReputationExit

open MeasureTheory Set Filter Topology P5

theorem critical_state_deriv_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqc : Continuous G.q)
    (hqpos : ∀ x, 0 < G.q x) (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1)
    (θh : ℝ → ℝ) (hθh : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k)
    (x : ℝ) :
    θh x = G.attackMass ς (RegimeGame.cutoff x).1 (θh x) ∧
      HasDerivAt θh (G.q ((x - θh x) / ς) / (G.q ((x - θh x) / ς) + ς)) x := by
  -- fixed-point equation
  have hfix : ∀ k, θh k = Qc G.q ((k - θh k) / ς) := by
    intro k
    have hA := attack_cutoff G hς k
    apply le_antisymm
    · have := (hθh k (θh k)).2 le_rfl; rwa [hA] at this
    · by_contra hlt; push Not at hlt
      set φ : ℝ → ℝ := fun θ => Qc G.q ((k - θ) / ς) - θ with hφ
      have hφc : Continuous φ := ((Qc_cont hqi).comp
        ((continuous_const.sub continuous_id).div_const ς)).sub continuous_id
      have hpos : 0 < φ (θh k) := by simp only [hφ]; linarith
      have hev : ∀ᶠ θ in 𝓝 (θh k), 0 < φ θ := (hφc.tendsto (θh k)).eventually (lt_mem_nhds hpos)
      have hev' : ∀ᶠ θ in 𝓝[>] (θh k), 0 < φ θ ∧ θh k < θ :=
        (hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
      obtain ⟨θ, h1, h2⟩ := hev'.exists
      have h3 : θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ := by
        rw [hA]; simp only [hφ] at h1; linarith
      have := (hθh k θ).1 h3
      linarith
  -- the auxiliary map f(u) = Q(u) + ς u and its inverse U(k) = (k - θ̂(k))/ς
  set f : ℝ → ℝ := fun u => Qc G.q u + ς * u with hf
  have hfc : Continuous f := (Qc_cont hqi).add (continuous_const.mul continuous_id)
  have hfm : StrictMono f := fun a b h =>
    add_lt_add (Qc_strictMono hqi hqpos h) (mul_lt_mul_of_pos_left h hς)
  have hfs : Function.Surjective f := by
    intro y
    have hiv := intermediate_value_univ ((y - 1) / ς) (y / ς) hfc
    have hlo : f ((y - 1) / ς) ≤ y := by
      simp only [hf]
      have := Qc_le_one hqi hqpos hq1 ((y - 1) / ς)
      rw [mul_div_cancel₀ _ hς.ne']; linarith
    have hhi : y ≤ f (y / ς) := by
      simp only [hf]
      have := Qc_nonneg hqpos (y / ς)
      rw [mul_div_cancel₀ _ hς.ne']; linarith
    obtain ⟨u, hu⟩ := hiv ⟨hlo, hhi⟩
    exact ⟨u, hu⟩
  set U : ℝ → ℝ := fun k => (k - θh k) / ς with hU
  have hfU : ∀ k, f (U k) = k := by
    intro k; simp only [hf, hU]; rw [← hfix k, mul_div_cancel₀ _ hς.ne']; ring
  set e := hfm.orderIsoOfSurjective f hfs
  have hUe : U = e.symm := by
    funext k; apply hfm.injective; rw [hfU k]
    have := e.apply_symm_apply k
    simp only [e, StrictMono.coe_orderIsoOfSurjective] at this ⊢
    exact this.symm
  have hUc : Continuous U := by rw [hUe]; exact e.symm.continuous
  -- derivative of f
  have hQ : Qc G.q = fun t => Qc G.q 0 + ∫ e in (0 : ℝ)..t, G.q e := by
    funext t; rw [← Qc_sub hqi 0 t]; ring
  have hfd : HasDerivAt f (G.q (U x) + ς) (U x) := by
    have h1 : HasDerivAt (Qc G.q) (G.q (U x)) (U x) := by
      rw [hQ]
      exact ((hqc.integral_hasStrictDerivAt 0 (U x)).hasDerivAt).const_add _
    have h2 : HasDerivAt (fun u : ℝ => ς * u) (ς * 1) (U x) := (hasDerivAt_id (U x)).const_mul ς
    rw [mul_one] at h2
    exact h1.add h2
  have hne : G.q (U x) + ς ≠ 0 := by linarith [hqpos (U x)]
  have hUd : HasDerivAt U (G.q (U x) + ς)⁻¹ x :=
    HasDerivAt.of_local_left_inverse hUc.continuousAt hfd hne
      (Eventually.of_forall (fun y => hfU y))
  have hθe : θh = fun k => k - ς * U k := by
    funext k; simp only [hU]; field_simp; ring
  refine ⟨by rw [attack_cutoff G hς]; exact hfix x, ?_⟩
  have hd := (hasDerivAt_id x).sub (hUd.const_mul ς)
  rw [hθe]
  have hval : G.q ((x - (x - ς * U x)) / ς) = G.q (U x) := by
    congr 1; field_simp; ring
  rw [hval]
  have e1 : G.q (U x) / (G.q (U x) + ς) = 1 - ς * (G.q (U x) + ς)⁻¹ := by
    field_simp; ring
  rw [e1]
  exact hd

end ReputationExit

open ReputationExit MeasureTheory Set Filter Topology in
theorem solution (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqc : Continuous G.q)
    (hqpos : ∀ x, 0 < G.q x) (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1)
    (θh : ℝ → ℝ) (hθh : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k)
    (x : ℝ) :
    θh x = G.attackMass ς (RegimeGame.cutoff x).1 (θh x) ∧
      HasDerivAt θh (G.q ((x - θh x) / ς) / (G.q ((x - θh x) / ς) + ς)) x :=
  ReputationExit.critical_state_deriv_main G hς hqc hqpos hqi hq1 θh hθh x
