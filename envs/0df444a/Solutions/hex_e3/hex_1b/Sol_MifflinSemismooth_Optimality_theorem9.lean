-- Prove2me | solution 1 for MifflinSemismooth.Optimality.theorem9
-- status  : ACCEPTED   (prove)
-- author  : @vebis
-- created : 2026-10-21T06:57:24.531468+00:00
-- url     : https://prove2.me/submissions/97c2f1fb-7b51-4cad-b3b9-b7c55a3e07ec

import Mathlib
import Definitions.hex_77.hex_a8.Def_MifflinSemismooth_Optimality_Setting

set_option autoImplicit false
open Filter Topology ClarkeGradients.Shared MifflinSemismooth.Extremal

namespace ClarkeCore

variable {n : ℕ}


/-- the filter along which the limsup defining `genDirDeriv` is taken -/
noncomputable abbrev LF (n : ℕ) : Filter (EuclideanSpace ℝ (Fin n) × ℝ) :=
  𝓝 (0 : EuclideanSpace ℝ (Fin n)) ×ˢ 𝓝[>] (0 : ℝ)

noncomputable def qf (F : (EuclideanSpace ℝ (Fin n)) → ℝ) (x d : (EuclideanSpace ℝ (Fin n))) : (EuclideanSpace ℝ (Fin n)) × ℝ → ℝ :=
  fun p => (F (x + p.1 + p.2 • d) - F (x + p.1)) / p.2

lemma genDirDeriv_eq (F : (EuclideanSpace ℝ (Fin n)) → ℝ) (x d : (EuclideanSpace ℝ (Fin n))) :
    genDirDeriv F x d = limsup (qf F x d) (LF n) := rfl

lemma snd_pos : ∀ᶠ p in LF n, 0 < p.2 := by
  have : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  exact tendsto_snd.eventually this

lemma bound_ev (F : (EuclideanSpace ℝ (Fin n)) → ℝ) (B : Set (EuclideanSpace ℝ (Fin n))) (hB : IsOpen B) (K : NNReal) (hFB : LipschitzOnWith K F B)
    (x : (EuclideanSpace ℝ (Fin n))) (hx : x ∈ B) (d : (EuclideanSpace ℝ (Fin n))) : ∀ᶠ p in LF n, |qf F x d p| ≤ K * ‖d‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hB x hx
  have hpos : 0 < r / (2 * (‖d‖ + 1)) := by positivity
  have h1 : ∀ᶠ p in LF n, p.1 ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) (r / 2) :=
    tendsto_fst.eventually (Metric.ball_mem_nhds _ (by positivity))
  have h2 : ∀ᶠ p in LF n, p.2 ∈ Set.Ioo (0:ℝ) (r / (2 * (‖d‖ + 1))) :=
    tendsto_snd.eventually (Ioo_mem_nhdsGT hpos)
  filter_upwards [h1, h2] with p hp1 hp2
  have hn1 : ‖p.1‖ < r / 2 := by simpa using hp1
  obtain ⟨hp2a, hp2b⟩ := hp2
  have hd : p.2 * ‖d‖ < r / 2 := by
    have : p.2 * ‖d‖ ≤ r / (2 * (‖d‖ + 1)) * ‖d‖ :=
      mul_le_mul_of_nonneg_right hp2b.le (norm_nonneg _)
    have h3 : r / (2 * (‖d‖ + 1)) * ‖d‖ < r / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg d]
    linarith
  have ha : x + p.1 ∈ B := hball (by simp [Metric.mem_ball, dist_eq_norm]; linarith)
  have hb : x + p.1 + p.2 • d ∈ B := hball (by
    simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    calc ‖x + p.1 + p.2 • d - x‖ = ‖p.1 + p.2 • d‖ := by congr 1; abel
      _ ≤ ‖p.1‖ + ‖p.2 • d‖ := norm_add_le _ _
      _ = ‖p.1‖ + p.2 * ‖d‖ := by rw [norm_smul, Real.norm_of_nonneg hp2a.le]
      _ < r := by linarith)
  have hdist := hFB.dist_le_mul _ hb _ ha
  rw [dist_eq_norm, dist_eq_norm] at hdist
  have e : x + p.1 + p.2 • d - (x + p.1) = p.2 • d := by abel
  rw [e, norm_smul, Real.norm_of_nonneg hp2a.le] at hdist
  simp only [qf]
  rw [abs_div, abs_of_pos hp2a, div_le_iff₀ hp2a]
  have : |F (x + p.1 + p.2 • d) - F (x + p.1)| ≤ K * (p.2 * ‖d‖) := by
    simpa [Real.norm_eq_abs] using hdist
  linarith


section lip
variable (F : (EuclideanSpace ℝ (Fin n)) → ℝ) (B : Set (EuclideanSpace ℝ (Fin n))) (hB : IsOpen B) (K : NNReal) (hFB : LipschitzOnWith K F B)
  (x : (EuclideanSpace ℝ (Fin n))) (hx : x ∈ B)
include hB hFB hx

lemma bdd_le (d : (EuclideanSpace ℝ (Fin n))) : IsBoundedUnder (· ≤ ·) (LF n) (qf F x d) := by
  refine isBoundedUnder_of_eventually_le (a := K * ‖d‖) ?_
  filter_upwards [bound_ev F B hB K hFB x hx d] with p hp using (le_abs_self _).trans hp

lemma bdd_ge (d : (EuclideanSpace ℝ (Fin n))) : IsBoundedUnder (· ≥ ·) (LF n) (qf F x d) := by
  refine isBoundedUnder_of_eventually_ge (a := -(K * ‖d‖)) ?_
  filter_upwards [bound_ev F B hB K hFB x hx d] with p hp
  have := neg_abs_le (qf F x d p)
  linarith

lemma dd_le_bound (d : (EuclideanSpace ℝ (Fin n))) : genDirDeriv F x d ≤ K * ‖d‖ := by
  rw [genDirDeriv_eq]
  refine limsup_le_of_le (bdd_ge F B hB K hFB x hx d).isCoboundedUnder_flip ?_
  filter_upwards [bound_ev F B hB K hFB x hx d] with p hp using (le_abs_self _).trans hp

lemma dd_zero : genDirDeriv F x 0 = 0 := by
  rw [genDirDeriv_eq]
  have : qf F x 0 = fun _ => 0 := by
    funext p; simp [qf]
  rw [this]
  exact limsup_const 0

lemma dd_add (d1 d2 : (EuclideanSpace ℝ (Fin n))) :
    genDirDeriv F x (d1 + d2) ≤ genDirDeriv F x d1 + genDirDeriv F x d2 := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have ev1 : ∀ᶠ p in LF n, qf F x d1 p < genDirDeriv F x d1 + ε / 2 :=
    eventually_lt_of_limsup_lt (by rw [← genDirDeriv_eq]; linarith) (bdd_le F B hB K hFB x hx d1)
  have ev2 : ∀ᶠ p in LF n, qf F x d2 p < genDirDeriv F x d2 + ε / 2 :=
    eventually_lt_of_limsup_lt (by rw [← genDirDeriv_eq]; linarith) (bdd_le F B hB K hFB x hx d2)
  have hψ : Tendsto (fun p : (EuclideanSpace ℝ (Fin n)) × ℝ => (p.1 + p.2 • d2, p.2)) (LF n) (LF n) := by
    refine Tendsto.prodMk ?_ tendsto_snd
    have h0 : Tendsto (fun p : (EuclideanSpace ℝ (Fin n)) × ℝ => p.2) (LF n) (𝓝 0) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    have := (tendsto_fst (f := 𝓝 (0 : (EuclideanSpace ℝ (Fin n)))) (g := 𝓝[>] (0:ℝ))).add (h0.smul_const d2)
    simpa using this
  have ev1' : ∀ᶠ p in LF n, qf F x d1 (p.1 + p.2 • d2, p.2) < genDirDeriv F x d1 + ε / 2 :=
    hψ.eventually ev1
  have key : ∀ᶠ p in LF n, qf F x (d1 + d2) p ≤
      genDirDeriv F x d1 + genDirDeriv F x d2 + ε := by
    filter_upwards [ev1', ev2] with p h1 h2
    have e : qf F x (d1 + d2) p = qf F x d1 (p.1 + p.2 • d2, p.2) + qf F x d2 p := by
      simp only [qf]
      have e1 : x + (p.1 + p.2 • d2) + p.2 • d1 = x + p.1 + p.2 • (d1 + d2) := by module
      have e2 : x + (p.1 + p.2 • d2) = x + p.1 + p.2 • d2 := by abel
      rw [e1, e2]; ring
    linarith
  rw [genDirDeriv_eq (d := d1 + d2)]
  exact limsup_le_of_le (bdd_ge F B hB K hFB x hx (d1 + d2)).isCoboundedUnder_flip key

lemma dd_smul_le (c : ℝ) (hc : 0 < c) (d : (EuclideanSpace ℝ (Fin n))) :
    genDirDeriv F x (c • d) ≤ c * genDirDeriv F x d := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have ev : ∀ᶠ p in LF n, qf F x d p < genDirDeriv F x d + ε / c :=
    eventually_lt_of_limsup_lt (by rw [← genDirDeriv_eq]; have : 0 < ε / c := by positivity
                                   linarith) (bdd_le F B hB K hFB x hx d)
  have hψ : Tendsto (fun p : (EuclideanSpace ℝ (Fin n)) × ℝ => (p.1, c * p.2)) (LF n) (LF n) := by
    refine Tendsto.prodMk tendsto_fst ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun p : (EuclideanSpace ℝ (Fin n)) × ℝ => p.2) (LF n) (𝓝 0) :=
        tendsto_snd.mono_right nhdsWithin_le_nhds
      simpa using h0.const_mul c
    · filter_upwards [snd_pos (n := n)] with p hp
      exact mul_pos hc hp
  have ev' : ∀ᶠ p in LF n, qf F x d (p.1, c * p.2) < genDirDeriv F x d + ε / c :=
    hψ.eventually ev
  have key : ∀ᶠ p in LF n, qf F x (c • d) p ≤ c * genDirDeriv F x d + ε := by
    filter_upwards [ev', snd_pos (n := n)] with p h1 hp
    have e : qf F x (c • d) p = c * qf F x d (p.1, c * p.2) := by
      simp only [qf]
      have e1 : p.2 • c • d = (c * p.2) • d := by rw [smul_smul, mul_comm]
      rw [e1]
      field_simp
    rw [e]
    have := mul_lt_mul_of_pos_left h1 hc
    have e2 : c * (genDirDeriv F x d + ε / c) = c * genDirDeriv F x d + ε := by field_simp
    linarith
  rw [genDirDeriv_eq (d := c • d)]
  exact limsup_le_of_le (bdd_ge F B hB K hFB x hx (c • d)).isCoboundedUnder_flip key

lemma dd_smul (c : ℝ) (hc : 0 < c) (d : (EuclideanSpace ℝ (Fin n))) :
    genDirDeriv F x (c • d) = c * genDirDeriv F x d := by
  apply le_antisymm (dd_smul_le F B hB K hFB x hx c hc d)
  have h := dd_smul_le F B hB K hFB x hx c⁻¹ (inv_pos.2 hc) (c • d)
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h
  have := mul_le_mul_of_nonneg_left h hc.le
  rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
  exact this


lemma dd_hb (f : (EuclideanSpace ℝ (Fin n)) →ₗ.[ℝ] ℝ) (hf : ∀ v : f.domain, f v ≤ genDirDeriv F x v) :
    ∃ g ∈ genGrad F x, ∀ v : f.domain, inner ℝ g (v : EuclideanSpace ℝ (Fin n)) = f v := by
  obtain ⟨G, hG1, hG2⟩ := exists_extension_of_le_sublinear f (fun v => genDirDeriv F x v)
    (fun c hc v => dd_smul F B hB K hFB x hx c hc v) (fun a b => dd_add F B hB K hFB x hx a b) hf
  refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (LinearMap.toContinuousLinearMap G), ?_, ?_⟩
  · intro d
    rw [InnerProductSpace.toDual_symm_apply]
    simpa using hG2 d
  · intro v
    rw [InnerProductSpace.toDual_symm_apply]
    simpa using hG1 v

lemma exists_mem : ∃ g, g ∈ genGrad F x := by
  let f : (EuclideanSpace ℝ (Fin n)) →ₗ.[ℝ] ℝ := ⟨⊥, 0⟩
  obtain ⟨g, hg, _⟩ := dd_hb F B hB K hFB x hx f (by
    rintro ⟨v, hv⟩
    have : v = 0 := by simpa [f] using hv
    subst this
    simp [f, dd_zero F B hB K hFB x hx])
  exact ⟨g, hg⟩

lemma exists_gg (d : (EuclideanSpace ℝ (Fin n))) :
    ∃ g ∈ genGrad F x, inner ℝ g d = genDirDeriv F x d := by
  by_cases hd : d = 0
  · subst hd
    obtain ⟨g, hg⟩ := exists_mem F B hB K hFB x hx
    exact ⟨g, hg, by simp [dd_zero F B hB K hFB x hx]⟩
  · let f : (EuclideanSpace ℝ (Fin n)) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton d (genDirDeriv F x d) hd
    obtain ⟨g, hg, hg2⟩ := dd_hb F B hB K hFB x hx f (by
      rintro ⟨v, hv⟩
      have hv' : v ∈ (ℝ ∙ d) := by simpa [f] using hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv'
      have : f ⟨c • d, hv⟩ = c • genDirDeriv F x d :=
        LinearPMap.mkSpanSingleton'_apply _ _ _ c hv
      rw [this, smul_eq_mul]
      rcases lt_trichotomy c 0 with hc | hc | hc
      · have e : c • d = (-c) • (-d) := by simp
        have h1 := dd_smul F B hB K hFB x hx (-c) (by linarith) (-d)
        have h2 := dd_add F B hB K hFB x hx d (-d)
        rw [add_neg_cancel, dd_zero F B hB K hFB x hx] at h2
        show c * genDirDeriv F x d ≤ genDirDeriv F x (c • d)
        rw [e, h1]
        nlinarith
      · subst hc; simp [dd_zero F B hB K hFB x hx]
      · exact (dd_smul F B hB K hFB x hx c hc d).symm.le)
    refine ⟨g, hg, ?_⟩
    have := hg2 ⟨d, Submodule.mem_span_singleton_self d⟩
    rw [this]
    exact LinearPMap.mkSpanSingleton_apply ℝ ℝ hd _

lemma nonempty_gg : (genGrad F x).Nonempty := exists_mem F B hB K hFB x hx

lemma convex_gg : Convex ℝ (genGrad F x) := by
  intro g1 hg1 g2 hg2 a b ha hb hab d
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1 := hg1 d
  have h2 := hg2 d
  have e : (a + b) * genDirDeriv F x d = genDirDeriv F x d := by rw [hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb, e]

lemma compact_gg : IsCompact (genGrad F x) := by
  have hcl : IsClosed (genGrad F x) := by
    have : genGrad F x = ⋂ d, {g : EuclideanSpace ℝ (Fin n) | inner ℝ g d ≤ genDirDeriv F x d} := by
      ext g; simp [genGrad]
    rw [this]
    exact isClosed_iInter (fun d => isClosed_le (continuous_id.inner continuous_const) continuous_const)
  have hbd : Bornology.IsBounded (genGrad F x) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨K, fun g hg => ?_⟩
    rw [mem_closedBall_zero_iff]
    have h1 := hg g
    have h2 := dd_le_bound F B hB K hFB x hx g
    rw [real_inner_self_eq_norm_sq] at h1
    have h3 : ‖g‖ ^ 2 ≤ K * ‖g‖ := h1.trans h2
    rcases (norm_nonneg g).eq_or_lt with h | h
    · rw [← h]; exact K.coe_nonneg
    · nlinarith
  exact Metric.isCompact_of_isClosed_isBounded hcl hbd


lemma dd_usc (d : (EuclideanSpace ℝ (Fin n))) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ y ∈ B, ‖y - x‖ < ρ → genDirDeriv F y d ≤ genDirDeriv F x d + ε := by
  have ev : ∀ᶠ p in LF n, qf F x d p < genDirDeriv F x d + ε :=
    eventually_lt_of_limsup_lt (by rw [← genDirDeriv_eq]; linarith) (bdd_le F B hB K hFB x hx d)
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.1 ev
  obtain ⟨ρ0, hρ0, hρ⟩ := Metric.eventually_nhds_iff.1 hpa
  refine ⟨ρ0 / 2, by positivity, fun y hy hyx => ?_⟩
  have hev_y : ∀ᶠ p in LF n, qf F y d p < genDirDeriv F x d + ε := by
    have h1 : ∀ᶠ p in LF n, ‖p.1‖ < ρ0 / 2 :=
      tendsto_fst.eventually (by
        have : Metric.ball (0 : (EuclideanSpace ℝ (Fin n))) (ρ0 / 2) ∈ 𝓝 (0 : (EuclideanSpace ℝ (Fin n))) :=
          Metric.ball_mem_nhds _ (by positivity)
        filter_upwards [this] with h hh using by simpa using hh)
    have h2 : ∀ᶠ p in LF n, pb p.2 := tendsto_snd.eventually hpb
    filter_upwards [h1, h2] with p hp1 hp2
    have hq : qf F y d p = qf F x d (y - x + p.1, p.2) := by
      simp only [qf]
      have e1 : x + (y - x + p.1) + p.2 • d = y + p.1 + p.2 • d := by abel
      have e2 : x + (y - x + p.1) = y + p.1 := by abel
      rw [e1, e2]
    rw [hq]
    refine hab (hρ ?_) hp2
    rw [dist_eq_norm, sub_zero]
    calc ‖y - x + p.1‖ ≤ ‖y - x‖ + ‖p.1‖ := norm_add_le _ _
      _ < ρ0 / 2 + ρ0 / 2 := add_lt_add hyx hp1
      _ = ρ0 := by ring
  rw [genDirDeriv_eq (F := F) (x := y)]
  exact limsup_le_of_le (bdd_ge F B hB K hFB y hy d).isCoboundedUnder_flip (hev_y.mono (fun _ h => h.le))

end lip


lemma key8 (F : (EuclideanSpace ℝ (Fin n)) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n))) (hX : Convex ℝ X)
    (hF : SemiconvexOn X F) (x d : (EuclideanSpace ℝ (Fin n))) (hx : x ∈ X) (hxd : x + d ∈ X)
    (hle : F (x + d) ≤ F x) :
    ∀ L, HasDirDeriv F x d L → L ≤ 0 := by
  intro L hL
  by_contra hLpos
  push_neg at hLpos
  have hq : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < (F (x + t • d) - F x) / t :=
    hL.eventually (lt_mem_nhds hLpos)
  have hI : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨t, ht1, ht2⟩ := (hq.and hI).exists
  obtain ⟨ht0, ht1'⟩ := ht2
  have hFt : F x < F (x + t • d) := by
    have := (div_pos_iff_of_pos_right ht0).1 ht1
    linarith
  have hx0 : x + t • d ∈ X := by
    have := hX hx hxd (show (0:ℝ) ≤ 1 - t by linarith) ht0.le (by ring)
    have e : (1 - t) • x + t • (x + d) = x + t • d := by module
    rwa [e] at this
  obtain ⟨hlip, hqd, hsc⟩ := hF _ hx0
  obtain ⟨r, hr, K, hK⟩ := hlip
  -- the generalized directional derivative at x0 is negative in both directions
  have neg : ∀ e : (EuclideanSpace ℝ (Fin n)), x + t • d + e ∈ X → F (x + t • d + e) < F (x + t • d) →
      genDirDeriv F (x + t • d) e < 0 := by
    intro e he hlt
    by_contra hnn
    push_neg at hnn
    have := hsc e _ he (hqd e) hnn
    linarith
  have hB := Metric.isOpen_ball (x := x + t • d) (ε := r)
  have hmem := Metric.mem_ball_self (x := x + t • d) hr
  have n1 := neg ((1 - t) • d) (by
      have e : x + t • d + (1 - t) • d = x + d := by module
      rwa [e]) (by
      have e : x + t • d + (1 - t) • d = x + d := by module
      rw [e]; linarith)
  have n2 := neg ((-t) • d) (by
      have e : x + t • d + (-t) • d = x := by module
      rwa [e]) (by
      have e : x + t • d + (-t) • d = x := by module
      rw [e]; exact hFt)
  rw [dd_smul F _ hB K hK _ hmem (1 - t) (by linarith) d] at n1
  have e3 : (-t) • d = t • (-d) := by module
  rw [e3, dd_smul F _ hB K hK _ hmem t ht0 (-d)] at n2
  have n1' : genDirDeriv F (x + t • d) d < 0 := by
    by_contra hh; push_neg at hh
    nlinarith
  have n2' : genDirDeriv F (x + t • d) (-d) < 0 := by
    by_contra hh; push_neg at hh
    nlinarith
  have h3 := dd_add F _ hB K hK _ hmem d (-d)
  rw [add_neg_cancel, dd_zero F _ hB K hK _ hmem] at h3
  linarith


lemma minim {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (xbar : EuclideanSpace ℝ (Fin n)) (hF : SemiconvexAt Set.univ F xbar)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ genGrad F xbar) :
    ∀ x, F xbar ≤ F x := by
  intro x
  obtain ⟨_, hq, hs⟩ := hF
  have hnn : 0 ≤ genDirDeriv F xbar (x - xbar) := by
    have := h0 (x - xbar)
    simpa using this
  have := hs (x - xbar) _ (Set.mem_univ _) (hq (x - xbar)) hnn
  simpa using this

lemma strict_neg {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (xbar d : EuclideanSpace ℝ (Fin n))
    (hF : SemiconvexAt Set.univ F xbar) (hlt : F (xbar + d) < F xbar) :
    genDirDeriv F xbar d < 0 := by
  obtain ⟨_, hq, hs⟩ := hF
  by_contra hnn
  push_neg at hnn
  have := hs d _ (Set.mem_univ _) (hq d) hnn
  linarith

lemma ecz {n : ℕ} (f h : EuclideanSpace ℝ (Fin n) → ℝ)
    (xbar : EuclideanSpace ℝ (Fin n)) (hf : LipschitzNear f xbar) (hh : LipschitzNear h xbar)
    (hzero : h xbar = 0) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ MifflinSemismooth.Optimality.Mmap f h xbar) :
    ∃ lam ∈ Set.Icc (0 : ℝ) 1, ∃ gbar ∈ genGrad f xbar, ∃ ghat ∈ genGrad h xbar,
      lam • gbar + (1 - lam) • ghat = 0 := by
  obtain ⟨r1, hr1, K1, hK1⟩ := hf
  obtain ⟨r2, hr2, K2, hK2⟩ := hh
  have hne1 := nonempty_gg f _ Metric.isOpen_ball K1 hK1 xbar (Metric.mem_ball_self hr1)
  have hne2 := nonempty_gg h _ Metric.isOpen_ball K2 hK2 xbar (Metric.mem_ball_self hr2)
  have hc1 := convex_gg f _ Metric.isOpen_ball K1 hK1 xbar (Metric.mem_ball_self hr1)
  have hc2 := convex_gg h _ Metric.isOpen_ball K2 hK2 xbar (Metric.mem_ball_self hr2)
  unfold MifflinSemismooth.Optimality.Mmap at h0
  rw [if_neg (by rw [hzero]; exact lt_irrefl _), if_pos hzero] at h0
  rw [convexHull_union hne1 hne2, convexHull_eq_self.2 hc1, convexHull_eq_self.2 hc2] at h0
  obtain ⟨a, ha, b, hb, hab⟩ := mem_convexJoin.1 h0
  obtain ⟨s, t, hs, ht, hst, hsum⟩ := hab
  refine ⟨s, ⟨hs, by linarith⟩, a, ha, b, hb, ?_⟩
  have : t = 1 - s := by linarith
  rw [← this]; exact hsum

lemma inner_nn {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (hh : SemiconvexOn Set.univ h) (xbar : EuclideanSpace ℝ (Fin n)) (hzero : h xbar = 0)
    (lam : ℝ) (gbar ghat : EuclideanSpace ℝ (Fin n)) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hghat : ghat ∈ genGrad h xbar) (hcomb : lam • gbar + (1 - lam) • ghat = 0) :
    ∀ x, h x ≤ 0 → 0 ≤ inner ℝ gbar (x - xbar) := by
  intro x hx
  have hle : h (xbar + (x - xbar)) ≤ h xbar := by
    rw [add_sub_cancel, hzero]; exact hx
  have hL := key8 h Set.univ convex_univ hh xbar (x - xbar) (Set.mem_univ _) (Set.mem_univ _) hle
    (genDirDeriv h xbar (x - xbar)) ((hh xbar (Set.mem_univ _)).2.1 (x - xbar))
  have h1 := hghat (x - xbar)
  have h2 : inner ℝ (lam • gbar + (1 - lam) • ghat) (x - xbar) = 0 := by rw [hcomb]; simp
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at h2
  by_contra hneg
  push_neg at hneg
  have a1 : lam * inner ℝ gbar (x - xbar) < 0 := mul_neg_of_pos_of_neg hlam hneg
  have a2 : (1 - lam) * inner ℝ ghat (x - xbar) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

end ClarkeCore

open MifflinSemismooth.Optimality in
theorem solution {n : ℕ} (f h : EuclideanSpace ℝ (Fin n) → ℝ) (hf : MifflinSemismooth.Extremal.SemiconvexOn Set.univ f)
    (hh : MifflinSemismooth.Extremal.SemiconvexOn Set.univ h) (xbar : EuclideanSpace ℝ (Fin n))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Mmap f h xbar) :
    (0 < h xbar → ∀ x, h xbar ≤ h x ∧ 0 < h x) ∧
      (h xbar ≤ 0 → IsOptimal f h xbar ∨ ∀ x, 0 ≤ h x) := by
  have hfx := hf xbar (Set.mem_univ _)
  have hhx := hh xbar (Set.mem_univ _)
  constructor
  · intro hpos x
    have h0' : (0 : EuclideanSpace ℝ (Fin n)) ∈ genGrad h xbar := by
      unfold Mmap at h0
      rw [if_neg (by linarith), if_neg (by linarith)] at h0
      exact h0
    have := ClarkeCore.minim h xbar hhx h0' x
    exact ⟨this, by linarith⟩
  · intro hle
    rcases hle.lt_or_eq with hlt | heq
    · left
      have h0' : (0 : EuclideanSpace ℝ (Fin n)) ∈ genGrad f xbar := by
        unfold Mmap at h0
        rw [if_pos hlt] at h0
        exact h0
      exact ⟨hle, fun x _ => ClarkeCore.minim f xbar hfx h0' x⟩
    · obtain ⟨lam, ⟨hl0, hl1⟩, gbar, hgbar, ghat, hghat, hcomb⟩ :=
        ClarkeCore.ecz f h xbar hfx.1 hhx.1 heq h0
      rcases hl0.lt_or_eq with hlpos | hlz
      · left
        refine ⟨hle, fun x hx => ?_⟩
        by_contra hlt
        push_neg at hlt
        have h1 := ClarkeCore.strict_neg f xbar (x - xbar) hfx (by rw [add_sub_cancel]; exact hlt)
        have h2 := hgbar (x - xbar)
        have h3 := ClarkeCore.inner_nn h hh xbar heq lam gbar ghat hlpos hl1 hghat hcomb x hx
        linarith
      · right
        subst hlz
        have h0' : (0 : EuclideanSpace ℝ (Fin n)) ∈ genGrad h xbar := by
          have hg0 : ghat = 0 := by simpa using hcomb
          rw [← hg0]; exact hghat
        have := ClarkeCore.minim h xbar hhx h0'
        intro x
        have := this x
        linarith
