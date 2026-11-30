-- Prove2me | solution 1 for HitRunGaps.Spectral.corollary_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:00:37.557537+00:00
-- url     : https://prove2.me/submissions/445d59a0-d80e-4cd9-be07-5a34d1b1942e

import Theorems.hex_51.hex_0b.Thm_HitRunGaps_Spectral_KV_smooth_ipi
import Theorems.hex_2f.hex_62.Thm_HitRunGaps_Spectral_KV_width_bound
import Theorems.hex_e5.hex_54.Thm_HitRunGaps_Spectral_KV_mollify_weakDeriv
import Theorems.hex_d1.hex_89.Thm_MeasureTheory_tendsto_eLpNorm_sub_normed_convolution

open MeasureTheory Filter
open scoped Convolution Topology
noncomputable section

namespace KVAux_C32
open HitRunGaps.Spectral HitRunGaps.Spectral.KV

section G
variable {n : ℕ} {K : Set (Space n)} {c : Space n} {r : ℝ}

lemma ball_sub (hr : 0 < r) (hball : Metric.ball c r ⊆ K) :
    Metric.ball (0 : Space n) r ⊆ (fun x => x - c) '' K := by
  intro v hv
  refine ⟨v + c, hball ?_, by simp⟩
  simpa [Metric.mem_ball, dist_eq_norm] using hv

lemma absorb (hr : 0 < r) (hball : Metric.ball c r ⊆ K) :
    Absorbent ℝ ((fun x => x - c) '' K) :=
  (absorbent_ball_zero hr).mono (ball_sub hr hball)

lemma conv_sub (hconv : Convex ℝ K) : Convex ℝ ((fun x => x - c) '' K) := by
  have h := hconv.translate (-c)
  have e : (fun x : Space n => x - c) = (fun x => -c + x) := by funext x; abel
  rw [e]; exact h

lemma g_le (hr : 0 < r) (hball : Metric.ball c r ⊆ K) (y : Space n) :
    gaugeAt K c y ≤ ‖y - c‖ / r := by
  unfold gaugeAt
  have := gauge_mono (absorbent_ball_zero hr) (ball_sub hr hball) (y - c)
  rwa [gauge_ball hr.le] at this

lemma g_nn (y : Space n) : 0 ≤ gaugeAt K c y := gauge_nonneg _

lemma g_lip (hconv : Convex ℝ K) (hr : 0 < r) (hball : Metric.ball c r ⊆ K) (y y' : Space n) :
    gaugeAt K c y ≤ gaugeAt K c y' + ‖y - y'‖ / r := by
  unfold gaugeAt
  have h1 := gauge_add_le (conv_sub (c := c) hconv) (absorb hr hball) (y' - c) (y - y')
  have h2 := gauge_mono (absorbent_ball_zero hr) (ball_sub hr hball) (y - y')
  rw [gauge_ball hr.le] at h2
  have : y' - c + (y - y') = y - c := by abel
  rw [this] at h1
  linarith

lemma g_mem (hopen : IsOpen K) (hconv : Convex ℝ K) (hr : 0 < r) (hball : Metric.ball c r ⊆ K)
    (y : Space n) : y ∈ K ↔ gaugeAt K c y < 1 := by
  have hS : IsOpen ((fun x => x - c) '' K) := by
    have := hopen.preimage (continuous_add_const c)
    convert this using 1
    ext v; simp [sub_eq_iff_eq_add]
  have h0 : (0 : Space n) ∈ (fun x => x - c) '' K := ball_sub hr hball (Metric.mem_ball_self hr)
  have := gauge_lt_one_eq_self_of_isOpen (conv_sub (c := c) hconv) h0 hS
  unfold gaugeAt
  have key : y - c ∈ {x | gauge ((fun x => x - c) '' K) x < 1} ↔ y - c ∈ (fun x => x - c) '' K := by
    rw [this]
  simp only [Set.mem_setOf_eq] at key
  rw [key]; simp

lemma g_cont (hconv : Convex ℝ K) (hr : 0 < r) (hball : Metric.ball c r ⊆ K) :
    Continuous (gaugeAt K c) := by
  have hL : LipschitzWith (Real.toNNReal (1 / r)) (gaugeAt K c) := by
    apply LipschitzWith.of_le_add_mul
    intro x y
    have := g_lip hconv hr hball x y
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    linarith [show ‖x - y‖ / r = 1 / r * ‖x - y‖ by ring]
  exact hL.continuous

end G

lemma norm_gradient_eq {n : ℕ} (F : Space n → ℝ) (x : Space n) :
    ‖gradient F x‖ = ‖fderiv ℝ F x‖ := by
  unfold gradient; exact LinearIsometryEquiv.norm_map _ _

noncomputable def cvar {n : ℕ} (A : Set (Space n)) (h : Space n → ℝ) : ℝ :=
  ∫ x in A, (h x - (volume A).toReal⁻¹ * ∫ y in A, h y) ^ 2

def shrink {n : ℕ} (K : Set (Space n)) (σ : ℝ) (c : Space n) : Set (Space n) :=
  {y | σ⁻¹ • (y - (1 - σ) • c) ∈ K}

lemma cvar_eq {n : ℕ} (A : Set (Space n)) (hAf : volume A ≠ ⊤) (h : Space n → ℝ)
    (h1 : IntegrableOn h A) (h2 : IntegrableOn (fun x => h x ^ 2) A) :
    cvar A h = (∫ x in A, h x ^ 2) - (∫ x in A, h x) ^ 2 / (volume A).toReal := by
  unfold cvar
  haveI : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hAf
  set m := (volume A).toReal⁻¹ * ∫ y in A, h y with hm
  have e : (fun x => (h x - m) ^ 2) = fun x => (h x ^ 2 - (2 * m) * h x) + m ^ 2 := by
    funext x; ring
  have i2 : Integrable (fun x => h x ^ 2) (volume.restrict A) := h2
  have i1' : Integrable (fun x => 2 * m * h x) (volume.restrict A) := h1.const_mul _
  have i12 : Integrable (fun x => h x ^ 2 - 2 * m * h x) (volume.restrict A) := i2.sub i1'
  rw [e, integral_add i12 (integrable_const _), integral_sub i2 i1', integral_const_mul,
    integral_const, smul_eq_mul]
  simp only [Measure.real, Measure.restrict_apply_univ]
  rw [hm]
  rcases eq_or_ne (volume A).toReal 0 with hM | hM
  · simp [hM]
  · field_simp; ring

lemma conv_integrals {n : ℕ} (A : Set (Space n)) (hAf : volume A ≠ ⊤) (u : ℕ → Space n → ℝ)
    (v : Space n → ℝ) (hu : ∀ k, MemLp (u k) 2 (volume.restrict A))
    (hv : MemLp v 2 (volume.restrict A))
    (hc : Tendsto (fun k => eLpNorm (u k - v) 2 (volume.restrict A)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x in A, u k x ^ 2) atTop (𝓝 (∫ x in A, v x ^ 2)) ∧
    Tendsto (fun k => ∫ x in A, u k x) atTop (𝓝 (∫ x in A, v x)) := by
  haveI : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hAf
  have hUV : Tendsto (fun k => (hu k).toLp) atTop (𝓝 hv.toLp) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hc.congr fun k => ?_
    exact eLpNorm_congr_ae (((hu k).coeFn_toLp).sub hv.coeFn_toLp).symm
  have hsq : ∀ (w : Space n → ℝ) (hw : MemLp w 2 (volume.restrict A)),
      inner ℝ hw.toLp hw.toLp = ∫ x in A, w x ^ 2 := by
    intro w hw
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hlin : ∀ (w : Space n → ℝ) (hw : MemLp w 2 (volume.restrict A)),
      inner ℝ (memLp_const (1:ℝ)).toLp hw.toLp = ∫ x in A, w x := by
    intro w hw
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw.coeFn_toLp, (memLp_const (μ := volume.restrict A) (1:ℝ)).coeFn_toLp]
      with x hx h1
    rw [hx, h1]; simp
  constructor
  · have := hUV.inner (𝕜 := ℝ) hUV
    simpa only [hsq] using this
  · have := (tendsto_const_nhds (x := (memLp_const (μ := volume.restrict A) (1:ℝ)).toLp)).inner (𝕜 := ℝ) hUV
    simpa only [hlin] using this

lemma grad_sq {n : ℕ} (F : Space n → ℝ) (x : Space n) :
    ‖gradient F x‖ ^ 2 = ∑ i, (HunterPDE.Shared.partialDeriv F i x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  congr 1
  have h1 := EuclideanSpace.inner_single_left i (1:ℝ) (gradient F x)
  simp at h1
  rw [← h1]
  rfl

lemma measurableSet_shrink {n : ℕ} (K : Set (Space n)) (hKm : MeasurableSet K) (σ : ℝ)
    (c : Space n) : MeasurableSet (shrink K σ c) :=
  hKm.preimage (by fun_prop)

lemma l2_norm_sq {n : ℕ} {K : Set (Space n)} (u : L2 K) : ‖u‖ ^ 2 = ∫ x in K, u x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]


lemma shrink_eq {n : ℕ} {σ : ℝ} (hσ : 0 < σ) (c y : Space n) :
    y = σ • (σ⁻¹ • (y - (1 - σ) • c)) + (1 - σ) • c := by
  rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul, sub_add_cancel]

lemma shrink_subset {n : ℕ} (K : Set (Space n)) (hconv : Convex ℝ K) (c : Space n) (hc : c ∈ K)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) : shrink K σ c ⊆ K := by
  intro y hy
  rw [shrink_eq hσ0 c y]
  exact hconv hy hc hσ0.le (by linarith) (by ring)

lemma shrink_mono {n : ℕ} (K : Set (Space n)) (hconv : Convex ℝ K) (c : Space n) (hc : c ∈ K)
    (σ σ' : ℝ) (hσ0 : 0 < σ) (hσσ' : σ ≤ σ') : shrink K σ c ⊆ shrink K σ' c := by
  intro y hy
  have hσ'0 : 0 < σ' := lt_of_lt_of_le hσ0 hσσ'
  set w := σ⁻¹ • (y - (1 - σ) • c) with hw
  have hy' := shrink_eq hσ0 c y
  show σ'⁻¹ • (y - (1 - σ') • c) ∈ K
  have e : σ'⁻¹ • (y - (1 - σ') • c) = (σ / σ') • w + (1 - σ / σ') • c := by
    rw [hy']
    rw [← hw]
    match_scalars <;> field_simp <;> ring
  rw [e]
  exact hconv hy hc (by positivity) (by rw [sub_nonneg, div_le_one hσ'0]; exact hσσ') (by ring)

lemma shrink_margin {n : ℕ} (K : Set (Space n)) (hconv : Convex ℝ K) (c : Space n) (r : ℝ)
    (hr : 0 < r) (hball : Metric.ball c r ⊆ K) (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∀ x ∈ shrink K σ c, Metric.closedBall x ((1 - σ) * (r / 2)) ⊆ K := by
  intro x hx z hz
  set w := σ⁻¹ • (x - (1 - σ) • c) with hw
  have hx' := shrink_eq hσ0 c x
  rw [← hw] at hx'
  have h1 : 0 < 1 - σ := by linarith
  set v := c + (1 - σ)⁻¹ • (z - x) with hv
  have hvK : v ∈ K := by
    apply hball
    rw [Metric.mem_ball, hv, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 h1.le), ← dist_eq_norm]
    rw [Metric.mem_closedBall] at hz
    calc (1 - σ)⁻¹ * dist z x ≤ (1 - σ)⁻¹ * ((1 - σ) * (r / 2)) := by gcongr
      _ = r / 2 := by field_simp
      _ < r := by linarith
  have e : z = σ • w + (1 - σ) • v := by
    rw [hv, smul_add, ← add_assoc, ← hx', smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
    abel
  rw [e]
  exact hconv hx hvK hσ0.le h1.le (by ring)

lemma shrink_iUnion {n : ℕ} (K : Set (Space n)) (hopen : IsOpen K) (hconv : Convex ℝ K)
    (c : Space n) (hc : c ∈ K) :
    ⋃ k : ℕ, shrink K (1 - 1 / ((k : ℝ) + 2)) c = K := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun k => shrink_subset K hconv c hc _ ?_ ?_
    · have : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    · have : 0 < 1 / ((k : ℝ) + 2) := by positivity
      linarith
  · intro y hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen y hy
    obtain ⟨k, hk⟩ := exists_nat_gt (‖y - c‖ / ε)
    refine Set.mem_iUnion.2 ⟨k, ?_⟩
    show (1 - 1 / ((k : ℝ) + 2))⁻¹ • (y - (1 - (1 - 1 / ((k : ℝ) + 2))) • c) ∈ K
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hs : (1 - 1 / ((k : ℝ) + 2)) = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
      field_simp; ring
    have e : (1 - 1 / ((k : ℝ) + 2))⁻¹ • (y - (1 - (1 - 1 / ((k : ℝ) + 2))) • c) - y =
        (1 / ((k : ℝ) + 1)) • (y - c) := by
      rw [hs]
      match_scalars <;> field_simp <;> ring
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [div_lt_iff₀ hε] at hk
    rw [one_div, inv_mul_lt_iff₀ (by positivity)]
    nlinarith

theorem limit_step {n : ℕ} (K : Set (Space n)) (hopen : IsOpen K) (hbdd : Bornology.IsBounded K)
    (hconv : Convex ℝ K) (c : Space n) (hc : c ∈ K) (h : Space n → ℝ)
    (hh : MemLp h 2 (volume.restrict K)) (B : ℝ)
    (hA : ∀ k : ℕ, cvar (shrink K (1 - 1 / ((k : ℝ) + 2)) c) h ≤ B) : cvar K h ≤ B := by
  have hKm := hopen.measurableSet
  have hKf : volume K ≠ ⊤ := hbdd.measure_lt_top.ne
  have hK0 : (volume K).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hopen.measure_pos volume ⟨c, hc⟩).ne' hKf).ne'
  haveI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKf
  set S : ℕ → Set (Space n) := fun k => shrink K (1 - 1 / ((k : ℝ) + 2)) c with hS
  have hσ0 : ∀ k : ℕ, 0 < 1 - 1 / ((k : ℝ) + 2) := by
    intro k
    have : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hσ1 : ∀ k : ℕ, 1 - 1 / ((k : ℝ) + 2) ≤ 1 := by
    intro k; have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hmono : Monotone S := by
    intro k l hkl
    refine shrink_mono K hconv c hc _ _ (hσ0 k) ?_
    have : 1 / ((l : ℝ) + 2) ≤ 1 / ((k : ℝ) + 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (k : ℝ) ≤ l := by exact_mod_cast hkl
      linarith
    linarith
  have hmeas : ∀ k, MeasurableSet (S k) := fun k => measurableSet_shrink K hKm _ c
  have hU : ⋃ k, S k = K := shrink_iUnion K hopen hconv c hc
  have hsub : ∀ k, S k ⊆ K := fun k => shrink_subset K hconv c hc _ (hσ0 k) (hσ1 k)
  have i1 : IntegrableOn h K := hh.integrable (by norm_num)
  have i2 : IntegrableOn (fun x => h x ^ 2) K := hh.integrable_sq
  have t2 : Tendsto (fun k => ∫ x in S k, h x ^ 2) atTop (𝓝 (∫ x in K, h x ^ 2)) := by
    have := tendsto_setIntegral_of_monotone hmeas hmono (by rw [hU]; exact i2)
    rwa [hU] at this
  have t1 : Tendsto (fun k => ∫ x in S k, h x) atTop (𝓝 (∫ x in K, h x)) := by
    have := tendsto_setIntegral_of_monotone hmeas hmono (by rw [hU]; exact i1)
    rwa [hU] at this
  have tv : Tendsto (fun k => (volume (S k)).toReal) atTop (𝓝 (volume K).toReal) := by
    have := tendsto_measure_iUnion_atTop (μ := volume) hmono
    rw [hU] at this
    exact (ENNReal.tendsto_toReal hKf).comp this
  have hcv : ∀ k, cvar (S k) h = (∫ x in S k, h x ^ 2) - (∫ x in S k, h x) ^ 2 /
      (volume (S k)).toReal := fun k =>
    cvar_eq (S k) (ne_top_of_le_ne_top hKf (measure_mono (hsub k))) h (i1.mono_set (hsub k))
      (i2.mono_set (hsub k))
  have tlim : Tendsto (fun k => cvar (S k) h) atTop (𝓝 (cvar K h)) := by
    rw [cvar_eq K hKf h i1 i2]
    simp only [hcv]
    exact t2.sub ((t1.pow 2).div tv hK0)
  exact le_of_tendsto' tlim hA

lemma shrink_gauge {n : ℕ} {K : Set (Space n)} {c : Space n} {r : ℝ} (hopen : IsOpen K)
    (hconv : Convex ℝ K) (hr : 0 < r) (hball : Metric.ball c r ⊆ K) {σ : ℝ} (hσ : 0 < σ) :
    shrink K σ c = {y | gaugeAt K c y < σ} := by
  ext y
  show σ⁻¹ • (y - (1 - σ) • c) ∈ K ↔ gaugeAt K c y < σ
  rw [g_mem hopen hconv hr hball]
  unfold gaugeAt
  have e : σ⁻¹ • (y - (1 - σ) • c) - c = σ⁻¹ • (y - c) := by
    match_scalars <;> field_simp <;> ring
  rw [e, gauge_smul_of_nonneg (inv_nonneg.2 hσ.le), smul_eq_mul, inv_mul_lt_iff₀ hσ, mul_one]

lemma front_ne {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)} (hbdd : Bornology.IsBounded K)
    (hne : K.Nonempty) : (frontier K).Nonempty := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hU : K ≠ Set.univ := by
    rintro rfl
    exact NormedSpace.unbounded_univ ℝ (Space n) hbdd
  exact nonempty_frontier_iff.2 ⟨hne, hU⟩

lemma bd_lower {n : ℕ} {K : Set (Space n)} {c : Space n} {r : ℝ} (hopen : IsOpen K)
    (hconv : Convex ℝ K) (hr : 0 < r) (hball : Metric.ball c r ⊆ K)
    (hfr : (frontier K).Nonempty) (y : Space n) :
    r * (1 - gaugeAt K c y) ≤ boundaryDistance K y := by
  unfold boundaryDistance
  rw [Metric.le_infDist hfr]
  intro b hb
  have hbK : b ∉ K := by
    intro h
    rw [hopen.frontier_eq] at hb
    exact hb.2 h
  have h1 : ¬ gaugeAt K c b < 1 := fun h => hbK ((g_mem hopen hconv hr hball b).2 h)
  have h2 := g_lip hconv hr hball b y
  rw [dist_comm, dist_eq_norm]
  have h3 : 1 - gaugeAt K c y ≤ ‖b - y‖ / r := by push Not at h1; linarith
  rw [le_div_iff₀ hr] at h3; linarith

lemma bd_upper {n : ℕ} {K : Set (Space n)} {c : Space n} {D : ℝ}
    (hD : K ⊆ Metric.closedBall c D) (hfr : (frontier K).Nonempty) (x : Space n) (hx : x ∈ K) :
    |boundaryDistance K x| ≤ 2 * D := by
  obtain ⟨b, hb⟩ := hfr
  have hb' : b ∈ Metric.closedBall c D :=
    (Metric.isClosed_closedBall.closure_subset_iff.2 hD) (frontier_subset_closure hb)
  unfold boundaryDistance
  rw [abs_of_nonneg Metric.infDist_nonneg]
  refine (Metric.infDist_le_dist_of_mem hb).trans ?_
  have := dist_triangle x c b
  rw [Metric.mem_closedBall] at hb'
  have hx' := hD hx
  rw [Metric.mem_closedBall] at hx'
  rw [dist_comm b c] at hb'
  linarith

lemma cvar_le {n : ℕ} (A : Set (Space n)) (hAf : volume A ≠ ⊤) (hV : 0 < (volume A).toReal)
    (h : Space n → ℝ) (h1 : IntegrableOn h A) (h2 : IntegrableOn (fun x => h x ^ 2) A) (z : ℝ) :
    cvar A h ≤ ∫ x in A, (h x - z) ^ 2 := by
  haveI : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hAf
  rw [cvar_eq A hAf h h1 h2]
  have e : (fun x => (h x - z) ^ 2) = fun x => (h x ^ 2 - (2 * z) * h x) + z ^ 2 := by
    funext x; ring
  have i2 : Integrable (fun x => h x ^ 2) (volume.restrict A) := h2
  have i1' : Integrable (fun x => 2 * z * h x) (volume.restrict A) := h1.const_mul _
  have i12 : Integrable (fun x => h x ^ 2 - 2 * z * h x) (volume.restrict A) := i2.sub i1'
  rw [e, integral_add i12 (integrable_const _), integral_sub i2 i1', integral_const_mul,
    integral_const, smul_eq_mul]
  simp only [Measure.real, Measure.restrict_apply_univ]
  set V := (volume A).toReal
  set S := ∫ x in A, h x
  have h0 : 0 ≤ (S - z * V) ^ 2 / V := by positivity
  have e2 : (S - z * V) ^ 2 / V = S ^ 2 / V - 2 * z * S + z ^ 2 * V := by
    field_simp; ring
  linarith

lemma radius_bdd {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)} (hb : Bornology.IsBounded K) :
    BddAbove {r : ℝ | 0 ≤ r ∧ ∃ c : Space n, Metric.ball c r ⊆ K} := by
  refine ⟨Metric.diam K, ?_⟩
  rintro r ⟨hr, c, hc⟩
  set e : Space n := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) with hedef
  have he : ‖e‖ = 1 := by simp [e]
  by_contra h
  push Not at h
  have hd0 : 0 ≤ Metric.diam K := Metric.diam_nonneg
  set t := (Metric.diam K + r) / 4 with htdef
  have ht : 0 < t := by rw [htdef]; linarith
  have h1 : c + t • e ∈ K := hc (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he,
      Real.norm_of_nonneg ht.le]; linarith)
  have h2 : c - t • e ∈ K := hc (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he,
      Real.norm_of_nonneg ht.le]; linarith)
  have h3 := Metric.dist_le_diam_of_mem hb h1 h2
  have e3 : c + t • e - (c - t • e) = (2 * t) • e := by module
  rw [dist_eq_norm, e3, norm_smul, he, Real.norm_of_nonneg (by positivity)] at h3
  linarith


theorem smooth_step {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) {c : Space n} {r D P : ℝ}
    (hr : 0 < r) (hball : Metric.ball c r ⊆ K) (hD : K ⊆ Metric.closedBall c D)
    (hP0 : 0 ≤ P) (hP : poincare K ≤ ENNReal.ofReal P) (hfr : (frontier K).Nonempty)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (F : Space n → ℝ) (hF : ContDiff ℝ 1 F) :
    cvar (shrink K σ c) F ≤ (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) / r ^ 2 *
      ∑ i, ∫ x in shrink K σ c,
        (boundaryDistance K x * HunterPDE.Shared.partialDeriv F i x) ^ 2 := by
  have hM0 : 0 ≤ 128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P := by positivity
  rw [shrink_gauge hopen hconv hr hball hσ0]
  have hTK : {y | gaugeAt K c y < σ} ⊆ K := fun y hy =>
    (g_mem hopen hconv hr hball y).2 (lt_of_lt_of_le hy hσ1)
  have hgc := g_cont hconv hr hball
  have hTm : MeasurableSet {y | gaugeAt K c y < σ} := measurableSet_lt hgc.measurable measurable_const
  have hKf : volume K ≠ ⊤ := hbdd.measure_lt_top.ne
  have hTf : volume {y | gaugeAt K c y < σ} ≠ ⊤ := ne_top_of_le_ne_top hKf (measure_mono hTK)
  have hcK : IsCompact (closure K) := hbdd.isCompact_closure
  have hI : ∀ u : Space n → ℝ, Continuous u → IntegrableOn u {y | gaugeAt K c y < σ} :=
    fun u hu => ((hu.continuousOn.integrableOn_compact hcK).mono_set subset_closure).mono_set hTK
  have hV : 0 < (volume {y | gaugeAt K c y < σ}).toReal := by
    refine ENNReal.toReal_pos ?_ hTf
    refine (isOpen_lt hgc continuous_const).measure_ne_zero volume ⟨c, ?_⟩
    show gaugeAt K c c < σ
    simp only [gaugeAt, sub_self, gauge_zero]
    exact hσ0
  obtain ⟨z, hz⟩ := smooth_ipi hn hopen hbdd hconv hr hball hD hP0 hP hσ0 hσ1 F hF
  have hFc := hF.continuous
  have hdF : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have hdc : Continuous (boundaryDistance K) := Metric.continuous_infDist_pt _
  have hpc : ∀ i, Continuous (fun x => HunterPDE.Shared.partialDeriv F i x) := fun i =>
    hdF.clm_apply continuous_const
  have key : ∫ y in {y | gaugeAt K c y < σ}, (σ - gaugeAt K c y) ^ 2 * ‖fderiv ℝ F y‖ ^ 2 ≤
      ∫ y in {y | gaugeAt K c y < σ}, (1 / r ^ 2) *
        ∑ i, (boundaryDistance K y * HunterPDE.Shared.partialDeriv F i y) ^ 2 := by
    refine setIntegral_mono_on (hI _ (((continuous_const.sub hgc).pow 2).mul (hdF.norm.pow 2)))
      (hI _ (continuous_const.mul (continuous_finset_sum _ fun i _ => (hdc.mul (hpc i)).pow 2)))
      hTm ?_
    intro y hy
    have hp : gaugeAt K c y < σ := hy
    have hb := bd_lower hopen hconv hr hball hfr y
    have hq : σ - gaugeAt K c y ≤ boundaryDistance K y / r := by
      rw [le_div_iff₀ hr]; nlinarith
    have hq0 : 0 ≤ σ - gaugeAt K c y := by linarith
    have hsq : (σ - gaugeAt K c y) ^ 2 ≤ (boundaryDistance K y / r) ^ 2 :=
      pow_le_pow_left₀ hq0 hq 2
    have hg : ‖fderiv ℝ F y‖ ^ 2 = ∑ i, (HunterPDE.Shared.partialDeriv F i y) ^ 2 := by
      rw [← norm_gradient_eq, grad_sq]
    have e : (1 / r ^ 2) * ∑ i, (boundaryDistance K y * HunterPDE.Shared.partialDeriv F i y) ^ 2 =
        (boundaryDistance K y / r) ^ 2 * ‖fderiv ℝ F y‖ ^ 2 := by
      rw [hg, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  rw [integral_const_mul, integral_finsetSum (f := fun i y => (boundaryDistance K y * HunterPDE.Shared.partialDeriv F i y) ^ 2) _
    (fun i _ => hI _ ((hdc.mul (hpc i)).pow 2))] at key
  refine (cvar_le _ hTf hV F (hI _ hFc) (hI _ (hFc.pow 2)) z).trans (hz.trans ?_)
  calc (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) *
        ∫ y in {y | gaugeAt K c y < σ}, (σ - gaugeAt K c y) ^ 2 * ‖fderiv ℝ F y‖ ^ 2
      ≤ (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) * (1 / r ^ 2 * ∑ i, ∫ y in {y | gaugeAt K c y < σ},
        (boundaryDistance K y * HunterPDE.Shared.partialDeriv F i y) ^ 2) :=
        mul_le_mul_of_nonneg_left key hM0
    _ = _ := by ring


theorem wmollify_step {n : ℕ} (K : Set (Space n)) (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K)
    (A : Set (Space n)) (hAm : MeasurableSet A) (hAK : A ⊆ K) (ρ : ℝ) (hρ : 0 < ρ)
    (hmargin : ∀ x ∈ A, Metric.closedBall x ρ ⊆ K) (L : ℝ) (hL : 0 ≤ L)
    (ω : Space n → ℝ) (hω : Continuous ω) (B : ℝ) (hB : ∀ x ∈ K, |ω x| ≤ B)
    (hS2 : ∀ F : Space n → ℝ, ContDiff ℝ 1 F →
      cvar A F ≤ L * ∑ i, ∫ x in A, (ω x * HunterPDE.Shared.partialDeriv F i x) ^ 2)
    (f : H1 K) :
    cvar A (fun y => f.val y) ≤ L * ∑ i, ∫ x in K, (ω x * f.grad i x) ^ 2 := by
  have hKm := hopen.measurableSet
  have hKf : volume K ≠ ⊤ := hbdd.measure_lt_top.ne
  have hAf : volume A ≠ ⊤ := ne_top_of_le_ne_top hKf (measure_mono hAK)
  haveI : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hAf
  set g : Space n → ℝ := K.indicator (fun y => f.val y) with hg
  set G : Fin n → Space n → ℝ := fun i => K.indicator (fun y => f.grad i y) with hG
  have hgL : MemLp g 2 volume := (memLp_indicator_iff_restrict hKm).2 (Lp.memLp f.val)
  have hGL : ∀ i, MemLp (G i) 2 volume :=
    fun i => (memLp_indicator_iff_restrict hKm).2 (Lp.memLp (f.grad i))
  have hcK : IsCompact (closure K) := hbdd.isCompact_closure
  have hgc : HasCompactSupport g := HasCompactSupport.intro hcK
    (fun x hx => Set.indicator_of_notMem (fun h => hx (subset_closure h)) _)
  have hGc : ∀ i, HasCompactSupport (G i) := fun i => HasCompactSupport.intro hcK
    (fun x hx => Set.indicator_of_notMem (fun h => hx (subset_closure h)) _)
  let ψ : ℕ → ContDiffBump (0 : Space n) := fun k =>
    ⟨ρ / (2 * ((k : ℝ) + 2)), ρ / ((k : ℝ) + 2), by positivity, by
      rw [div_lt_div_iff_of_pos_left hρ (by positivity) (by positivity)]; linarith⟩
  have hrout : ∀ k, (ψ k).rOut = ρ / ((k : ℝ) + 2) := fun k => rfl
  have hψ : Tendsto (fun k => (ψ k).rOut) atTop (𝓝 0) := by
    simp only [hrout]
    have : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact this.const_div_atTop ρ
  have hroutle : ∀ k, (ψ k).rOut ≤ ρ := by
    intro k; rw [hrout, div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  set Fk : ℕ → Space n → ℝ := fun k =>
    (ψ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g with hFk
  set Gk : ℕ → Fin n → Space n → ℝ := fun k i =>
    (ψ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G i with hGk
  have hFsm : ∀ k, ContDiff ℝ 1 (Fk k) := fun k =>
    (ψ k).hasCompactSupport_normed.contDiff_convolution_left (n := 1) _ (ψ k).contDiff_normed
      (hgL.locallyIntegrable (by norm_num))
  have hGsm : ∀ k i, ContDiff ℝ 1 (Gk k i) := fun k i =>
    (ψ k).hasCompactSupport_normed.contDiff_convolution_left (n := 1) _ (ψ k).contDiff_normed
      ((hGL i).locallyIntegrable (by norm_num))
  have hFc : ∀ k, HasCompactSupport (Fk k) := fun k =>
    (ψ k).hasCompactSupport_normed.convolution _ hgc
  have hGcc : ∀ k i, HasCompactSupport (Gk k i) := fun k i =>
    (ψ k).hasCompactSupport_normed.convolution _ (hGc i)
  have hpA : ∀ k i, ∀ x ∈ A, (ω x * HunterPDE.Shared.partialDeriv (Fk k) i x) ^ 2 =
      (ω x * Gk k i x) ^ 2 := by
    intro k i x hx
    rw [HitRunGaps.Spectral.KV.mollify_weakDeriv hopen hbdd f (ψ k)
      ((Metric.closedBall_subset_closedBall (hroutle k)).trans (hmargin x hx)) i]
  have hIA : ∀ u : Space n → ℝ, Continuous u → IntegrableOn u A := fun u hu =>
    ((hu.continuousOn.integrableOn_compact hcK).mono_set subset_closure).mono_set hAK
  have hstep : ∀ k, cvar A (Fk k) ≤ L * ∑ i, ∫ x in A, (ω x * Gk k i x) ^ 2 := by
    intro k
    have h := hS2 (Fk k) (hFsm k)
    rwa [Finset.sum_congr rfl fun i _ => setIntegral_congr_fun hAm (hpA k i)] at h
  have hωB : ∀ x ∈ A, ‖ω x‖ ≤ B := fun x hx => by
    rw [Real.norm_eq_abs]; exact hB x (hAK hx)
  have hmulLp : ∀ u : Space n → ℝ, MemLp u 2 (volume.restrict A) →
      MemLp (fun x => ω x * u x) 2 (volume.restrict A) := by
    intro u hu
    refine MemLp.of_le_mul (c := B) hu (hω.aestronglyMeasurable.mul hu.1) ?_
    refine (ae_restrict_iff' hAm).2 (Eventually.of_forall fun x hx => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hωB x hx) (norm_nonneg _)
  have hwconv : ∀ (u : Space n → ℝ) (uk : ℕ → Space n → ℝ),
      Tendsto (fun k => eLpNorm (uk k - u) 2 (volume.restrict A)) atTop (𝓝 0) →
      Tendsto (fun k => eLpNorm ((fun x => ω x * uk k x) - fun x => ω x * u x) 2
        (volume.restrict A)) atTop (𝓝 0) := by
    intro u uk h
    have h2 : Tendsto (fun k => ENNReal.ofReal B * eLpNorm (uk k - u) 2 (volume.restrict A))
        atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.ofReal_ne_top (r := B)))
      rwa [mul_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le)
      (fun k => ?_)
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2
    refine (ae_restrict_iff' hAm).2 (Eventually.of_forall fun x hx => ?_)
    simp only [Pi.sub_apply]
    rw [← mul_sub, norm_mul]; exact mul_le_mul_of_nonneg_right (hωB x hx) (norm_nonneg _)
  have hconv : ∀ (u : Space n → ℝ), MemLp u 2 volume → ∀ (uk : ℕ → Space n → ℝ),
      (∀ k, uk k = (ψ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) →
      Tendsto (fun k => eLpNorm (uk k - u) 2 (volume.restrict A)) atTop (𝓝 0) := by
    intro u hu uk huk
    have h0 := MeasureTheory.tendsto_eLpNorm_sub_normed_convolution (p := 2) (by norm_num)
      (by norm_num) ψ hψ u hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => bot_le) (fun k => ?_)
    calc eLpNorm (uk k - u) 2 (volume.restrict A) ≤ eLpNorm (uk k - u) 2 volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = _ := by rw [eLpNorm_sub_comm, huk k]
  obtain ⟨hsqF, hlinF⟩ := conv_integrals A hAf Fk g
    (fun k => ((hFsm k).continuous.memLp_of_hasCompactSupport (hFc k)).restrict A)
    (hgL.restrict A) (hconv g hgL Fk (fun k => rfl))
  have hsqG : ∀ i, Tendsto (fun k => ∫ x in A, (ω x * Gk k i x) ^ 2) atTop
      (𝓝 (∫ x in A, (ω x * G i x) ^ 2)) :=
    fun i => (conv_integrals A hAf (fun k => fun x => ω x * Gk k i x) (fun x => ω x * G i x)
      (fun k => hmulLp _
        (((hGsm k i).continuous.memLp_of_hasCompactSupport (hGcc k i)).restrict A))
      (hmulLp _ ((hGL i).restrict A))
      (hwconv _ _ (hconv (G i) (hGL i) (fun k => Gk k i) (fun k => rfl)))).1
  have hcv : Tendsto (fun k => cvar A (Fk k)) atTop (𝓝 (cvar A g)) := by
    have e1 : ∀ k, cvar A (Fk k) = (∫ x in A, Fk k x ^ 2) - (∫ x in A, Fk k x) ^ 2 /
        (volume A).toReal := fun k =>
      cvar_eq A hAf _ (hIA _ (hFsm k).continuous) (hIA _ ((hFsm k).continuous.pow 2))
    rw [cvar_eq A hAf g ((hgL.restrict A).integrable (by norm_num)) (hgL.restrict A).integrable_sq]
    simp only [e1]
    exact hsqF.sub ((hlinF.pow 2).div_const _)
  have hR : Tendsto (fun k => L * ∑ i, ∫ x in A, (ω x * Gk k i x) ^ 2) atTop
      (𝓝 (L * ∑ i, ∫ x in A, (ω x * G i x) ^ 2)) :=
    (tendsto_finsetSum _ (fun i _ => hsqG i)).const_mul L
  have hlim : cvar A g ≤ L * ∑ i, ∫ x in A, (ω x * G i x) ^ 2 := le_of_tendsto_of_tendsto' hcv hR hstep
  have e : ∀ x ∈ A, g x = f.val x := fun x hx => Set.indicator_of_mem (hAK hx) _
  have hcg : cvar A g = cvar A (fun y => f.val y) := by
    unfold cvar
    rw [setIntegral_congr_fun hAm e]
    exact setIntegral_congr_fun hAm (fun x hx => by simp only; rw [e x hx])
  have hGb : ∀ i, ∫ x in A, (ω x * G i x) ^ 2 ≤ ∫ x in K, (ω x * f.grad i x) ^ 2 := by
    intro i
    rw [setIntegral_congr_fun hAm (fun x hx => by
      simp only [hG]; rw [Set.indicator_of_mem (hAK hx)])]
    have hK2 : MemLp (fun x => ω x * f.grad i x) 2 (volume.restrict K) :=
      MemLp.of_le_mul (c := B) (Lp.memLp (f.grad i))
        (hω.aestronglyMeasurable.mul (Lp.memLp (f.grad i)).1)
        ((ae_restrict_iff' hKm).2 (Eventually.of_forall fun x hx => by
          rw [norm_mul, Real.norm_eq_abs (ω x)]
          exact mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _)))
    exact setIntegral_mono_set hK2.integrable_sq (Eventually.of_forall fun x => sq_nonneg _)
      hAK.eventuallyLE
  rw [← hcg]
  exact hlim.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hGb i) hL)


theorem main_real {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) {c : Space n} {r D P : ℝ}
    (hr : 0 < r) (hball : Metric.ball c r ⊆ K) (hD : K ⊆ Metric.closedBall c D)
    (hP0 : 0 ≤ P) (hP : poincare K ≤ ENNReal.ofReal P) (f : H1 K) :
    cvar K (fun y => f.val y) ≤ (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) / r ^ 2 *
      ∑ i, ∫ x in K, (boundaryDistance K x * f.grad i x) ^ 2 := by
  have hc : c ∈ K := hball (Metric.mem_ball_self hr)
  have hfr := front_ne hn hbdd ⟨c, hc⟩
  have hKm := hopen.measurableSet
  have hL : 0 ≤ (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) / r ^ 2 := by positivity
  refine limit_step K hopen hbdd hconv c hc _ (Lp.memLp f.val) _ fun k => ?_
  have hσ0 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
    have : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hσ1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
    have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hρ : 0 < (1 - (1 - 1 / ((k : ℝ) + 2))) * (r / 2) := by
    have : 0 < 1 - (1 - 1 / ((k : ℝ) + 2)) := by linarith
    positivity
  exact wmollify_step K hopen hbdd _ (measurableSet_shrink K hKm _ c)
    (shrink_subset K hconv c hc _ hσ0 hσ1.le) _ hρ
    (shrink_margin K hconv c r hr hball _ hσ0 hσ1) _ hL (boundaryDistance K)
    (Metric.continuous_infDist_pt _) (2 * D) (bd_upper hD hfr)
    (fun F hF => smooth_step hn hopen hbdd hconv hr hball hD hP0 hP hfr hσ0 hσ1.le F hF) f

theorem ip_bound {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) {c : Space n} {r D P : ℝ}
    (hr : 0 < r) (hball : Metric.ball c r ⊆ K) (hD : K ⊆ Metric.closedBall c D)
    (hP0 : 0 ≤ P) (hP : poincare K ≤ ENNReal.ofReal P) :
    improvedPoincare K ≤ ENNReal.ofReal ((128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) / r ^ 2) := by
  have hKf : volume K ≠ ⊤ := hbdd.measure_lt_top.ne
  haveI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKf
  have hKm := hopen.measurableSet
  have hc : c ∈ K := hball (Metric.mem_ball_self hr)
  have hfr := front_ne hn hbdd ⟨c, hc⟩
  apply sInf_le
  intro f
  have main := main_real hn hopen hbdd hconv hr hball hD hP0 hP f
  set m := (volume K).toReal⁻¹ * ∫ x in K, f.val x with hm
  have hint : Integrable (fun x => (f.val x - m) ^ 2) (volume.restrict K) :=
    ((Lp.memLp f.val).sub (memLp_const m)).integrable_sq
  have ev : HitRunGaps.Spectral.variance f.val =
      ENNReal.ofReal (cvar K (fun y => f.val y)) := by
    show ∫⁻ x in K, ENNReal.ofReal ((f.val x - m) ^ 2) = _
    rw [cvar, ← hm, ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => sq_nonneg _)]
  have hK2 : ∀ i, Integrable (fun x => (boundaryDistance K x * f.grad i x) ^ 2)
      (volume.restrict K) := fun i =>
    (MemLp.of_le_mul (c := 2 * D) (Lp.memLp (f.grad i))
      ((Metric.continuous_infDist_pt _).aestronglyMeasurable.mul (Lp.memLp (f.grad i)).1)
      ((ae_restrict_iff' hKm).2 (Eventually.of_forall fun x hx => by
        have hb := bd_upper hD hfr x hx
        unfold boundaryDistance at hb
        rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)))).integrable_sq
  have ee : weightedEnergy K (fun i => f.grad i) =
      ENNReal.ofReal (∑ i, ∫ x in K, (boundaryDistance K x * f.grad i x) ^ 2) := by
    rw [← integral_finsetSum (f := fun i x => (boundaryDistance K x * f.grad i x) ^ 2) _
      (fun i _ => hK2 i), ofReal_integral_eq_lintegral_ofReal
      (integrable_finset_sum _ fun i _ => hK2 i)
      (Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)]
    unfold weightedEnergy
    refine lintegral_congr fun x => ?_
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [ev, ee, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal main

end KVAux_C32

open HitRunGaps.Spectral HitRunGaps.Spectral.KV

theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
    ∀ K : Set (Space n), IsConvexBody K →
    0 < inradius K ∧
    improvedPoincare (interior K) ≤ ENNReal.ofReal C * (n : ENNReal) ^ 2 *
      poincare (interior K) / ENNReal.ofReal ((inradius K) ^ 2) := by
  refine ⟨131104, by norm_num, fun n hn K hK => ?_⟩
  obtain ⟨-, hbddK, hconvK, hne⟩ := hK
  have hn1 : 1 ≤ n := hn
  have hopen : IsOpen (interior K) := isOpen_interior
  have hbdd : Bornology.IsBounded (interior K) := hbddK.subset interior_subset
  have hconv : Convex ℝ (interior K) := hconvK.interior
  have hbdA := KVAux_C32.radius_bdd hn1 hbddK
  obtain ⟨c0, hc0⟩ := hne
  obtain ⟨r0, hr0, hb0⟩ := Metric.isOpen_iff.1 hopen c0 hc0
  have hmem0 : r0 ∈ {r : ℝ | 0 ≤ r ∧ ∃ c : Space n, Metric.ball c r ⊆ K} :=
    ⟨hr0.le, c0, hb0.trans interior_subset⟩
  have hρ : 0 < inradius K := lt_of_lt_of_le hr0 (le_csSup hbdA hmem0)
  refine ⟨hρ, ?_⟩
  have hballs : ∀ r, 0 < r → r < inradius K → ∃ c, Metric.ball c r ⊆ interior K := by
    intro r hr hrl
    obtain ⟨r', ⟨_, c, hc⟩, hrr'⟩ := exists_lt_of_lt_csSup ⟨r0, hmem0⟩ hrl
    exact ⟨c, Metric.isOpen_ball.subset_interior_iff.2
      ((Metric.ball_subset_ball hrr'.le).trans hc)⟩
  by_cases hPt : poincare (interior K) = ⊤
  · rw [hPt]
    have h1 : ENNReal.ofReal 131104 * (n : ENNReal) ^ 2 ≠ 0 := by
      apply mul_ne_zero
      · simp
      · exact pow_ne_zero _ (by exact_mod_cast hn.ne')
    rw [ENNReal.mul_top h1, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact le_top
  have hPe : poincare (interior K) = ENNReal.ofReal (poincare (interior K)).toReal :=
    (ENNReal.ofReal_toReal hPt).symm
  have hP0 : 0 ≤ (poincare (interior K)).toReal := ENNReal.toReal_nonneg
  have hD2 : (32 * (n : ℝ) * Real.sqrt (poincare (interior K)).toReal) ^ 2 =
      1024 * (n : ℝ) ^ 2 * (poincare (interior K)).toReal := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hP0]; ring
  have hD0 : 0 ≤ 32 * (n : ℝ) * Real.sqrt (poincare (interior K)).toReal := by positivity
  have hD : ∀ c ∈ interior K, interior K ⊆
      Metric.closedBall c (32 * (n : ℝ) * Real.sqrt (poincare (interior K)).toReal) := by
    intro c hc x hx
    have hw := (width_bound hn1 hopen hbdd hconv hx hc).1
    rw [hPe] at hw
    have e : (1024 : ENNReal) * (n : ENNReal) ^ 2 * ENNReal.ofReal (poincare (interior K)).toReal =
        ENNReal.ofReal (1024 * (n : ℝ) ^ 2 * (poincare (interior K)).toReal) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      norm_num
    rw [e, ENNReal.ofReal_le_ofReal_iff (by positivity), ← hD2] at hw
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hcon
    push Not at hcon
    nlinarith [norm_nonneg (x - c)]
  have hkey : ∀ r, 0 < r → r < inradius K → improvedPoincare (interior K) ≤
      ENNReal.ofReal (131104 * (n : ℝ) ^ 2 * (poincare (interior K)).toReal / r ^ 2) := by
    intro r hr hrl
    obtain ⟨c, hc⟩ := hballs r hr hrl
    have := KVAux_C32.ip_bound hn1 hopen hbdd hconv hr hc
      (hD c (hc (Metric.mem_ball_self hr))) hP0 hPe.le
    rwa [hD2, show 128 * (1024 * (n : ℝ) ^ 2 * (poincare (interior K)).toReal) +
      32 * (n : ℝ) ^ 2 * (poincare (interior K)).toReal =
      131104 * (n : ℝ) ^ 2 * (poincare (interior K)).toReal by ring] at this
  have hfin : improvedPoincare (interior K) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkey (inradius K / 2) (by positivity) (by linarith))
  have hlim : (improvedPoincare (interior K)).toReal ≤
      131104 * (n : ℝ) ^ 2 * (poincare (interior K)).toReal / inradius K ^ 2 := by
    have hca : ContinuousAt (fun r : ℝ =>
        131104 * (n : ℝ) ^ 2 * (poincare (interior K)).toReal / r ^ 2) (inradius K) :=
      continuousAt_const.div (continuousAt_id.pow 2) (by positivity)
    have ht : Tendsto (fun r : ℝ =>
        131104 * (n : ℝ) ^ 2 * (poincare (interior K)).toReal / r ^ 2) (𝓝[<] inradius K)
        (𝓝 (131104 * (n : ℝ) ^ 2 * (poincare (interior K)).toReal / inradius K ^ 2)) :=
      hca.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT hρ] with r hr
    exact ENNReal.toReal_le_of_le_ofReal (by have := hr.1; positivity) (hkey r hr.1 hr.2)
  rw [← ENNReal.ofReal_toReal hfin, hPe]
  refine (ENNReal.ofReal_le_ofReal hlim).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
