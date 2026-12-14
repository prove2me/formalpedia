-- Prove2me | solution 1 for ManjiJung2026RS.count_L_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @solvestairs
-- created : 2026-12-14T17:54:36.186048+00:00
-- url     : https://prove2.me/submissions/2d5a94b5-a5df-47c5-a047-4d01213c9970

import Theorems.hex_e8.hex_a4.Thm_ManjiJung2026RS_lemma_5
import Theorems.hex_1b.hex_8e.Thm_ManjiJung2026RS_formula_2
import Theorems.hex_3f.hex_d3.Thm_ManjiJung2026RS_branch_1_bijOn

open Polynomial ManjiJung2026RS Filter Topology Set

noncomputable section

namespace LeftPhase

def a : ℝ := Real.pi / 4
def w (x : ℝ) := Real.sqrt (2 * Real.cos (2 * x))
def t (x : ℝ) := 2 * Real.cos x + w x
def z (x : ℝ) := Complex.exp (x * Complex.I) - (t x : ℂ)
def phase (n : ℕ) (x : ℝ) := n * x + Complex.arg (z x)
def rate (n : ℕ) (x : ℝ) := n + (1 - 2 * Real.cos x / w x)
def branch (x : ℝ) := -(t x) ^ 2 / 2

lemma apos : 0 < a := by unfold a; positivity

lemma wpos {x : ℝ} (hx : x ∈ Ioo 0 a) : 0 < w x := by
  have ha := hx.2
  unfold a at ha
  have hc : 0 < Real.cos (2*x) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith⟩
  unfold w
  positivity

lemma im_pos {x : ℝ} (hx : x ∈ Ioc 0 a) : 0 < (z x).im := by
  have ha := hx.2
  unfold a at ha
  have hi : (z x).im = Real.sin x := by simp [z, Complex.exp_mul_I, ← Complex.ofReal_sin]
  rw [hi]
  exact Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [Real.pi_pos])

lemma start (n : ℕ) : phase n 0 = Real.pi := by
  have hz : z 0 = ((-(1 + Real.sqrt 2) : ℝ) : ℂ) := by
    simp [z, t, w]
    ring
  rw [phase, hz, Complex.arg_ofReal_of_neg (by linarith [Real.sqrt_nonneg 2]), mul_zero, zero_add]

lemma finish (n : ℕ) : phase n a = q n * Real.pi := by
  have h : Complex.arg (z a) = 3 * Real.pi / 4 := lemma_5.2.2
  rw [phase, h, a, q]
  ring

lemma cont (n : ℕ) : ContinuousOn (phase n) (Icc 0 a) := by
  intro x hx
  rcases hx.1.eq_or_lt with h | h
  · subst x
    have hg : Tendsto (fun u : ℝ => (n : ℝ) * u) (𝓝[>] 0) (𝓝 ((n : ℝ) * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    have ht : Tendsto (phase n) (𝓝[>] 0) (𝓝 Real.pi) := by
      have ht := hg.add lemma_5.2.1
      rw [mul_zero, zero_add] at ht
      exact ht
    have ho : ContinuousWithinAt (phase n) (Ioi 0) 0 := by
      rw [ContinuousWithinAt, start]
      exact ht
    apply (continuousWithinAt_Ioi_iff_Ici.mp ho).mono
    exact Icc_subset_Ici_self
  · have hz : ContinuousAt z x := by unfold z t w; fun_prop
    have hb := (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr
      (Or.inr (im_pos ⟨h, hx.2⟩).ne'))).comp hz
    exact ((continuousAt_const.mul continuousAt_id).add hb).continuousWithinAt

lemma deriv_phase (n : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 a) :
    HasDerivAt (phase n) (rate n x) x := by
  have hn : HasDerivAt (fun u : ℝ => (n : ℝ) * u) (n : ℝ) x := by
    simpa using (hasDerivAt_id' x).const_mul (n : ℝ)
  exact hn.add (lemma_5.1 x hx)

lemma wsq {x : ℝ} (hx : x ∈ Ioo 0 a) : w x ^ 2 = 4 * (Real.cos x) ^ 2 - 2 := by
  have hp := wpos hx
  rw [w, Real.sq_sqrt (Real.sqrt_pos.mp hp).le, Real.cos_two_mul]
  ring

lemma falling (n : ℕ) : StrictAntiOn (rate n) (Ioo 0 a) := by
  intro x hx y hy hxy
  have hb := hy.2
  unfold a at hb
  have hcy : 0 < Real.cos y :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi hx.1.le (by linarith [Real.pi_pos]) hxy
  have hw := wpos hx
  have hv := wpos hy
  have hlt : 2 * Real.cos x / w x < 2 * Real.cos y / w y := by
    rw [div_lt_div_iff₀ hw hv]
    have hcx := hcy.trans hc
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow, wsq hy, wsq hx]
    nlinarith [sq_lt_sq₀ hcy.le hcx.le |>.mpr hc]
  unfold rate
  linarith

lemma mvt (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ a) :
    ∃ c ∈ Ioo x y, rate n c = (phase n y - phase n x) / (y - x) :=
  exists_hasDerivAt_eq_slope (phase n) (rate n) hxy
    ((cont n).mono (Icc_subset_Icc hx hy))
    (fun _ hc => deriv_phase n ⟨hx.trans_lt hc.1, hc.2.trans_le hy⟩)

/-- Before any interior crossing at or below the final level, all values are smaller. -/
lemma earlier (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < a)
    (hb : phase n y ≤ phase n a) : phase n x < phase n y := by
  obtain ⟨u, hu, he⟩ := mvt n hx hxy hy.le
  obtain ⟨v, hv, hf⟩ := mvt n (hx.trans hxy.le) hy le_rfl
  have hu' : u ∈ Ioo 0 a := ⟨hx.trans_lt hu.1, hu.2.trans hy⟩
  have hv' : v ∈ Ioo 0 a := ⟨hu'.1.trans (hu.2.trans hv.1), hv.2⟩
  have hpos := falling n hu' hv' (hu.2.trans hv.1)
  rw [he, hf] at hpos
  have h := (div_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hy.le)).trans_lt hpos
  exact sub_pos.mp (by simpa using (lt_div_iff₀ (sub_pos.mpr hxy)).mp h)

lemma overshoot (n : ℕ) : ∃ x ∈ Ioo 0 a, phase n a < phase n x := by
  have hw : w a = 0 := by
    rw [w, a, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    simp
  have hp : 0 < Real.cos a := by rw [a, Real.cos_pi_div_four]; positivity
  have hf : Continuous (fun x => ((n : ℝ) + 1) * w x) := by unfold w; fun_prop
  have hg : Continuous (fun x => 2 * Real.cos x) := by fun_prop
  have he := ((hf.tendsto a).eventually_lt (hg.tendsto a)
    (by rw [hw, mul_zero]; positivity)).filter_mono (nhdsWithin_le_nhds (s := Iio a))
  obtain ⟨x, h, hx⟩ := (he.and (Ioo_mem_nhdsLT apos)).exists
  have hn : rate n x < 0 := by
    have hu := (lt_div_iff₀ (wpos hx)).mpr h
    unfold rate
    linarith
  obtain ⟨c, hc, heq⟩ := mvt n hx.1.le hx.2 le_rfl
  have hneg := (falling n hx ⟨hx.1.trans hc.1, hc.2⟩ hc.1).trans hn
  rw [heq] at hneg
  exact ⟨x, hx, sub_neg.mp (by simpa using (div_lt_iff₀ (sub_pos.mpr hx.2)).mp hneg)⟩

lemma cross (n : ℕ) {b : ℝ} (hl : Real.pi < b) (hu : b ≤ q n * Real.pi) :
    ∃ x ∈ Ioo 0 a, phase n x = b := by
  obtain ⟨v, hv, h⟩ := overshoot n
  rw [finish] at h
  rw [← start n] at hl
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo hv.1.le
    ((cont n).mono (Icc_subset_Icc le_rfl hv.2.le)) (show b ∈ Ioo _ _ from ⟨hl, hu.trans_lt h⟩)
  exact ⟨x, ⟨hx.1, hx.2.trans hv.2⟩, he⟩

def zeros (n : ℕ) := {x : ℝ | x ∈ Ioo 0 a ∧ Real.sin (phase n x) = 0}
def index (n : ℕ) (x : ℝ) : ℤ := ⌊phase n x / Real.pi⌋

lemma index_of_eq {n : ℕ} {x : ℝ} {k : ℤ} (h : (k : ℝ) * Real.pi = phase n x) :
    index n x = k := by
  rw [index, ← h, mul_div_cancel_right₀ _ Real.pi_pos.ne', Int.floor_intCast]

lemma index_spec {n : ℕ} {x : ℝ} (hx : x ∈ zeros n) :
    (index n x : ℝ) * Real.pi = phase n x := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hx.2
  rwa [index_of_eq hk]

/-- The extra quarter-turn bound, combined with the quarter-integrality of q. -/
lemma below_end {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ zeros n) :
    (index n x : ℝ) ≤ q n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : (index n x : ℝ) * Real.pi < (((n : ℝ) + 4) / 4) * Real.pi := by
    rw [index_spec hx, phase]
    have ha := hx.1.2
    unfold a at ha
    nlinarith [Complex.arg_le_pi (z x)]
  have he := (mul_lt_mul_iff_left₀ Real.pi_pos).mp hb
  have hi : 4 * index n x < (n : ℤ) + 4 := by
    exact_mod_cast (show 4 * (index n x : ℝ) < (n : ℝ) + 4 by linarith)
  have hj : 4 * (index n x : ℝ) ≤ (n : ℝ) + 3 := by
    exact_mod_cast (show 4 * index n x ≤ (n : ℤ) + 3 by omega)
  unfold q
  linarith

lemma level_le {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ zeros n) :
    phase n x ≤ phase n a := by
  rw [← index_spec hx, finish]
  exact mul_le_mul_of_nonneg_right (below_end hn hx) Real.pi_pos.le

lemma index_bij (n : ℕ) (hn : 2 ≤ n) : BijOn (index n) (zeros n) (Ioc 1 ⌊q n⌋) := by
  have hpi := Real.pi_pos
  refine ⟨fun x hx => ⟨?_, Int.le_floor.mpr (below_end hn hx)⟩, ?_, ?_⟩
  · have hl := earlier n le_rfl hx.1.1 hx.1.2 (level_le hn hx)
    rw [start, ← index_spec hx] at hl
    have : (1 : ℝ) < index n x := by nlinarith
    exact_mod_cast this
  · intro x hx y hy he
    have heq : phase n x = phase n y := by rw [← index_spec hx, ← index_spec hy, he]
    rcases lt_trichotomy x y with h | h | h
    · exact (earlier n hx.1.1.le h hy.1.2 (level_le hn hy)).ne heq |>.elim
    · exact h
    · exact (earlier n hy.1.1.le h hx.1.2 (level_le hn hx)).ne heq.symm |>.elim
  · intro k hk
    have hk' : (1 : ℝ) < k := by exact_mod_cast hk.1
    obtain ⟨x, hx, he⟩ := cross n (b := k * Real.pi) (by nlinarith)
      (mul_le_mul_of_nonneg_right (Int.le_floor.mp hk.2) hpi.le)
    exact ⟨x, ⟨hx, Real.sin_eq_zero_iff.mpr ⟨k, he.symm⟩⟩, index_of_eq he.symm⟩

lemma root_equiv (n : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 a) :
    (P n).IsRoot (branch x) ↔ Real.sin (phase n x) = 0 := by
  have hb := hx.2
  unfold a at hb
  have hcx : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [Real.pi_pos])
  have ht : 0 < t x := add_pos (by positivity) (wpos hx)
  have hz : z x ≠ 0 := by
    intro he
    have hi := im_pos (x := x) ⟨hx.1, hx.2.le⟩
    rw [he, Complex.zero_im] at hi
    exact lt_irrefl _ hi
  rw [IsRoot.def, branch, formula_2 n x ⟨hx.1, hx.2.le⟩ (t x) (Or.inl rfl)]
  change t x ^ n * ‖z x‖ * Real.sin (phase n x) / Real.sin x = 0 ↔ _
  simp [div_eq_zero_iff, ht.ne', hs.ne', hz]

lemma branch_bij (n : ℕ) : BijOn branch (zeros n) {y | y ∈ Ioo L (-1) ∧ (P n).IsRoot y} := by
  have h : BijOn branch (Ioo 0 a) (Ioo L (-1)) := branch_1_bijOn
  refine ⟨fun x hx => ⟨h.mapsTo hx.1, (root_equiv n hx.1).mpr hx.2⟩,
    h.injOn.mono (fun _ hx => hx.1), ?_⟩
  rintro y ⟨hy, hr⟩
  obtain ⟨x, hx, rfl⟩ := h.surjOn hy
  exact ⟨x, ⟨hx, (root_equiv n hx).mp hr⟩, rfl⟩

lemma floor_eq (n : ℕ) : ⌊q n⌋ = K n + qInt n := by
  classical
  unfold K qInt
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    rw [hk, Int.floor_intCast, Int.ceil_intCast]
    omega
  · have hl := (Int.le_ceil (q n)).lt_of_ne (fun he => h ⟨_, he⟩)
    have hu := Int.ceil_lt_add_one (q n)
    rw [add_zero, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith

end LeftPhase

open LeftPhase

theorem solution (n : ℕ) (hn : 2 ≤ n) :
    (rootsIn (P n) (Set.Ioo L (-1)) : ℤ) = K n - 1 + qInt n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : (1 : ℤ) ≤ ⌊q n⌋ := by
    rw [Int.le_floor, Int.cast_one, q]
    linarith
  rw [rootsIn, ← (branch_bij n).ncard_eq, (index_bij n hn).ncard_eq, ← Finset.coe_Ioc,
    Set.ncard_coe_finset, Int.card_Ioc, Int.toNat_of_nonneg (sub_nonneg.mpr hq), floor_eq]
  omega

end
