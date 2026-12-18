-- Prove2me | solution 1 for ReputationExit.laplacian_uniform
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:24:41.914584+00:00
-- url     : https://prove2.me/submissions/c9a13292-2e7d-4395-8e77-04b406e1c44a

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

-- ===== part T2E =====


namespace ReputationExit.T2

open MeasureTheory Set Filter Topology

noncomputable section

variable {q : ℝ → ℝ}

lemma Qc_atTop (hqi : Integrable q) (hq1 : ∫ x, q x = 1) :
    Tendsto (P5.Qc q) atTop (𝓝 1) := by
  have h := tendsto_setIntegral_of_monotone (μ := volume) (f := q) (s := fun t : ℝ => Iic t)
    (fun t => measurableSet_Iic) (fun a b hab => Iic_subset_Iic.2 hab)
    (by rw [iUnion_Iic]; exact hqi.integrableOn)
  rw [iUnion_Iic, setIntegral_univ, hq1] at h
  exact h

lemma Qc_atBot : Tendsto (P5.Qc q) atBot (𝓝 0) :=
  tendsto_integral_Iic_zero tendsto_id

lemma div_atTop {a : ℝ} (ha : 0 < a) : Tendsto (fun ς : ℝ => a / ς) (𝓝[>] 0) atTop := by
  simp_rw [div_eq_mul_inv]
  exact tendsto_inv_nhdsGT_zero.const_mul_atTop ha

end

end ReputationExit.T2

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem threshold_small_noise_main (G : RegimeGame) (hqpos : ∀ x, 0 < G.q x)
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (x : ℝ) (θh : ℝ → ℝ)
    (hθh : ∀ ς > 0, ∀ θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh ς) :
    Tendsto θh (𝓝[>] 0) (𝓝 (max 0 (min x 1))) := by
  set m := max 0 (min x 1) with hm
  have hA : ∀ ς > 0, ∀ θ, G.attackMass ς (RegimeGame.cutoff x).1 θ = P5.Qc G.q ((x - θ) / ς) :=
    fun ς hς θ => P5.attack_cutoff G hς x θ
  have hpos : ∀ᶠ ς in 𝓝[>] (0 : ℝ), 0 < ς := self_mem_nhdsWithin
  -- lower bound `0 ≤ θh`
  have h0 : ∀ ς > 0, 0 ≤ θh ς := fun ς hς =>
    (hθh ς hς 0).1 (by rw [hA ς hς]; exact P5.Qc_nonneg hqpos _)
  -- upper bound `θh ≤ 1`
  have h1 : ∀ ς > 0, θh ς ≤ 1 := fun ς hς => by
    have := (hθh ς hς (θh ς)).2 le_rfl
    rw [hA ς hς] at this
    exact this.trans (P5.Qc_le_one hqi hqpos hq1 _)
  rw [tendsto_order]
  constructor
  · intro a ha
    by_cases ha0 : a < 0
    · filter_upwards [hpos] with ς hς; exact lt_of_lt_of_le ha0 (h0 ς hς)
    push_neg at ha0
    -- here `0 ≤ a < m = min x 1`
    have hax : a < min x 1 := by
      rcases le_total 0 (min x 1) with h | h
      · rw [hm, max_eq_right h] at ha; exact ha
      · rw [hm, max_eq_left h] at ha; linarith
    set θ0 := (a + min x 1) / 2 with hθ0
    have hθ0a : a < θ0 := by rw [hθ0]; linarith
    have hθ0x : θ0 < x := by rw [hθ0]; linarith [min_le_left x 1]
    have hθ01 : θ0 < 1 := by rw [hθ0]; linarith [min_le_right x 1]
    have hlim : Tendsto (fun ς => P5.Qc G.q ((x - θ0) / ς)) (𝓝[>] 0) (𝓝 1) :=
      (T2.Qc_atTop hqi hq1).comp (T2.div_atTop (by linarith))
    filter_upwards [hpos, hlim.eventually (lt_mem_nhds hθ01)] with ς hς hlt
    have : θ0 ≤ θh ς := (hθh ς hς θ0).1 (by rw [hA ς hς]; exact hlt.le)
    linarith
  · intro b hb
    by_cases hb1 : 1 < b
    · filter_upwards [hpos] with ς hς; exact lt_of_le_of_lt (h1 ς hς) hb1
    push_neg at hb1
    have hxb : max x 0 < b := by
      have : m ≤ b := hb.le
      rcases le_total x 0 with h | h
      · rw [max_eq_right h]; exact lt_of_le_of_lt (le_max_left _ _) hb
      · rcases le_total x 1 with h' | h'
        · rw [max_eq_left h]; rw [hm, min_eq_left h', max_eq_right h] at hb; exact hb
        · rw [hm, min_eq_right h', max_eq_right zero_le_one] at hb; linarith
    set θ1 := (max x 0 + b) / 2 with hθ1
    have hθ1b : θ1 < b := by rw [hθ1]; linarith
    have hθ1x : x < θ1 := by rw [hθ1]; linarith [le_max_left x 0]
    have hθ1p : 0 < θ1 := by rw [hθ1]; linarith [le_max_right x 0]
    have hlim : Tendsto (fun ς => P5.Qc G.q ((x - θ1) / ς)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun ς : ℝ => (x - θ1) / ς) (𝓝[>] 0) atBot := by
        have := T2.div_atTop (a := θ1 - x) (by linarith)
        have h3 := tendsto_neg_atTop_atBot.comp this
        refine h3.congr (fun ς => ?_)
        simp only [Function.comp]; ring
      exact T2.Qc_atBot.comp h2
    filter_upwards [hpos, hlim.eventually (gt_mem_nhds hθ1p)] with ς hς hlt
    by_contra hc
    push_neg at hc
    have : θ1 ≤ θh ς := le_trans hθ1b.le hc
    have h4 := (hθh ς hς θ1).2 this
    rw [hA ς hς] at h4
    linarith

end ReputationExit

-- ===== part T2O =====


namespace ReputationExit.T2O

open MeasureTheory Set Filter Topology

noncomputable section

variable (G : RegimeGame)

/-- The `ς`-independent part of Assumption 3(1). -/
def Reg : Prop :=
  Continuous G.q ∧ Continuous G.p ∧ (∀ x, 0 < G.q x) ∧ (∀ x, 0 < G.p x) ∧
  BddAbove (Set.range G.q) ∧ BddAbove (Set.range G.p) ∧
  Integrable G.q ∧ ∫ x, G.q x = 1 ∧ Integrable G.p

variable {G}

lemma pw_int (hR : Reg G) {ς : ℝ} (x : ℝ) : Integrable (G.postWeight ς x) := by
  obtain ⟨hqc, hpc, hqpos, hppos, ⟨Bq, hBq⟩, -, -, -, hpi⟩ := hR
  unfold RegimeGame.postWeight
  refine hpi.mul_bdd (c := Bq) ?_ (Eventually.of_forall (fun θ => ?_))
  · exact (hqc.comp ((continuous_const.sub continuous_id).div_const ς)).aestronglyMeasurable
  · have h1 := hBq ⟨(x - θ) / ς, rfl⟩
    rw [Real.norm_eq_abs, abs_of_pos (hqpos _)]; exact h1

lemma pw_nonneg (hR : Reg G) (ς x θ : ℝ) : 0 ≤ G.postWeight ς x θ :=
  (mul_pos (hR.2.2.2.1 θ) (hR.2.2.1 _)).le

/-- `∫_{θ>t} q((x-θ)/ς) dθ = ς ∫_{u<(x-t)/ς} q`. -/
lemma tail_Ioi (hR : Reg G) {ς : ℝ} (hς : 0 < ς) (x t : ℝ) :
    ∫ θ in Ioi t, G.q ((x - θ) / ς) = ς * ∫ u in Iio ((x - t) / ς), G.q u := by
  set a := (x - t) / ς
  have e : ∀ θ, (Ioi t).indicator (fun θ => G.q ((x - θ) / ς)) θ =
      (fun y => (Iio a).indicator G.q (y / ς)) (x - θ) := by
    intro θ
    have : θ ∈ Ioi t ↔ (x - θ) / ς ∈ Iio a := by
      simp only [mem_Ioi, mem_Iio, a]
      rw [div_lt_div_iff_of_pos_right hς]; constructor <;> intro h <;> linarith
    by_cases h : θ ∈ Ioi t
    · show _ = (Iio a).indicator G.q ((x - θ) / ς)
      rw [indicator_of_mem h, indicator_of_mem (this.1 h)]
    · show _ = (Iio a).indicator G.q ((x - θ) / ς)
      rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (this.2 h'))]
  rw [← integral_indicator measurableSet_Ioi]
  simp_rw [e]
  rw [integral_sub_left_eq_self (fun y => (Iio a).indicator G.q (y / ς)) volume x,
    Measure.integral_comp_div, integral_indicator measurableSet_Iio, abs_of_pos hς, smul_eq_mul]

/-- `∫_{θ≤t} q((x-θ)/ς) dθ = ς ∫_{u≥(x-t)/ς} q`. -/
lemma tail_Iic (hR : Reg G) {ς : ℝ} (hς : 0 < ς) (x t : ℝ) :
    ∫ θ in Iic t, G.q ((x - θ) / ς) = ς * ∫ u in Ici ((x - t) / ς), G.q u := by
  set a := (x - t) / ς
  have e : ∀ θ, (Iic t).indicator (fun θ => G.q ((x - θ) / ς)) θ =
      (fun y => (Ici a).indicator G.q (y / ς)) (x - θ) := by
    intro θ
    have : θ ∈ Iic t ↔ (x - θ) / ς ∈ Ici a := by
      simp only [mem_Iic, mem_Ici, a]
      rw [div_le_div_iff_of_pos_right hς]; constructor <;> intro h <;> linarith
    by_cases h : θ ∈ Iic t
    · show _ = (Ici a).indicator G.q ((x - θ) / ς)
      rw [indicator_of_mem h, indicator_of_mem (this.1 h)]
    · show _ = (Ici a).indicator G.q ((x - θ) / ς)
      rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (this.2 h'))]
  rw [← integral_indicator measurableSet_Iic]
  simp_rw [e]
  rw [integral_sub_left_eq_self (fun y => (Ici a).indicator G.q (y / ς)) volume x,
    Measure.integral_comp_div, integral_indicator measurableSet_Ici, abs_of_pos hς, smul_eq_mul]

/-- The normalizing constant is at least `2 ς m` for `ς ≤ 1`. -/
lemma den_lower (hR : Reg G) (x : ℝ) :
    ∃ m > 0, ∀ ς, 0 < ς → ς ≤ 1 → 2 * ς * m ≤ ∫ θ, G.postWeight ς x θ := by
  obtain ⟨hqc, hpc, hqpos, hppos, -⟩ := id hR
  obtain ⟨θ0, -, hθ0⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith : x - 1 ≤ x + 1))
    hpc.continuousOn
  obtain ⟨e0, -, he0⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))
    hqc.continuousOn
  refine ⟨G.p θ0 * G.q e0, mul_pos (hppos θ0) (hqpos e0), fun ς hς hς1 => ?_⟩
  have hint := pw_int hR (ς := ς) x
  have h1 : ∫ θ in Icc (x - ς) (x + ς), G.postWeight ς x θ ≤ ∫ θ, G.postWeight ς x θ :=
    setIntegral_le_integral hint (Eventually.of_forall (pw_nonneg hR ς x))
  have h2 : ∫ θ in Icc (x - ς) (x + ς), G.p θ0 * G.q e0 ≤
      ∫ θ in Icc (x - ς) (x + ς), G.postWeight ς x θ := by
    refine setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc])) hint.integrableOn
      measurableSet_Icc (fun θ hθ => ?_)
    unfold RegimeGame.postWeight
    have hp : G.p θ0 ≤ G.p θ := hθ0 (show θ ∈ Icc (x - 1) (x + 1) from
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    have hq : G.q e0 ≤ G.q ((x - θ) / ς) := he0 (show (x - θ) / ς ∈ Icc (-1 : ℝ) 1 by
      constructor
      · rw [le_div_iff₀ hς]; linarith [hθ.2]
      · rw [div_le_iff₀ hς]; linarith [hθ.1])
    exact mul_le_mul hp hq (hqpos e0).le (hppos θ).le
  rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul] at h2
  have : max ((x + ς) - (x - ς)) 0 = 2 * ς := by rw [max_eq_left (by linarith)]; ring
  rw [this] at h2
  linarith

end

end ReputationExit.T2O

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem posterior_concentration_main (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p) (x t : ℝ) :
    (x < t → Tendsto (fun ς => G.condCdfTheta ς x t) (𝓝[>] 0) (𝓝 1)) ∧
    (t < x → Tendsto (fun ς => G.condCdfTheta ς x t) (𝓝[>] 0) (𝓝 0)) := by
  have hR : T2O.Reg G := ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi⟩
  obtain ⟨Bp, hBp⟩ := hpb
  obtain ⟨m, hm, hZ⟩ := T2O.den_lower hR x
  have hBp0 : 0 ≤ Bp := le_trans (hppos 0).le (hBp ⟨0, rfl⟩)
  have hev : ∀ᶠ ς in 𝓝[>] (0 : ℝ), 0 < ς ∧ ς ≤ 1 := by
    have : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT (by norm_num)
    filter_upwards [this] with ς hς using hς
  -- integrability of the scaled noise density
  have hqint : ∀ ς, 0 < ς → Integrable (fun θ => G.q ((x - θ) / ς)) := fun ς hς =>
    (hqi.comp_div hς.ne').comp_sub_left x
  -- the posterior weight is dominated by `Bp q((x-θ)/ς)`
  have hdom : ∀ ς θ, G.postWeight ς x θ ≤ Bp * G.q ((x - θ) / ς) := fun ς θ =>
    mul_le_mul_of_nonneg_right (hBp ⟨θ, rfl⟩) (hqpos _).le
  -- the CDF as a ratio
  have hF : ∀ ς, G.condCdfTheta ς x t =
      (∫ θ in Iic t, G.postWeight ς x θ) / ∫ θ, G.postWeight ς x θ := by
    intro ς; unfold RegimeGame.condCdfTheta RegimeGame.postDensity; rw [integral_div]
  constructor
  · intro hxt
    -- `1 - F ≤ Bp Q((x-t)/ς)/(2m)`
    have hbound : ∀ ς, 0 < ς → ς ≤ 1 →
        0 ≤ 1 - G.condCdfTheta ς x t ∧
        1 - G.condCdfTheta ς x t ≤ Bp * P5.Qc G.q ((x - t) / ς) / (2 * m) := by
      intro ς hς hς1
      have hZ' := hZ ς hς hς1
      have hZpos : 0 < ∫ θ, G.postWeight ς x θ := lt_of_lt_of_le (by positivity) hZ'
      have hint := T2O.pw_int hR (ς := ς) x
      have hsplit := integral_add_compl (measurableSet_Iic : MeasurableSet (Iic t)) hint
      rw [compl_Iic] at hsplit
      have h1F : 1 - G.condCdfTheta ς x t =
          (∫ θ in Ioi t, G.postWeight ς x θ) / ∫ θ, G.postWeight ς x θ := by
        rw [hF, eq_div_iff hZpos.ne', sub_mul, div_mul_cancel₀ _ hZpos.ne']; linarith
      have hN0 : 0 ≤ ∫ θ in Ioi t, G.postWeight ς x θ :=
        setIntegral_nonneg measurableSet_Ioi (fun θ _ => T2O.pw_nonneg hR ς x θ)
      have hN : ∫ θ in Ioi t, G.postWeight ς x θ ≤ Bp * (ς * P5.Qc G.q ((x - t) / ς)) := by
        calc ∫ θ in Ioi t, G.postWeight ς x θ ≤ ∫ θ in Ioi t, Bp * G.q ((x - θ) / ς) :=
              setIntegral_mono_on hint.integrableOn ((hqint ς hς).const_mul Bp).integrableOn
                measurableSet_Ioi (fun θ _ => hdom ς θ)
          _ = Bp * (ς * P5.Qc G.q ((x - t) / ς)) := by
              rw [integral_const_mul, T2O.tail_Ioi hR hς x t, P5.Qc, integral_Iic_eq_integral_Iio]
      rw [h1F]
      refine ⟨div_nonneg hN0 hZpos.le, ?_⟩
      rw [div_le_div_iff₀ hZpos (by positivity)]
      calc (∫ θ in Ioi t, G.postWeight ς x θ) * (2 * m)
          ≤ Bp * (ς * P5.Qc G.q ((x - t) / ς)) * (2 * m) :=
            mul_le_mul_of_nonneg_right hN (by positivity)
        _ = Bp * P5.Qc G.q ((x - t) / ς) * (2 * ς * m) := by ring
        _ ≤ Bp * P5.Qc G.q ((x - t) / ς) * ∫ θ, G.postWeight ς x θ :=
            mul_le_mul_of_nonneg_left hZ' (mul_nonneg hBp0 (P5.Qc_nonneg hqpos _))
    have hlim : Tendsto (fun ς => Bp * P5.Qc G.q ((x - t) / ς) / (2 * m)) (𝓝[>] 0)
        (𝓝 (Bp * 0 / (2 * m))) := by
      have h2 : Tendsto (fun ς : ℝ => (x - t) / ς) (𝓝[>] 0) atBot := by
        have := T2.div_atTop (a := t - x) (by linarith)
        refine (tendsto_neg_atTop_atBot.comp this).congr (fun ς => ?_)
        simp only [Function.comp]; ring
      exact ((T2.Qc_atBot.comp h2).const_mul Bp).div_const _
    rw [mul_zero, zero_div] at hlim
    have h1 : Tendsto (fun ς => 1 - G.condCdfTheta ς x t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (hev.mono (fun ς hς => (hbound ς hς.1 hς.2).1))
        (hev.mono (fun ς hς => (hbound ς hς.1 hς.2).2))
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    simp only [sub_sub_cancel, sub_zero] at this
    exact this
  · intro htx
    have hbound : ∀ ς, 0 < ς → ς ≤ 1 →
        0 ≤ G.condCdfTheta ς x t ∧
        G.condCdfTheta ς x t ≤ Bp * (1 - P5.Qc G.q ((x - t) / ς)) / (2 * m) := by
      intro ς hς hς1
      have hZ' := hZ ς hς hς1
      have hZpos : 0 < ∫ θ, G.postWeight ς x θ := lt_of_lt_of_le (by positivity) hZ'
      have hint := T2O.pw_int hR (ς := ς) x
      have hN0 : 0 ≤ ∫ θ in Iic t, G.postWeight ς x θ :=
        setIntegral_nonneg measurableSet_Iic (fun θ _ => T2O.pw_nonneg hR ς x θ)
      have htail : ∫ u in Ici ((x - t) / ς), G.q u = 1 - P5.Qc G.q ((x - t) / ς) := by
        have := integral_add_compl (measurableSet_Iic : MeasurableSet (Iic ((x - t) / ς))) hqi
        rw [compl_Iic, hq1] at this
        rw [P5.Qc, integral_Ici_eq_integral_Ioi]; linarith
      have hN : ∫ θ in Iic t, G.postWeight ς x θ ≤
          Bp * (ς * (1 - P5.Qc G.q ((x - t) / ς))) := by
        calc ∫ θ in Iic t, G.postWeight ς x θ ≤ ∫ θ in Iic t, Bp * G.q ((x - θ) / ς) :=
              setIntegral_mono_on hint.integrableOn ((hqint ς hς).const_mul Bp).integrableOn
                measurableSet_Iic (fun θ _ => hdom ς θ)
          _ = Bp * (ς * (1 - P5.Qc G.q ((x - t) / ς))) := by
              rw [integral_const_mul, T2O.tail_Iic hR hς x t, htail]
      rw [hF]
      refine ⟨div_nonneg hN0 hZpos.le, ?_⟩
      rw [div_le_div_iff₀ hZpos (by positivity)]
      have hQ1 : 0 ≤ 1 - P5.Qc G.q ((x - t) / ς) := by
        linarith [P5.Qc_le_one hqi hqpos hq1 ((x - t) / ς)]
      calc (∫ θ in Iic t, G.postWeight ς x θ) * (2 * m)
          ≤ Bp * (ς * (1 - P5.Qc G.q ((x - t) / ς))) * (2 * m) :=
            mul_le_mul_of_nonneg_right hN (by positivity)
        _ = Bp * (1 - P5.Qc G.q ((x - t) / ς)) * (2 * ς * m) := by ring
        _ ≤ Bp * (1 - P5.Qc G.q ((x - t) / ς)) * ∫ θ, G.postWeight ς x θ :=
            mul_le_mul_of_nonneg_left hZ' (mul_nonneg hBp0 hQ1)
    have hlim : Tendsto (fun ς => Bp * (1 - P5.Qc G.q ((x - t) / ς)) / (2 * m)) (𝓝[>] 0)
        (𝓝 (Bp * (1 - 1) / (2 * m))) := by
      have h2 : Tendsto (fun ς : ℝ => (x - t) / ς) (𝓝[>] 0) atTop :=
        T2.div_atTop (a := x - t) (by linarith)
      exact ((tendsto_const_nhds.sub ((T2.Qc_atTop hqi hq1).comp h2)).const_mul Bp).div_const _
    rw [sub_self, mul_zero, zero_div] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hev.mono (fun ς hς => (hbound ς hς.1 hς.2).1))
      (hev.mono (fun ς hς => (hbound ς hς.1 hς.2).2))

end ReputationExit

-- ===== part T2R =====


namespace ReputationExit.T2R

open MeasureTheory Set Filter Topology

noncomputable section

variable {G : RegimeGame} {ς : ℝ}

/-- Change of variables `θ = y - ς u` in the posterior weight over a half-line. -/
lemma cov_Iic (hς : 0 < ς) (y t : ℝ) :
    ∫ θ in Iic t, G.postWeight ς y θ =
      ς * ∫ u in Ici ((y - t) / ς), G.p (y - ς * u) * G.q u := by
  set a := (y - t) / ς
  set h : ℝ → ℝ := (Ici a).indicator (fun u => G.p (y - ς * u) * G.q u)
  have e : ∀ θ, (Iic t).indicator (fun θ => G.postWeight ς y θ) θ =
      (fun s => h (s / ς)) (y - θ) := by
    intro θ
    have hθ : y - ς * ((y - θ) / ς) = θ := by field_simp; ring
    have : θ ∈ Iic t ↔ (y - θ) / ς ∈ Ici a := by
      simp only [mem_Iic, mem_Ici, a]
      rw [div_le_div_iff_of_pos_right hς]; constructor <;> intro h <;> linarith
    show _ = (Ici a).indicator (fun u => G.p (y - ς * u) * G.q u) ((y - θ) / ς)
    by_cases hm : θ ∈ Iic t
    · rw [indicator_of_mem hm, indicator_of_mem (this.1 hm), hθ]; rfl
    · rw [indicator_of_notMem hm, indicator_of_notMem (fun h' => hm (this.2 h'))]
  rw [← integral_indicator measurableSet_Iic]
  simp_rw [e]
  rw [integral_sub_left_eq_self (fun s => h (s / ς)) volume y, Measure.integral_comp_div,
    integral_indicator measurableSet_Ici, abs_of_pos hς, smul_eq_mul]

lemma cov_univ (hς : 0 < ς) (y : ℝ) :
    ∫ θ, G.postWeight ς y θ = ς * ∫ u, G.p (y - ς * u) * G.q u := by
  set h : ℝ → ℝ := fun u => G.p (y - ς * u) * G.q u
  have e : ∀ θ, G.postWeight ς y θ = (fun s => h (s / ς)) (y - θ) := by
    intro θ
    have hθ : y - ς * ((y - θ) / ς) = θ := by field_simp; ring
    simp only [h, hθ]; rfl
  simp_rw [e]
  rw [integral_sub_left_eq_self (fun s => h (s / ς)) volume y, Measure.integral_comp_div,
    abs_of_pos hς, smul_eq_mul]

end

end ReputationExit.T2R

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem laplacian_uniform_main (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    (a b : ℝ) (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, ∀ y ∈ Set.Icc a b, ∀ t : ℝ,
      |G.condCdfTheta ς y t - (1 - ∫ u in Set.Iic ((y - t) / ς), G.q u)| ≤ ε := by
  have hR : T2O.Reg G := ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi⟩
  obtain ⟨Bp, hBp⟩ := hpb
  have hBp' : ∀ s, G.p s ≤ Bp := fun s => hBp ⟨s, rfl⟩
  have hBp0 : 0 ≤ Bp := le_trans (hppos 0).le (hBp' 0)
  obtain ⟨y0, -, hy0⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hpc.continuousOn
  set pmin := G.p y0
  have hpmin : 0 < pmin := hppos y0
  set η := min (pmin / 2) (ε * pmin / 4) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by positivity)
  -- tails of `q`
  have htail : Tendsto (fun R : ℝ => ∫ u in {u : ℝ | R < |u|}, G.q u) atTop (𝓝 0) := by
    have h := tendsto_setIntegral_of_antitone (μ := volume) (f := G.q)
      (s := fun R : ℝ => {u : ℝ | R < |u|})
      (fun R => measurableSet_lt measurable_const continuous_abs.measurable)
      (fun R R' hRR u hu => lt_of_le_of_lt hRR hu) ⟨0, hqi.integrableOn⟩
    have hempty : (⋂ R : ℝ, {u : ℝ | R < |u|}) = ∅ := by
      ext u; simp only [mem_iInter, mem_setOf_eq, mem_empty_iff_false, iff_false]
      intro h; exact lt_irrefl _ (h |u|)
    rw [hempty, Measure.restrict_empty, integral_zero_measure] at h
    exact h
  have hev := (htail.eventually (gt_mem_nhds (show (0 : ℝ) < η / (4 * (Bp + 1))
    by positivity))).and (eventually_ge_atTop (0 : ℝ))
  obtain ⟨R, hRt, hR0⟩ := hev.exists
  -- uniform continuity of `p` on `[a-1, b+1]`
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (a - 1) (b + 1))
    hpc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδp⟩ := huc (η / 2) (by positivity)
  refine ⟨min (1 / (R + 1)) (δ / (R + 1)), lt_min (by positivity) (by positivity), ?_⟩
  intro ς hς y hy t
  have hς0 : 0 < ς := hς.1
  have hςR1 : ς * R < 1 := by
    have : ς < 1 / (R + 1) := lt_of_lt_of_le hς.2 (min_le_left _ _)
    rw [lt_div_iff₀ (by linarith)] at this; nlinarith
  have hςRδ : ς * R < δ := by
    have : ς < δ / (R + 1) := lt_of_lt_of_le hς.2 (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at this; nlinarith
  have hpy : pmin ≤ G.p y := hy0 hy
  -- the shifted prior
  set f : ℝ → ℝ := fun u => G.p (y - ς * u) * G.q u with hf
  have hfc : Continuous f := (hpc.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul hqc
  have hfi : Integrable f := by
    refine hqi.bdd_mul (c := Bp) (hpc.comp (continuous_const.sub
      (continuous_const.mul continuous_id))).aestronglyMeasurable
      (Eventually.of_forall (fun u => ?_))
    rw [Real.norm_eq_abs, abs_of_pos (hppos _)]; exact hBp' _
  set g : ℝ → ℝ := fun u => |G.p (y - ς * u) - G.p y| * G.q u with hg
  have hgi : Integrable g := by
    refine hqi.bdd_mul (c := 2 * Bp) ((continuous_abs.comp ((hpc.comp (continuous_const.sub
      (continuous_const.mul continuous_id))).sub continuous_const))).aestronglyMeasurable
      (Eventually.of_forall (fun u => ?_))
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [hBp' (y - ς * u), hBp' y, hppos (y - ς * u), hppos y]
  -- `D = ∫ |p(y-ςu) - p(y)| q(u) du ≤ η`
  have hD : ∫ u, g u ≤ η := by
    have hpt : ∀ u, g u ≤ η / 2 * G.q u +
        2 * Bp * ({u : ℝ | R < |u|}.indicator G.q u) := by
      intro u
      simp only [hg]
      by_cases hu : R < |u|
      · rw [indicator_of_mem (show u ∈ {u : ℝ | R < |u|} from hu)]
        have : |G.p (y - ς * u) - G.p y| ≤ 2 * Bp := by
          rw [abs_le]; constructor <;> linarith [hBp' (y - ς * u), hBp' y, hppos (y - ς * u), hppos y]
        nlinarith [hqpos u, mul_le_mul_of_nonneg_right this (hqpos u).le]
      · rw [indicator_of_notMem (show u ∉ {u : ℝ | R < |u|} from hu), mul_zero, add_zero]
        push Not at hu
        have hsu : |ς * u| < δ ∧ |ς * u| < 1 := by
          rw [abs_mul, abs_of_pos hς0]
          constructor <;> nlinarith [abs_nonneg u]
        have h1 : y - ς * u ∈ Icc (a - 1) (b + 1) := by
          have := abs_lt.1 hsu.2
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have h2 : y ∈ Icc (a - 1) (b + 1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have h3 := hδp _ h1 _ h2 (by rw [Real.dist_eq]; simpa [abs_neg] using hsu.1)
        rw [Real.dist_eq] at h3
        exact mul_le_mul_of_nonneg_right h3.le (hqpos u).le
    have hint2 : Integrable (fun u => η / 2 * G.q u +
        2 * Bp * ({u : ℝ | R < |u|}.indicator G.q u)) :=
      (hqi.const_mul _).add ((hqi.indicator (measurableSet_lt measurable_const
        continuous_abs.measurable)).const_mul _)
    calc ∫ u, g u ≤ ∫ u, (η / 2 * G.q u + 2 * Bp * ({u : ℝ | R < |u|}.indicator G.q u)) :=
          integral_mono hgi hint2 hpt
      _ = η / 2 * 1 + 2 * Bp * ∫ u in {u : ℝ | R < |u|}, G.q u := by
          rw [integral_add (hqi.const_mul _) ((hqi.indicator (measurableSet_lt measurable_const
            continuous_abs.measurable)).const_mul _), integral_const_mul, integral_const_mul,
            hq1, integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable)]
      _ ≤ η := by
          have h4 : 2 * Bp * ∫ u in {u : ℝ | R < |u|}, G.q u ≤ 2 * Bp * (η / (4 * (Bp + 1))) :=
            mul_le_mul_of_nonneg_left hRt.le (by linarith)
          have h5 : 2 * Bp * (η / (4 * (Bp + 1))) ≤ η / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          linarith
  -- the normalizer and numerator
  set z := (y - t) / ς
  have hQ : ∫ u in Ici z, G.q u = 1 - ∫ u in Iic z, G.q u := by
    have := integral_add_compl (measurableSet_Iic : MeasurableSet (Iic z)) hqi
    rw [compl_Iic, hq1] at this
    rw [integral_Ici_eq_integral_Ioi]; linarith
  set Qz := ∫ u in Iic z, G.q u
  have hQ0 : 0 ≤ Qz := setIntegral_nonneg measurableSet_Iic (fun u _ => (hqpos u).le)
  have hQ1 : Qz ≤ 1 := by
    rw [← hq1]; exact setIntegral_le_integral hqi (Eventually.of_forall (fun u => (hqpos u).le))
  have hZ : |(∫ u, f u) - G.p y| ≤ ∫ u, g u := by
    have : (∫ u, f u) - G.p y = ∫ u, (G.p (y - ς * u) - G.p y) * G.q u := by
      rw [show (fun u => (G.p (y - ς * u) - G.p y) * G.q u) = fun u => f u - G.p y * G.q u by
        funext u; simp only [hf]; ring, integral_sub hfi (hqi.const_mul _), integral_const_mul, hq1,
        mul_one]
    rw [this]
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    congr 1; funext u; simp only [hg, abs_mul, abs_of_pos (hqpos u)]
  have hN : |(∫ u in Ici z, f u) - G.p y * (1 - Qz)| ≤ ∫ u, g u := by
    have : (∫ u in Ici z, f u) - G.p y * (1 - Qz) =
        ∫ u in Ici z, (G.p (y - ς * u) - G.p y) * G.q u := by
      rw [show (fun u => (G.p (y - ς * u) - G.p y) * G.q u) = fun u => f u - G.p y * G.q u by
        funext u; simp only [hf]; ring, integral_sub hfi.integrableOn (hqi.const_mul _).integrableOn,
        integral_const_mul, hQ]
    rw [this]
    refine (abs_integral_le_integral_abs).trans ?_
    have e : (fun u => |(G.p (y - ς * u) - G.p y) * G.q u|) = g := by
      funext u; simp only [hg, abs_mul, abs_of_pos (hqpos u)]
    rw [e]
    exact setIntegral_le_integral hgi (Eventually.of_forall (fun u => by
      simp only [hg]; exact mul_nonneg (abs_nonneg _) (hqpos u).le))
  -- the CDF as a ratio of the two
  have hF : G.condCdfTheta ς y t = (∫ u in Ici z, f u) / ∫ u, f u := by
    unfold RegimeGame.condCdfTheta RegimeGame.postDensity
    rw [integral_div, T2R.cov_Iic hς0 y t, T2R.cov_univ hς0 y]
    rw [mul_div_mul_left _ _ hς0.ne']
  have hZpos : pmin / 2 ≤ ∫ u, f u := by
    have := (abs_le.1 hZ).1
    have hη1 : η ≤ pmin / 2 := min_le_left _ _
    linarith
  have hZpos' : 0 < ∫ u, f u := lt_of_lt_of_le (by linarith) hZpos
  rw [hF, div_sub' hZpos'.ne', abs_div, abs_of_pos hZpos', div_le_iff₀ hZpos']
  have hkey : |(∫ u in Ici z, f u) - (1 - Qz) * ∫ u, f u| ≤ 2 * ∫ u, g u := by
    have e : (∫ u in Ici z, f u) - (1 - Qz) * ∫ u, f u =
        ((∫ u in Ici z, f u) - G.p y * (1 - Qz)) - (1 - Qz) * ((∫ u, f u) - G.p y) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - Qz)]
    have : (1 - Qz) * |(∫ u, f u) - G.p y| ≤ ∫ u, g u :=
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hZ
    linarith
  have hη2 : η ≤ ε * pmin / 4 := min_le_right _ _
  rw [mul_comm (∫ u, f u) (1 - Qz)]
  calc |(∫ u in Ici z, f u) - (1 - Qz) * ∫ u, f u| ≤ 2 * ∫ u, g u := hkey
    _ ≤ 2 * η := by linarith
    _ ≤ ε * (pmin / 2) := by linarith
    _ ≤ ε * ∫ u, f u := mul_le_mul_of_nonneg_left hZpos hε.le

end ReputationExit

open ReputationExit MeasureTheory Set Filter Topology in
theorem solution (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    (a b : ℝ) (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, ∀ y ∈ Set.Icc a b, ∀ t : ℝ,
      |G.condCdfTheta ς y t - (1 - ∫ u in Set.Iic ((y - t) / ς), G.q u)| ≤ ε :=
  ReputationExit.laplacian_uniform_main G hqc hpc hqpos hppos hqb hpb hqi hq1 hpi a b hab hε
