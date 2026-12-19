-- Prove2me | solution 1 for ReputationExit.assumption_3_belief_regularity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:55:40.449853+00:00
-- url     : https://prove2.me/submissions/fac0bb21-3d83-46ef-a187-6bc34952a69b

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false



namespace ReputationExit.A3RAux

open MeasureTheory Set Filter Topology

noncomputable section

variable (G : RegimeGame) {ς : ℝ}

lemma setInt_eq (f : ℝ → ℝ) (a : ℝ) :
    ∫ t in Iic a, f t = ∫ t, f t * (Iic a).indicator (fun _ => (1 : ℝ)) t := by
  rw [← integral_indicator measurableSet_Iic]
  congr 1; ext t
  by_cases h : t ∈ Iic a <;> simp [h]

lemma ind_le (a t : ℝ) : (Iic a).indicator (fun _ => (1 : ℝ)) t ≤ 1 := by
  by_cases h : t ∈ Iic a <;> simp [Set.indicator, h]

lemma ind_nn (a t : ℝ) : 0 ≤ (Iic a).indicator (fun _ => (1 : ℝ)) t := by
  by_cases h : t ∈ Iic a <;> simp [Set.indicator, h]

lemma ind_abs (a t : ℝ) : ‖(Iic a).indicator (fun _ => (1 : ℝ)) t‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (ind_nn a t)]; exact ind_le a t

section
variable {G} (hqc : Continuous G.q) (hpc : Continuous G.p) (hq0 : ∀ x, 0 ≤ G.q x)
  (hp0 : ∀ x, 0 ≤ G.p x) (M : ℝ) (hM : ∀ x, G.q x ≤ M) (hqi : Integrable G.q)
  (hpi : Integrable G.p)

include hqc in
lemma qs_cont (ς x : ℝ) : Continuous (fun θ : ℝ => G.q ((x - θ) / ς)) :=
  hqc.comp ((continuous_const.sub continuous_id).div_const ς)

include hqi in
lemma qsd_int (hς : 0 < ς) (θ : ℝ) : Integrable (fun t => G.q ((t - θ) / ς) / ς) :=
  (((hqi.comp_div hς.ne').comp_sub_right θ)).div_const ς

include hqc hq0 hM hpi in
lemma pw_int (x : ℝ) : Integrable (G.postWeight ς x) :=
  hpi.mul_bdd (qs_cont hqc ς x).aestronglyMeasurable (Eventually.of_forall fun θ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hq0 _)]; exact hM _)

include hqc hq0 hM hpi in
lemma post_int (x : ℝ) : Integrable (G.postDensity ς x) :=
  (pw_int hqc hq0 M hM hpi x).div_const _

include hq0 hp0 in
lemma post_nn (x θ : ℝ) : 0 ≤ G.postDensity ς x θ :=
  div_nonneg (mul_nonneg (hp0 _) (hq0 _)) (integral_nonneg fun t => mul_nonneg (hp0 _) (hq0 _))

include hqc hpc in
lemma post_cont (x : ℝ) : Continuous (G.postDensity ς x) :=
  (hpc.mul (qs_cont hqc ς x)).div_const _

include hqc hpc hq0 hp0 hM hqi hpi in
/-- First Fubini step: `F_x(a|x) = ∫ π(θ|x) g_a(θ) dθ`. -/
lemma cs_eq1 (hς : 0 < ς) (x a : ℝ) :
    G.condCdfSignal ς x a =
      ∫ θ, G.postDensity ς x θ * ∫ t in Iic a, G.q ((t - θ) / ς) / ς := by
  show ∫ t in Iic a, G.secondDensity ς x t = _
  have e : ∀ t, G.secondDensity ς x t = ∫ θ, G.q ((t - θ) / ς) / ς * G.postDensity ς x θ :=
    fun t => rfl
  simp_rw [e]
  have hK : Continuous (Function.uncurry
      (fun t θ => G.q ((t - θ) / ς) / ς * G.postDensity ς x θ)) := by
    have h1 : Continuous (fun p : ℝ × ℝ => G.q ((p.1 - p.2) / ς)) :=
      hqc.comp ((continuous_fst.sub continuous_snd).div_const ς)
    exact (h1.div_const ς).mul ((post_cont hqc hpc x).comp continuous_snd)
  have hnn : ∀ t θ, 0 ≤ G.q ((t - θ) / ς) / ς * G.postDensity ς x θ := fun t θ =>
    mul_nonneg (div_nonneg (hq0 _) hς.le) (post_nn hq0 hp0 x θ)
  have hin : ∀ θ, ∫ t in Iic a, G.q ((t - θ) / ς) / ς * G.postDensity ς x θ =
      G.postDensity ς x θ * ∫ t in Iic a, G.q ((t - θ) / ς) / ς := fun θ => by
    rw [integral_mul_const, mul_comm]
  have hgb : ∀ θ, ‖∫ t in Iic a, G.q ((t - θ) / ς) / ς‖ ≤ ∫ t, G.q t := fun θ => by
    have h0 : 0 ≤ ∫ t in Iic a, G.q ((t - θ) / ς) / ς :=
      setIntegral_nonneg measurableSet_Iic fun t _ => div_nonneg (hq0 _) hς.le
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    calc ∫ t in Iic a, G.q ((t - θ) / ς) / ς ≤ ∫ t, G.q ((t - θ) / ς) / ς :=
          setIntegral_le_integral (qsd_int hqi hς θ)
            (Eventually.of_forall fun t => div_nonneg (hq0 _) hς.le)
      _ = ∫ t, G.q t := by
          rw [integral_sub_right_eq_self (fun t => G.q (t / ς) / ς) θ, integral_div,
            Measure.integral_comp_div, abs_of_pos hς, smul_eq_mul]
          field_simp
  have hgm : Measurable (fun θ => ∫ t in Iic a, G.q ((t - θ) / ς) / ς) := by
    have : Continuous (fun p : ℝ × ℝ => G.q ((p.2 - p.1) / ς) / ς) :=
      (hqc.comp ((continuous_snd.sub continuous_fst).div_const ς)).div_const ς
    exact (this.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Iic a))).measurable
  have hg : Integrable (fun θ => G.postDensity ς x θ * ∫ t in Iic a, G.q ((t - θ) / ς) / ς) :=
    (post_int hqc hq0 M hM hpi x).mul_bdd (c := ∫ t, G.q t) hgm.aestronglyMeasurable
      (Eventually.of_forall hgb)
  have hint : Integrable (Function.uncurry
      (fun t θ => G.q ((t - θ) / ς) / ς * G.postDensity ς x θ))
      ((volume.restrict (Iic a)).prod volume) := by
    rw [integrable_prod_iff' hK.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun θ => ?_, ?_⟩
    · exact ((qsd_int hqi hς θ).mul_const (G.postDensity ς x θ)).integrableOn
    refine hg.congr (Eventually.of_forall fun θ => ?_)
    simp only [Function.uncurry_apply_pair]
    rw [← hin θ]
    congr 1; ext t; rw [Real.norm_eq_abs, abs_of_nonneg (hnn t θ)]
  rw [integral_integral_swap hint]
  congr 1; ext θ; exact hin θ

lemma gIn_shift (a θ : ℝ) :
    ∫ t in Iic a, G.q ((t - θ) / ς) / ς =
      ∫ s, G.q (s / ς) / ς * (Iic a).indicator (fun _ => (1 : ℝ)) (s + θ) := by
  rw [setInt_eq]
  have := integral_add_right_eq_self
    (fun s => G.q (s / ς) / ς * (Iic a).indicator (fun _ => (1 : ℝ)) (s + θ)) (-θ)
    (μ := volume)
  rw [← this]
  congr 1; ext t
  simp only [← sub_eq_add_neg, sub_add_cancel]

include hqc hpc hq0 hp0 hM hqi hpi in
/-- **Key identity.** `F_x(a|x) = ∫ q(s/ς)/ς · F_θ(a-s|x) ds`. -/
lemma cs_eq (hς : 0 < ς) (x a : ℝ) :
    G.condCdfSignal ς x a = ∫ s, G.q (s / ς) / ς * G.condCdfTheta ς x (a - s) := by
  rw [cs_eq1 hqc hpc hq0 hp0 M hM hqi hpi hς]
  simp_rw [gIn_shift (G := G) (ς := ς) a]
  have hk : Integrable (fun s => G.q (s / ς) / ς) := (hqi.comp_div hς.ne').div_const ς
  have hπ := post_int hqc hq0 M hM hpi (ς := ς) x
  have hind : Measurable (fun z : ℝ × ℝ => (Iic a).indicator (fun _ => (1 : ℝ)) (z.2 + z.1)) :=
    (measurable_const.indicator measurableSet_Iic).comp (measurable_snd.add measurable_fst)
  have hF : Integrable (fun z : ℝ × ℝ => G.postDensity ς x z.1 *
      (G.q (z.2 / ς) / ς * (Iic a).indicator (fun _ => (1 : ℝ)) (z.2 + z.1)))
      (volume.prod volume) := by
    have h := (hπ.mul_prod hk).mul_bdd (c := 1) hind.aestronglyMeasurable
      (Eventually.of_forall fun z => ind_abs a _)
    refine h.congr (Eventually.of_forall fun z => ?_)
    simp only; ring
  have hF' : Integrable (Function.uncurry fun θ s => G.postDensity ς x θ *
      (G.q (s / ς) / ς * (Iic a).indicator (fun _ => (1 : ℝ)) (s + θ)))
      (volume.prod volume) := hF
  have hswap := integral_integral_swap hF'
  have e1 : ∀ θ, G.postDensity ς x θ * ∫ s, G.q (s / ς) / ς *
      (Iic a).indicator (fun _ => (1 : ℝ)) (s + θ) =
      ∫ s, G.postDensity ς x θ * (G.q (s / ς) / ς *
        (Iic a).indicator (fun _ => (1 : ℝ)) (s + θ)) := fun θ => by
    rw [integral_const_mul]
  simp_rw [e1]
  rw [hswap]
  congr 1; ext s
  have e2 : ∀ θ, G.postDensity ς x θ * (G.q (s / ς) / ς *
      (Iic a).indicator (fun _ => (1 : ℝ)) (s + θ)) =
      G.q (s / ς) / ς * (G.postDensity ς x θ *
        (Iic (a - s)).indicator (fun _ => (1 : ℝ)) θ) := fun θ => by
    have : (Iic a).indicator (fun _ => (1 : ℝ)) (s + θ) =
        (Iic (a - s)).indicator (fun _ => (1 : ℝ)) θ := by
      by_cases h : θ ≤ a - s
      · have h' : s + θ ≤ a := by linarith
        simp [Set.indicator, h, h']
      · have h' : ¬ s + θ ≤ a := by intro h''; exact h (by linarith)
        simp [Set.indicator, h, h']
    rw [this]; ring
  simp_rw [e2]
  rw [integral_const_mul]
  congr 1
  show _ = ∫ t in Iic (a - s), G.postDensity ς x t
  rw [setInt_eq]

include hqc hq0 hp0 hM hpi in
lemma cdf_bdd (x θ : ℝ) :
    ‖G.condCdfTheta ς x θ‖ ≤ ∫ t, G.postDensity ς x t := by
  have hπ := post_int hqc hq0 M hM hpi (ς := ς) x
  have h0 : 0 ≤ G.condCdfTheta ς x θ :=
    setIntegral_nonneg measurableSet_Iic fun t _ => post_nn hq0 hp0 x t
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact setIntegral_le_integral hπ (Eventually.of_forall fun t => post_nn hq0 hp0 x t)

include hqc hq0 hp0 hM hpi in
lemma cdf_mono (x : ℝ) : Monotone (fun θ => G.condCdfTheta ς x θ) := by
  intro θ θ' h
  have hπ := post_int hqc hq0 M hM hpi (ς := ς) x
  show ∫ t in Iic θ, G.postDensity ς x t ≤ ∫ t in Iic θ', G.postDensity ς x t
  exact setIntegral_mono_set hπ.integrableOn
    (Eventually.of_forall fun t => post_nn hq0 hp0 x t) (Eventually.of_forall (Iic_subset_Iic.2 h))

include hqc hpc hq0 hp0 hM hqi hpi in
theorem main (hς : 0 < ς) (hF : ∀ θ, Antitone (fun x => G.condCdfTheta ς x θ)) :
    (∀ x a, G.condCdfSignal ς x a = ∫ s, G.q (s / ς) / ς * G.condCdfTheta ς x (a - s)) ∧
    ∀ a, Antitone (fun x => G.condCdfSignal ς x a) := by
  refine ⟨cs_eq hqc hpc hq0 hp0 M hM hqi hpi hς, fun a x x' hx => ?_⟩
  show G.condCdfSignal ς x' a ≤ G.condCdfSignal ς x a
  rw [cs_eq hqc hpc hq0 hp0 M hM hqi hpi hς, cs_eq hqc hpc hq0 hp0 M hM hqi hpi hς]
  have hk : Integrable (fun s => G.q (s / ς) / ς) := (hqi.comp_div hς.ne').div_const ς
  have hI : ∀ y, Integrable (fun s => G.q (s / ς) / ς * G.condCdfTheta ς y (a - s)) := by
    intro y
    have hm : Measurable (fun s => G.condCdfTheta ς y (a - s)) :=
      (cdf_mono hqc hq0 hp0 M hM hpi y).measurable.comp (measurable_const.sub measurable_id)
    exact hk.mul_bdd hm.aestronglyMeasurable
      (Eventually.of_forall fun s => cdf_bdd hqc hq0 hp0 M hM hpi y (a - s))
  exact integral_mono (hI x') (hI x) fun s =>
    mul_le_mul_of_nonneg_left (hF (a - s) hx) (div_nonneg (hq0 _) hς.le)

end

end

end ReputationExit.A3RAux



namespace ReputationExit.A3CAux

open MeasureTheory Set Filter Topology ReputationExit.A3RAux

noncomputable section

section
variable {G : RegimeGame} {ς : ℝ} (hqc : Continuous G.q) (hpc : Continuous G.p)
  (hq : ∀ x, 0 < G.q x) (hp : ∀ x, 0 < G.p x) (M : ℝ) (hM : ∀ x, G.q x ≤ M)
  (hqi : Integrable G.q) (hpi : Integrable G.p)

lemma cdf_hasDeriv {f : ℝ → ℝ} (hf : Continuous f) (hfi : Integrable f) (θ : ℝ) :
    HasDerivAt (fun u => ∫ t in Iic u, f t) (f θ) θ := by
  have e : (fun u => ∫ t in Iic u, f t) = fun u => (∫ t in Iic 0, f t) + ∫ t in (0 : ℝ)..u, f t := by
    funext u
    rw [← intervalIntegral.integral_Iic_sub_Iic hfi.integrableOn hfi.integrableOn]
    ring
  rw [e]
  exact ((hf.integral_hasStrictDerivAt 0 θ).hasDerivAt).const_add _

include hqc hq hp hM hpi in
lemma Z_pos (hς : 0 < ς) (x : ℝ) : 0 < ∫ t, G.postWeight ς x t := by
  have hpw : ∀ θ, 0 < G.postWeight ς x θ := fun θ => mul_pos (hp θ) (hq _)
  rw [integral_pos_iff_support_of_nonneg (fun θ => (hpw θ).le)
    (pw_int hqc (fun x => (hq x).le) M hM hpi x)]
  have : Function.support (G.postWeight ς x) = univ := by
    ext θ; simp [(hpw θ).ne']
  rw [this]; simp

include hqc hq hp hM hpi in
lemma post_pos (hς : 0 < ς) (x θ : ℝ) : 0 < G.postDensity ς x θ :=
  div_pos (mul_pos (hp θ) (hq _)) (Z_pos hqc hq hp M hM hpi hς x)

include hqc hq hp hM hpi in
lemma signal_pos (hς : 0 < ς) (x : ℝ) : 0 < G.signalDensity ς x := by
  show 0 < ∫ θ, G.p θ * G.q ((x - θ) / ς) / ς
  have h : ∀ θ, 0 < G.p θ * G.q ((x - θ) / ς) / ς := fun θ =>
    div_pos (mul_pos (hp θ) (hq _)) hς
  have hi : Integrable (fun θ => G.p θ * G.q ((x - θ) / ς) / ς) :=
    (pw_int hqc (fun x => (hq x).le) M hM hpi (ς := ς) x).div_const ς
  rw [integral_pos_iff_support_of_nonneg (fun θ => (h θ).le) hi]
  have : Function.support (fun θ => G.p θ * G.q ((x - θ) / ς) / ς) = univ := by
    ext θ; simp only [Function.mem_support, mem_univ, iff_true]; exact (h θ).ne'
  rw [this]; simp

include hq hqi in
lemma signal_cdf_anti (hς : 0 < ς) (x : ℝ) :
    Antitone (fun θ => ∫ t in Iic x, G.q ((t - θ) / ς) / ς) := by
  intro θ θ' hθ
  simp only
  rw [gIn_shift (G := G) x θ, gIn_shift (G := G) x θ']
  have hk : Integrable (fun s => G.q (s / ς) / ς) := (hqi.comp_div hς.ne').div_const ς
  have hI : ∀ c, Integrable (fun s => G.q (s / ς) / ς * (Iic x).indicator (fun _ => (1 : ℝ)) (s + c)) :=
    fun c => hk.mul_bdd ((measurable_const.indicator measurableSet_Iic).comp
      (measurable_id.add_const c)).aestronglyMeasurable (c := 1)
      (Eventually.of_forall fun s => ind_abs x _)
  refine integral_mono (hI θ') (hI θ) fun s => ?_
  refine mul_le_mul_of_nonneg_left ?_ (div_pos (hq _) hς).le
  by_cases h : s + θ' ≤ x
  · have h' : s + θ ≤ x := by linarith
    simp [Set.indicator, h, h']
  · by_cases h' : s + θ ≤ x <;> simp [Set.indicator, h, h']

include hqc hpc hq hp hM hpi in
lemma sd_cont (hς : 0 < ς) (x : ℝ) : Continuous (G.secondDensity ς x) := by
  have hπ := post_int hqc (fun x => (hq x).le) M hM hpi (ς := ς) x
  have hpn : ∀ θ, 0 ≤ G.postDensity ς x θ := post_nn (fun x => (hq x).le) (fun x => (hp x).le) x
  show Continuous (fun t => ∫ θ, G.q ((t - θ) / ς) / ς * G.postDensity ς x θ)
  refine continuous_of_dominated (bound := fun θ => M / ς * G.postDensity ς x θ) ?_ ?_
    (hπ.const_mul _) ?_
  · intro t
    exact (((qs_cont hqc ς t).div_const ς).mul (post_cont hqc hpc x)).aestronglyMeasurable
  · intro t
    refine Eventually.of_forall fun θ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_pos (hq _) hς).le (hpn θ))]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hM _) hς.le) (hpn θ)
  · refine Eventually.of_forall fun θ => ?_
    exact ((hqc.comp ((continuous_id.sub continuous_const).div_const ς)).div_const ς).mul
      continuous_const

include hqc hpc hq hp hM hpi in
lemma sd_int (hς : 0 < ς) (x : ℝ) (hqi : Integrable G.q) : Integrable (G.secondDensity ς x) := by
  -- `F_x(·|x)` is a distribution: its density integrates to `∫ π`.
  have hπ := post_int hqc (fun x => (hq x).le) M hM hpi (ς := ς) x
  have hk : ∀ θ, Integrable (fun t => G.q ((t - θ) / ς) / ς) := fun θ => qsd_int hqi hς θ
  have hK : Continuous (Function.uncurry
      (fun t θ => G.q ((t - θ) / ς) / ς * G.postDensity ς x θ)) := by
    have h1 : Continuous (fun p : ℝ × ℝ => G.q ((p.1 - p.2) / ς)) :=
      hqc.comp ((continuous_fst.sub continuous_snd).div_const ς)
    exact (h1.div_const ς).mul ((post_cont hqc hpc x).comp continuous_snd)
  have hnn : ∀ t θ, 0 ≤ G.q ((t - θ) / ς) / ς * G.postDensity ς x θ := fun t θ =>
    mul_nonneg (div_pos (hq _) hς).le (post_nn (fun x => (hq x).le) (fun x => (hp x).le) x θ)
  have hone : ∀ θ, ∫ t, G.q ((t - θ) / ς) / ς = ∫ t, G.q t := fun θ => by
    rw [integral_sub_right_eq_self (fun t => G.q (t / ς) / ς) θ, integral_div,
      Measure.integral_comp_div, abs_of_pos hς, smul_eq_mul]
    field_simp
  have hint : Integrable (Function.uncurry
      (fun t θ => G.q ((t - θ) / ς) / ς * G.postDensity ς x θ)) (volume.prod volume) := by
    rw [integrable_prod_iff' hK.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun θ => by
      simpa only [Function.uncurry_apply_pair] using (hk θ).mul_const (G.postDensity ς x θ), ?_⟩
    refine (hπ.mul_const (∫ t, G.q t)).congr (Eventually.of_forall fun θ => ?_)
    simp only [Function.uncurry_apply_pair]
    have : ∀ t, ‖G.q ((t - θ) / ς) / ς * G.postDensity ς x θ‖ =
        G.q ((t - θ) / ς) / ς * G.postDensity ς x θ := fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn t θ)]
    simp_rw [this]
    rw [integral_mul_const, hone, mul_comm]
  exact hint.integral_prod_left

include hqc hq hp hM hpi in
lemma sd_pos (hς : 0 < ς) (x a : ℝ) : 0 < G.secondDensity ς x a := by
  show 0 < ∫ θ, G.q ((a - θ) / ς) / ς * G.postDensity ς x θ
  have h : ∀ θ, 0 < G.q ((a - θ) / ς) / ς * G.postDensity ς x θ := fun θ =>
    mul_pos (div_pos (hq _) hς) (post_pos hqc hq hp M hM hpi hς x θ)
  have hi : Integrable (fun θ => G.q ((a - θ) / ς) / ς * G.postDensity ς x θ) :=
    (post_int hqc (fun x => (hq x).le) M hM hpi (ς := ς) x).bdd_mul (c := M / ς)
      ((qs_cont hqc ς a).div_const ς).aestronglyMeasurable
      (Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_pos (div_pos (hq _) hς)]
        exact div_le_div_of_nonneg_right (hM _) hς.le)
  rw [integral_pos_iff_support_of_nonneg (fun θ => (h θ).le) hi]
  have : Function.support (fun θ => G.q ((a - θ) / ς) / ς * G.postDensity ς x θ) = univ := by
    ext θ; simp only [Function.mem_support, mem_univ, iff_true]; exact (h θ).ne'
  rw [this]; simp

include hqc hpc hq hp hM hqi hpi in
theorem main (hς : 0 < ς) :
    (∀ x, 0 < G.signalDensity ς x) ∧
    (∀ x, Antitone (fun θ => ∫ t in Set.Iic x, G.q ((t - θ) / ς) / ς)) ∧
    (∀ x θ, 0 < G.postDensity ς x θ) ∧
    (∀ x θ, HasDerivAt (fun u => G.condCdfTheta ς x u) (G.postDensity ς x θ) θ) ∧
    (∀ x a, 0 < G.secondDensity ς x a) ∧
    (∀ x a, HasDerivAt (fun u => G.condCdfSignal ς x u) (G.secondDensity ς x a) a) :=
  ⟨signal_pos hqc hq hp M hM hpi hς, signal_cdf_anti hq hqi hς,
    post_pos hqc hq hp M hM hpi hς,
    fun x θ => cdf_hasDeriv (post_cont hqc hpc x) (post_int hqc (fun x => (hq x).le) M hM hpi x) θ,
    sd_pos hqc hq hp M hM hpi hς,
    fun x a => cdf_hasDeriv (sd_cont hqc hpc hq hp M hM hpi hς x)
      (sd_int hqc hpc hq hp M hM hpi hς x hqi) a⟩

end

end

end ReputationExit.A3CAux


open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (G : RegimeGame) (ς : ℝ) (hς : 0 < ς)
    (hqc : Continuous G.q) (hpc : Continuous G.p) (hq : ∀ x, 0 < G.q x) (hp : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hqi : Integrable G.q) (hpi : Integrable G.p) :
    (∀ x, 0 < G.signalDensity ς x) ∧
    (∀ x, Antitone (fun θ => ∫ t in Set.Iic x, G.q ((t - θ) / ς) / ς)) ∧
    (∀ x θ, 0 < G.postDensity ς x θ) ∧
    (∀ x θ, HasDerivAt (fun u => G.condCdfTheta ς x u) (G.postDensity ς x θ) θ) ∧
    (∀ x a, 0 < G.secondDensity ς x a) ∧
    (∀ x a, HasDerivAt (fun u => G.condCdfSignal ς x u) (G.secondDensity ς x a) a) := by
  obtain ⟨M, hM⟩ := hqb
  exact ReputationExit.A3CAux.main hqc hpc hq hp M (fun x => hM ⟨x, rfl⟩) hqi hpi hς
