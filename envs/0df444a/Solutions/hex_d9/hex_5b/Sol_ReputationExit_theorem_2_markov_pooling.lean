-- Prove2me | solution 1 for ReputationExit.theorem_2_markov_pooling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:36:46.632481+00:00
-- url     : https://prove2.me/submissions/58896282-ec64-47b2-9892-bcadd955b325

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

-- ===== part P5B =====


namespace ReputationExit.P5

open MeasureTheory Set Filter Topology

noncomputable section

variable (G : RegimeGame) {ς : ℝ}

lemma pw_int (hς : 0 < ς) (hA3 : G.Assumption3 ς) (x : ℝ) :
    Integrable (G.postWeight ς x) := by
  obtain ⟨hqc, hpc, hqpos, hppos, ⟨Bq, hBq⟩, -, -, -, hpi, -⟩ := hA3
  unfold RegimeGame.postWeight
  refine hpi.mul_bdd (c := Bq) ?_ (Eventually.of_forall (fun θ => ?_))
  · exact (hqc.comp ((continuous_const.sub continuous_id).div_const ς)).aestronglyMeasurable
  · have h1 := hBq ⟨(x - θ) / ς, rfl⟩
    rw [Real.norm_eq_abs, abs_of_pos (hqpos _)]; exact h1

lemma pw_pos (hς : 0 < ς) (hA3 : G.Assumption3 ς) (x : ℝ) :
    0 < ∫ t, G.postWeight ς x t := by
  have hint := pw_int G hς hA3 x
  obtain ⟨hqc, hpc, hqpos, hppos, -⟩ := hA3
  rw [integral_pos_iff_support_of_nonneg (f := G.postWeight ς x)
    (fun t => (mul_pos (hppos t) (hqpos _)).le) hint]
  have : Function.support (G.postWeight ς x) = univ := by
    ext t; simp only [Function.mem_support, mem_univ, iff_true]
    exact (mul_pos (hppos t) (hqpos _)).ne'
  rw [this, Measure.measure_univ_pos]; exact NeZero.ne _

lemma pd_int (hς : 0 < ς) (hA3 : G.Assumption3 ς) (x : ℝ) :
    Integrable (G.postDensity ς x) := by
  unfold RegimeGame.postDensity
  exact (pw_int G hς hA3 x).div_const _

lemma pd_one (hς : 0 < ς) (hA3 : G.Assumption3 ς) (x : ℝ) :
    ∫ θ, G.postDensity ς x θ = 1 := by
  unfold RegimeGame.postDensity
  rw [integral_div]
  exact div_self (pw_pos G hς hA3 x).ne'

/-- The gain from attacking is affine in the cost. -/
lemma gain_eq (hς : 0 < ς) (hA3 : G.Assumption3 ς) (c : ℝ) (π : ℝ → ℝ) (x : ℝ)
    (hS : MeasurableSet {θ' | θ' < G.attackMass ς π θ'}) :
    G.gain ς c π x = (1 + c) * (∫ θ, {θ' | θ' < G.attackMass ς π θ'}.indicator (fun _ => (1 : ℝ)) θ *
      G.postDensity ς x θ) - c := by
  unfold RegimeGame.gain
  have hpd := pd_int G hς hA3 x
  set S := {θ' | θ' < G.attackMass ς π θ'}
  have hind : Integrable (fun θ => S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) :=
    hpd.bdd_mul (c := 1) ((measurable_const.indicator hS).aestronglyMeasurable)
      (Eventually.of_forall (fun θ => by
        by_cases h : θ ∈ S <;> simp [Set.indicator, h]))
  have e : (fun θ => ((1 + c) * (S.indicator (fun _ => (1 : ℝ)) θ) - c) * G.postDensity ς x θ) =
      fun θ => (1 + c) * (S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) -
        c * G.postDensity ς x θ := by
    funext θ; ring
  rw [e, integral_sub (hind.const_mul _) (hpd.const_mul _), integral_const_mul,
    integral_const_mul, pd_one G hς hA3 x, mul_one]

/-- **Raising the cost of a failed attack strictly lowers the gain from attacking** against any
cutoff profile (proof of Proposition 5, p. 35: `U(c',x,y) - U(c,x,y) = (c'-c)[F_θ(θ*(y)|x) - 1] < 0`). -/
theorem gain_cost_strict (hς : 0 < ς) (hA3 : G.Assumption3 ς) (y x : ℝ) {c c' : ℝ}
    (hcc : c < c') :
    G.gain ς c' (RegimeGame.cutoff y).1 x < G.gain ς c (RegimeGame.cutoff y).1 x := by
  have hA3' := hA3
  obtain ⟨hqc, hpc, hqpos, hppos, -, -, hqi, hq1, -, -, -, -, -, hpdpos, -⟩ := hA3'
  have hSe : {θ' | θ' < G.attackMass ς (RegimeGame.cutoff y).1 θ'} =
      {θ' | θ' < Qc G.q ((y - θ') / ς)} := by
    ext θ; simp only [mem_ofPred_eq, attack_cutoff G hς]
  have hS : MeasurableSet {θ' | θ' < G.attackMass ς (RegimeGame.cutoff y).1 θ'} := by
    rw [hSe]
    exact (isOpen_lt continuous_id ((Qc_cont hqi).comp
      ((continuous_const.sub continuous_id).div_const ς))).measurableSet
  rw [gain_eq G hς hA3 c' _ x hS, gain_eq G hς hA3 c _ x hS]
  set S := {θ' | θ' < G.attackMass ς (RegimeGame.cutoff y).1 θ'} with hSdef
  set J := ∫ θ, S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ with hJ
  have hpd := pd_int G hς hA3 x
  have hind : Integrable (fun θ => S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) :=
    hpd.bdd_mul (c := 1) ((measurable_const.indicator hS).aestronglyMeasurable)
      (Eventually.of_forall (fun θ => by
        by_cases h : θ ∈ S <;> simp [Set.indicator, h]))
  have hI : J < 1 := by
    have hpos : 0 < ∫ θ in Ici (1 : ℝ), G.postDensity ς x θ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall (fun θ => (hpdpos x θ).le)) hpd.integrableOn]
      have hsupp : Function.support (G.postDensity ς x) = univ := by
        ext t; simp only [Function.mem_support, mem_univ, iff_true]; exact (hpdpos x t).ne'
      rw [hsupp, univ_inter]
      simp
    have hmono : ∫ θ in Ici (1 : ℝ), G.postDensity ς x θ ≤
        ∫ θ, (G.postDensity ς x θ - S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) := by
      rw [← integral_indicator measurableSet_Ici]
      refine integral_mono (hpd.indicator measurableSet_Ici) (hpd.sub hind) (fun θ => ?_)
      by_cases h1 : θ ∈ Ici (1 : ℝ)
      · have hnot : θ ∉ S := by
          rw [hSe]; simp only [mem_ofPred_eq, not_lt]
          exact (Qc_le_one hqi hqpos hq1 _).trans h1
        simp [Set.indicator, h1, hnot]
      · have := hpdpos x θ
        by_cases h2 : θ ∈ S
        · simp [Set.indicator, h1, h2]
        · simp [Set.indicator, h1, h2]; linarith
    rw [integral_sub hpd hind, pd_one G hς hA3 x] at hmono
    linarith
  nlinarith

end

end ReputationExit.P5

-- ===== part T2G =====


namespace ReputationExit.T2G

open MeasureTheory Set Filter Topology

noncomputable section

variable (G : RegimeGame) {ς : ℝ}

lemma attackMass_meas (π : AttackProfile) (hq : Measurable G.q) :
    Measurable (G.attackMass ς π.1) := by
  unfold RegimeGame.attackMass
  have hm : Measurable (fun z : ℝ × ℝ => π.1 (z.1 + ς * z.2) * G.q z.2) :=
    (π.2.1.comp (measurable_fst.add (measurable_snd.const_mul ς))).mul (hq.comp measurable_snd)
  exact (StronglyMeasurable.integral_prod_right' (ν := volume) hm.stronglyMeasurable).measurable

lemma fail_meas (π : AttackProfile) (hq : Measurable G.q) :
    MeasurableSet {θ' | θ' < G.attackMass ς π.1 θ'} :=
  measurableSet_lt measurable_id (attackMass_meas G π hq)

end

end ReputationExit.T2G

namespace ReputationExit

open MeasureTheory Set Filter

theorem gainMixed_mean_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {C : Set ℝ} (hC : ∃ K, ∀ c ∈ C, |c| ≤ K) (γ : PMF C) :
    (∀ (π : AttackProfile) (x : ℝ),
      G.gainMixed ς γ π.1 x = G.gain ς (∑' c : C, (γ c).toReal * c) π.1 x) ∧
    G.nash ς γ = {π | ∀ x,
      (0 < G.gain ς (∑' c : C, (γ c).toReal * c) π.1 x → π.1 x = 1) ∧
      (G.gain ς (∑' c : C, (γ c).toReal * c) π.1 x < 0 → π.1 x = 0)} := by
  obtain ⟨K, hK⟩ := hC
  have hqm : Measurable G.q := hA3.1.measurable
  have hγs : Summable (fun c : C => (γ c).toReal) :=
    ENNReal.summable_toReal (PMF.tsum_coe γ ▸ ENNReal.one_ne_top)
  have hγ1 : ∑' c : C, (γ c).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun c => PMF.apply_ne_top γ c), PMF.tsum_coe]; simp
  have hγc : Summable (fun c : C => (γ c).toReal * c) := by
    refine Summable.of_norm_bounded (g := fun c : C => (γ c).toReal * K) (hγs.mul_right K)
      (fun c => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hK c c.2) ENNReal.toReal_nonneg
  have key : ∀ (π : AttackProfile) (x : ℝ),
      G.gainMixed ς γ π.1 x = G.gain ς (∑' c : C, (γ c).toReal * c) π.1 x := by
    intro π x
    have hS := T2G.fail_meas G (ς := ς) π hqm
    set I := ∫ θ, {θ' | θ' < G.attackMass ς π.1 θ'}.indicator (fun _ => (1 : ℝ)) θ *
      G.postDensity ς x θ with hI
    unfold RegimeGame.gainMixed
    simp_rw [P5.gain_eq G hς hA3 _ π.1 x hS]
    rw [← hI]
    have e : (fun c : C => (γ c).toReal * ((1 + (c : ℝ)) * I - c)) =
        fun c => (γ c).toReal * I + ((γ c).toReal * c) * (I - 1) := by
      funext c; ring
    rw [e, (hγs.mul_right I).tsum_add (hγc.mul_right _), tsum_mul_right, tsum_mul_right, hγ1]
    ring
  refine ⟨key, ?_⟩
  ext π
  simp only [RegimeGame.nash, mem_ofPred_eq, key]

end ReputationExit

-- ===== part T2H =====


namespace ReputationExit.T2H

open MeasureTheory Set Filter Topology

noncomputable section

variable (G : RegimeGame) {ς : ℝ}

lemma attackMass_mem (hA3 : G.Assumption3 ς) (π : AttackProfile) (θ : ℝ) :
    G.attackMass ς π.1 θ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hqc, -, hqpos, -, -, -, hqi, hq1, -⟩ := hA3
  unfold RegimeGame.attackMass
  have hm : AEStronglyMeasurable (fun e => π.1 (θ + ς * e)) volume :=
    (π.2.1.comp (measurable_const.add (measurable_id.const_mul ς))).aestronglyMeasurable
  have hint : Integrable (fun e => π.1 (θ + ς * e) * G.q e) :=
    hqi.bdd_mul (c := 1) hm (Eventually.of_forall (fun e => by
      have := π.2.2 (θ + ς * e)
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2))
  constructor
  · exact integral_nonneg (fun e => mul_nonneg (π.2.2 _).1 (hqpos e).le)
  · calc (∫ e, π.1 (θ + ς * e) * G.q e) ≤ ∫ e, G.q e :=
          integral_mono hint hqi (fun e => by
            have := π.2.2 (θ + ς * e)
            exact mul_le_of_le_one_left (hqpos e).le this.2)
      _ = 1 := hq1

end

end ReputationExit.T2H

namespace ReputationExit

open MeasureTheory Set Filter

theorem dominance_regions_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (π : AttackProfile) :
    (∀ θ < 0, θ < G.attackMass ς π.1 θ) ∧ (∀ θ, 1 ≤ θ → G.attackMass ς π.1 θ ≤ θ) ∧
    ∀ c : ℝ, -1 ≤ c → ∀ x : ℝ,
      (1 + c) * G.condCdfTheta ς x 0 - c ≤ G.gain ς c π.1 x ∧
      G.gain ς c π.1 x ≤ (1 + c) * G.condCdfTheta ς x 1 - c := by
  have hmem := T2H.attackMass_mem G hA3 π
  have hlow : ∀ θ < 0, θ < G.attackMass ς π.1 θ := fun θ hθ =>
    lt_of_lt_of_le hθ (hmem θ).1
  have hup : ∀ θ, 1 ≤ θ → G.attackMass ς π.1 θ ≤ θ := fun θ hθ => (hmem θ).2.trans hθ
  refine ⟨hlow, hup, fun c hc x => ?_⟩
  have hqm : Measurable G.q := hA3.1.measurable
  have hS := T2G.fail_meas G (ς := ς) π hqm
  have hpd := P5.pd_int G hς hA3 x
  have hpos : ∀ θ, 0 ≤ G.postDensity ς x θ := fun θ => (hA3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x θ).le
  rw [P5.gain_eq G hς hA3 c π.1 x hS]
  set S := {θ' | θ' < G.attackMass ς π.1 θ'}
  have hI : (∫ θ, S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) =
      ∫ θ in S, G.postDensity ς x θ := by
    rw [← integral_indicator hS]; congr 1; funext θ
    by_cases h : θ ∈ S <;> simp [Set.indicator, h]
  rw [hI]
  have h1 : G.condCdfTheta ς x 0 ≤ ∫ θ in S, G.postDensity ς x θ := by
    unfold RegimeGame.condCdfTheta
    rw [integral_Iic_eq_integral_Iio]
    exact setIntegral_mono_set hpd.integrableOn (Eventually.of_forall hpos)
      (Eventually.of_forall (fun θ hθ => hlow θ hθ))
  have h2 : ∫ θ in S, G.postDensity ς x θ ≤ G.condCdfTheta ς x 1 := by
    unfold RegimeGame.condCdfTheta
    refine setIntegral_mono_set hpd.integrableOn (Eventually.of_forall hpos)
      (Eventually.of_forall (fun θ hθ => ?_))
    by_contra h
    have : 1 ≤ θ := (not_le.1 h).le
    exact absurd (hup θ this) (not_le.2 hθ)
  have hc' : 0 ≤ 1 + c := by linarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 hc']
  · nlinarith [mul_le_mul_of_nonneg_left h2 hc']

end ReputationExit

-- ===== part T2I =====


namespace ReputationExit

open MeasureTheory Set Filter

theorem idsds_first_round_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {c : ℝ} (hc : 0 < c) (π : AttackProfile) (hπ : π ∈ G.undominated ς c 1) (x : ℝ) :
    (c / (1 + c) < G.condCdfTheta ς x 0 → π.1 x = 1) ∧
    (G.condCdfTheta ς x 1 < c / (1 + c) → π.1 x = 0) := by
  have h1c : 0 < 1 + c := by linarith
  have hb := fun π' : AttackProfile => (dominance_regions_main G hς hA3 π').2.2 c (by linarith) x
  obtain ⟨-, hπx⟩ := hπ
  constructor
  · intro h
    refine (hπx x).2 (fun π' _ => ?_)
    have := (hb π').1
    rw [div_lt_iff₀ h1c] at h
    nlinarith
  · intro h
    refine (hπx x).1 (fun π' _ => ?_)
    have := (hb π').2
    rw [lt_div_iff₀ h1c] at h
    nlinarith

end ReputationExit

-- ===== part T2K =====


namespace ReputationExit.T2K

open MeasureTheory Set Filter

noncomputable section

variable (G : RegimeGame) {ς : ℝ}

lemma attackMass_mono (hA3 : G.Assumption3 ς) (π π' : AttackProfile) (h : ∀ x, π.1 x ≤ π'.1 x)
    (θ : ℝ) : G.attackMass ς π.1 θ ≤ G.attackMass ς π'.1 θ := by
  have hqpos : ∀ x, 0 < G.q x := hA3.2.2.1
  have hqi : Integrable G.q := hA3.2.2.2.2.2.2.1
  unfold RegimeGame.attackMass
  have hint : ∀ ρ : AttackProfile, Integrable (fun e => ρ.1 (θ + ς * e) * G.q e) := fun ρ =>
    hqi.bdd_mul (c := 1)
      ((ρ.2.1.comp (measurable_const.add (measurable_id.const_mul ς))).aestronglyMeasurable)
      (Eventually.of_forall (fun e => by
        have := ρ.2.2 (θ + ς * e)
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2))
  exact integral_mono (hint π) (hint π') (fun e =>
    mul_le_mul_of_nonneg_right (h _) (hqpos e).le)

lemma gain_mono (hς : 0 < ς) (hA3 : G.Assumption3 ς) {c : ℝ} (hc : -1 ≤ c)
    (π π' : AttackProfile) (h : ∀ x, π.1 x ≤ π'.1 x) (x : ℝ) :
    G.gain ς c π.1 x ≤ G.gain ς c π'.1 x := by
  have hqm : Measurable G.q := hA3.1.measurable
  have hpos : ∀ θ, 0 ≤ G.postDensity ς x θ := fun θ =>
    (hA3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x θ).le
  have hpd := P5.pd_int G hς hA3 x
  have hS := T2G.fail_meas G (ς := ς) π hqm
  have hS' := T2G.fail_meas G (ς := ς) π' hqm
  rw [P5.gain_eq G hς hA3 c _ x hS, P5.gain_eq G hς hA3 c _ x hS']
  have hI : ∀ (S : Set ℝ), MeasurableSet S →
      (∫ θ, S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) =
        ∫ θ in S, G.postDensity ς x θ := by
    intro S hSm
    rw [← integral_indicator hSm]; congr 1; funext θ
    by_cases hθ : θ ∈ S <;> simp [Set.indicator, hθ]
  rw [hI _ hS, hI _ hS']
  have : ∫ θ in {θ' | θ' < G.attackMass ς π.1 θ'}, G.postDensity ς x θ ≤
      ∫ θ in {θ' | θ' < G.attackMass ς π'.1 θ'}, G.postDensity ς x θ :=
    setIntegral_mono_set hpd.integrableOn (Eventually.of_forall hpos)
      (Eventually.of_forall (fun θ hθ => lt_of_lt_of_le hθ (attackMass_mono G hA3 π π' h θ)))
  have hc' : 0 ≤ 1 + c := by linarith
  nlinarith [mul_le_mul_of_nonneg_left this hc']

end

end ReputationExit.T2K

namespace ReputationExit

open MeasureTheory Set Filter

theorem idsds_step_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {c : ℝ} (hc : -1 ≤ c) (k : ℕ) :
    (∀ ℓ : ℝ, (∀ π ∈ G.undominated ς c k, ∀ x < ℓ, π.1 x = 1) →
      ∀ π ∈ G.undominated ς c (k + 1), ∀ x,
        0 < G.gain ς c (RegimeGame.cutoff ℓ).1 x → π.1 x = 1) ∧
    (∀ u : ℝ, (∀ π ∈ G.undominated ς c k, ∀ x, u ≤ x → π.1 x = 0) →
      ∀ π ∈ G.undominated ς c (k + 1), ∀ x,
        G.gain ς c (RegimeGame.cutoff u).1 x < 0 → π.1 x = 0) := by
  constructor
  · intro ℓ hℓ π hπ x hx
    refine (hπ.2 x).2 (fun π' hπ' => lt_of_lt_of_le hx ?_)
    refine T2K.gain_mono G hς hA3 hc _ _ (fun y => ?_) x
    simp only [RegimeGame.cutoff, Set.indicator, Set.mem_Iio]
    split_ifs with hy
    · exact (hℓ π' hπ' y hy).symm.le
    · exact (π'.2.2 y).1
  · intro u hu π hπ x hx
    refine (hπ.2 x).1 (fun π' hπ' => lt_of_le_of_lt ?_ hx)
    refine T2K.gain_mono G hς hA3 hc _ _ (fun y => ?_) x
    simp only [RegimeGame.cutoff, Set.indicator, Set.mem_Iio]
    split_ifs with hy
    · exact (π'.2.2 y).2
    · exact (hu π' hπ' y (not_lt.1 hy)).le

end ReputationExit

-- ===== part T2A =====


namespace ReputationExit.T2

open MeasureTheory Set Filter

noncomputable section

variable (G : RegimeGame)

lemma tail_le (hpi : Integrable G.p) (hp0 : ∀ θ, 0 ≤ G.p θ)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) {η : ℝ} (hη : 0 < η) (T : Set ℝ)
    (hT : MeasurableSet T) (hTη : ∀ θ ∈ T, η ≤ |θ - G.mu|) :
    ∫ θ in T, G.p θ ≤ G.variance / η ^ 2 := by
  have hη2 : 0 < η ^ 2 := by positivity
  have hg : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ / η ^ 2) := hvar.div_const _
  calc ∫ θ in T, G.p θ ≤ ∫ θ in T, (θ - G.mu) ^ 2 * G.p θ / η ^ 2 := by
        refine setIntegral_mono_on hpi.integrableOn hg.integrableOn hT (fun θ hθ => ?_)
        have h1 := hTη θ hθ
        have h2 : η ^ 2 ≤ (θ - G.mu) ^ 2 := by
          have := sq_le_sq' (by linarith [abs_nonneg (θ - G.mu), neg_abs_le (θ - G.mu)]) h1
          rwa [sq_abs] at this
        rw [le_div_iff₀ hη2]
        have := hp0 θ
        nlinarith
    _ ≤ ∫ θ, (θ - G.mu) ^ 2 * G.p θ / η ^ 2 :=
        setIntegral_le_integral hg (Eventually.of_forall (fun θ =>
          div_nonneg (mul_nonneg (sq_nonneg _) (hp0 θ)) hη2.le))
    _ = G.variance / η ^ 2 := by unfold RegimeGame.variance; rw [integral_div]

/-- **Chebyshev bounds on the survival probability** (proof of Theorem 2, pp. 36–37). If the
regime survives every strength `θ ≥ μ - η`, its survival probability is at least
`1 - var(θ)/η²`; if it falls at every strength `θ ≤ μ + η`, the survival probability is at most
`var(θ)/η²`. -/
theorem survival_chebyshev (hpi : Integrable G.p) (hp0 : ∀ θ, 0 ≤ G.p θ)
    (hp1 : ∫ θ, G.p θ = 1) (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    {η : ℝ} (hη : 0 < η) (ς : ℝ) (π : ℝ → ℝ) :
    ((∀ θ, G.mu - η ≤ θ → G.attackMass ς π θ ≤ θ) →
        1 - G.variance / η ^ 2 ≤ G.survivalProb ς π) ∧
    ((∀ θ, θ ≤ G.mu + η → θ < G.attackMass ς π θ) →
        G.survivalProb ς π ≤ G.variance / η ^ 2) := by
  constructor
  · intro hsurv
    have h1 : ∫ θ in Ici (G.mu - η), G.p θ ≤ G.survivalProb ς π := by
      unfold RegimeGame.survivalProb
      refine setIntegral_mono_set hpi.integrableOn
        (Eventually.of_forall (fun θ => hp0 θ)) (Eventually.of_forall (fun θ hθ => ?_))
      exact hsurv θ hθ
    have h2 := integral_add_compl (measurableSet_Iio : MeasurableSet (Iio (G.mu - η))) hpi
    rw [compl_Iio, hp1] at h2
    have h3 := tail_le G hpi hp0 hvar hη (Iio (G.mu - η)) measurableSet_Iio (fun θ hθ => by
      have : θ < G.mu - η := hθ
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith)
    linarith
  · intro hfall
    have h1 : G.survivalProb ς π ≤ ∫ θ in Ioi (G.mu + η), G.p θ := by
      unfold RegimeGame.survivalProb
      refine setIntegral_mono_set hpi.integrableOn
        (Eventually.of_forall (fun θ => hp0 θ)) (Eventually.of_forall (fun θ hθ => ?_))
      by_contra hc
      have : θ ≤ G.mu + η := not_lt.1 hc
      have := hfall θ this
      have h' : G.attackMass ς π θ ≤ θ := hθ
      linarith
    have h3 := tail_le G hpi hp0 hvar hη (Ioi (G.mu + η)) measurableSet_Ioi (fun θ hθ => by
      have : G.mu + η < θ := hθ
      rw [abs_of_pos (by linarith)]; linarith)
    linarith

end

end ReputationExit.T2

-- ===== part T2D =====


namespace ReputationExit.T2

open MeasureTheory Set Filter Topology

noncomputable section

variable (G : RegimeGame) {ς : ℝ}

lemma attack_cutoff_anti (hς : 0 < ς) (hqi : Integrable G.q) (hqpos : ∀ x, 0 < G.q x) (x : ℝ) :
    Antitone (G.attackMass ς (RegimeGame.cutoff x).1) := by
  intro a b hab
  rw [P5.attack_cutoff G hς, P5.attack_cutoff G hς]
  refine (P5.Qc_strictMono hqi hqpos).monotone ?_
  exact div_le_div_of_nonneg_right (by linarith) hς.le

lemma below_threshold_lt (hς : 0 < ς) (hqi : Integrable G.q) (hqpos : ∀ x, 0 < G.q x)
    (x θh : ℝ) (hθh : ∀ θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh)
    (θ : ℝ) (hθ : θ < θh) : θ < G.attackMass ς (RegimeGame.cutoff x).1 θ := by
  have h1 : θh ≤ G.attackMass ς (RegimeGame.cutoff x).1 θh := (hθh θh).2 le_rfl
  have h2 := attack_cutoff_anti G hς hqi hqpos x hθ.le
  linarith

end

end ReputationExit.T2

namespace ReputationExit

open MeasureTheory Set Filter

theorem cutoff_survival_threshold_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς)
    (hA3 : G.Assumption3 ς) (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    (x θh : ℝ) (hθh : ∀ θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh)
    {η : ℝ} (hη : 0 < η) :
    G.survivalProb ς (RegimeGame.cutoff x).1 = 1 - ∫ θ in Iic θh, G.p θ ∧
    (θh < G.mu - η → 1 - G.variance / η ^ 2 ≤ G.survivalProb ς (RegimeGame.cutoff x).1) ∧
    (G.mu + η < θh → G.survivalProb ς (RegimeGame.cutoff x).1 ≤ G.variance / η ^ 2) := by
  obtain ⟨-, -, hqpos, hppos, -, -, hqi, -, hpi, hp1, -⟩ := hA3
  have hp0 : ∀ θ, 0 ≤ G.p θ := fun θ => (hppos θ).le
  set A := G.attackMass ς (RegimeGame.cutoff x).1 with hA
  have hcheb := T2.survival_chebyshev G hpi hp0 hp1 hvar hη ς (RegimeGame.cutoff x).1
  refine ⟨?_, fun h => hcheb.1 (fun θ hθ => ?_), fun h => hcheb.2 (fun θ hθ => ?_)⟩
  · -- `Ioi θh ⊆ {A ≤ θ} ⊆ Ici θh`
    have hsub1 : Ioi θh ⊆ {θ | A θ ≤ θ} := by
      intro θ hθ
      have : ¬ θ ≤ A θ := fun h' => absurd ((hθh θ).1 h') (not_le.2 hθ)
      exact (not_le.1 this).le
    have hsub2 : {θ | A θ ≤ θ} ⊆ Ici θh := by
      intro θ hθ
      by_contra hc
      have := T2.below_threshold_lt G hς hqi hqpos x θh hθh θ (not_le.1 hc)
      exact absurd hθ (not_le.2 this)
    have hle1 : ∫ θ in Ioi θh, G.p θ ≤ G.survivalProb ς (RegimeGame.cutoff x).1 :=
      setIntegral_mono_set hpi.integrableOn (Eventually.of_forall hp0)
        (Eventually.of_forall hsub1)
    have hle2 : G.survivalProb ς (RegimeGame.cutoff x).1 ≤ ∫ θ in Ici θh, G.p θ :=
      setIntegral_mono_set hpi.integrableOn (Eventually.of_forall hp0)
        (Eventually.of_forall hsub2)
    rw [integral_Ici_eq_integral_Ioi] at hle2
    have h2 := integral_add_compl (measurableSet_Iic : MeasurableSet (Iic θh)) hpi
    rw [compl_Iic, hp1] at h2
    linarith
  · have h1 : ¬ θ ≤ A θ := fun h' => by linarith [(hθh θ).1 h']
    exact (not_le.1 h1).le
  · exact T2.below_threshold_lt G hς hqi hqpos x θh hθh θ (by linarith)

end ReputationExit

-- ===== part T2J =====


namespace ReputationExit

open MeasureTheory Set Filter

theorem gain_cutoff_monotone_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (θh : ℝ → ℝ) (hθh : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k) :
    (∀ c k x, G.gain ς c (RegimeGame.cutoff k).1 x = (1 + c) * G.condCdfTheta ς x (θh k) - c) ∧
    Monotone θh ∧
    (∀ c, -1 ≤ c → ∀ x, Monotone (fun k => G.gain ς c (RegimeGame.cutoff k).1 x)) ∧
    (∀ c, -1 ≤ c → ∀ k, Antitone (fun x => G.gain ς c (RegimeGame.cutoff k).1 x)) := by
  have hqm : Measurable G.q := hA3.1.measurable
  have hqpos : ∀ x, 0 < G.q x := hA3.2.2.1
  have hqi : Integrable G.q := hA3.2.2.2.2.2.2.1
  have hpos : ∀ x θ, 0 ≤ G.postDensity ς x θ := fun x θ =>
    (hA3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x θ).le
  have hanti : ∀ θ, Antitone (fun x => G.condCdfTheta ς x θ) := hA3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- the formula
  have hform : ∀ c k x, G.gain ς c (RegimeGame.cutoff k).1 x =
      (1 + c) * G.condCdfTheta ς x (θh k) - c := by
    intro c k x
    have hS := T2G.fail_meas G (ς := ς) (RegimeGame.cutoff k) hqm
    rw [P5.gain_eq G hς hA3 c _ x hS]
    congr 2
    set S := {θ' | θ' < G.attackMass ς (RegimeGame.cutoff k).1 θ'}
    have hI : (∫ θ, S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) =
        ∫ θ in S, G.postDensity ς x θ := by
      rw [← integral_indicator hS]; congr 1; funext θ
      by_cases h : θ ∈ S <;> simp [Set.indicator, h]
    rw [hI]
    have hpd := P5.pd_int G hς hA3 x
    have h1 : Iio (θh k) ⊆ S := fun θ hθ =>
      T2.below_threshold_lt G hς hqi hqpos k (θh k) (hθh k) θ hθ
    have h2 : S ⊆ Iic (θh k) := fun θ hθ => (hθh k θ).1 (le_of_lt hθ)
    have hle1 : ∫ θ in Iio (θh k), G.postDensity ς x θ ≤ ∫ θ in S, G.postDensity ς x θ :=
      setIntegral_mono_set hpd.integrableOn (Eventually.of_forall (hpos x))
        (Eventually.of_forall h1)
    have hle2 : ∫ θ in S, G.postDensity ς x θ ≤ ∫ θ in Iic (θh k), G.postDensity ς x θ :=
      setIntegral_mono_set hpd.integrableOn (Eventually.of_forall (hpos x))
        (Eventually.of_forall h2)
    rw [← integral_Iic_eq_integral_Iio] at hle1
    unfold RegimeGame.condCdfTheta
    linarith
  -- monotonicity of the threshold
  have hmono : Monotone θh := by
    intro k k' hkk
    apply (hθh k' (θh k)).1
    have h1 := (hθh k (θh k)).2 le_rfl
    refine h1.trans ?_
    rw [P5.attack_cutoff G hς, P5.attack_cutoff G hς]
    exact (P5.Qc_strictMono hqi hqpos).monotone (div_le_div_of_nonneg_right (by linarith) hς.le)
  refine ⟨hform, hmono, fun c hc x k k' hkk => ?_, fun c hc k x x' hxx => ?_⟩
  · simp only [hform]
    have : G.condCdfTheta ς x (θh k) ≤ G.condCdfTheta ς x (θh k') := by
      unfold RegimeGame.condCdfTheta
      exact setIntegral_mono_set (P5.pd_int G hς hA3 x).integrableOn
        (Eventually.of_forall (hpos x)) (Eventually.of_forall (Iic_subset_Iic.2 (hmono hkk)))
    nlinarith
  · simp only [hform]
    have := hanti (θh k) hxx
    nlinarith

end ReputationExit

-- ===== part T2L =====


namespace ReputationExit.T2L

open MeasureTheory Set Filter Topology

noncomputable section

variable (G : RegimeGame) {ς : ℝ}

lemma pw_cont_x (hA3 : G.Assumption3 ς) (θ : ℝ) : Continuous (fun x => G.postWeight ς x θ) := by
  unfold RegimeGame.postWeight
  exact continuous_const.mul (hA3.1.comp ((continuous_id.sub continuous_const).div_const ς))

lemma pw_cont_θ (hA3 : G.Assumption3 ς) (x : ℝ) : Continuous (fun θ => G.postWeight ς x θ) := by
  unfold RegimeGame.postWeight
  exact hA3.2.1.mul (hA3.1.comp ((continuous_const.sub continuous_id).div_const ς))

lemma pw_bound (hA3 : G.Assumption3 ς) :
    ∃ Bq : ℝ, ∀ x θ, ‖G.postWeight ς x θ‖ ≤ Bq * G.p θ := by
  obtain ⟨-, -, hqpos, hppos, ⟨Bq, hBq⟩, -⟩ := hA3
  refine ⟨Bq, fun x θ => ?_⟩
  unfold RegimeGame.postWeight
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (hppos θ) (hqpos _)), mul_comm]
  exact mul_le_mul_of_nonneg_right (hBq ⟨_, rfl⟩) (hppos θ).le

lemma num_cont (hA3 : G.Assumption3 ς) :
    Continuous (fun z : ℝ × ℝ => ∫ θ, (Iic z.1).indicator (fun θ => G.postWeight ς z.2 θ) θ) := by
  obtain ⟨Bq, hB⟩ := pw_bound G hA3
  have hpi : Integrable G.p := hA3.2.2.2.2.2.2.2.2.1
  rw [continuous_iff_continuousAt]
  intro z0
  refine continuousAt_of_dominated (bound := fun θ => Bq * G.p θ) ?_ ?_ (hpi.const_mul Bq) ?_
  · exact Eventually.of_forall (fun z =>
      ((pw_cont_θ G hA3 z.2).measurable.indicator measurableSet_Iic).aestronglyMeasurable)
  · refine Eventually.of_forall (fun z => Eventually.of_forall (fun θ => ?_))
    by_cases h : θ ∈ Iic z.1
    · rw [indicator_of_mem h]; exact hB _ _
    · rw [indicator_of_notMem h, norm_zero]
      exact le_trans (norm_nonneg _) (hB z.2 θ)
  · have hne : ∀ᵐ θ ∂(volume : Measure ℝ), θ ≠ z0.1 := by
      rw [ae_iff]; simp
    filter_upwards [hne] with θ hθ
    rcases lt_or_gt_of_ne hθ with h | h
    · -- `θ < t₀`: locally the indicator is `1`
      have hev : ∀ᶠ z in 𝓝 z0, (Iic z.1).indicator (fun θ => G.postWeight ς z.2 θ) θ =
          G.postWeight ς z.2 θ := by
        have : ∀ᶠ z in 𝓝 z0, θ < z.1 :=
          (continuous_fst.tendsto z0).eventually (lt_mem_nhds h)
        filter_upwards [this] with z hz
        exact indicator_of_mem (mem_Iic.2 hz.le) _
      refine ContinuousAt.congr ?_ (EventuallyEq.symm hev)
      exact ((pw_cont_x G hA3 θ).comp continuous_snd).continuousAt
    · have hev : ∀ᶠ z in 𝓝 z0, (Iic z.1).indicator (fun θ => G.postWeight ς z.2 θ) θ = 0 := by
        have : ∀ᶠ z in 𝓝 z0, z.1 < θ :=
          (continuous_fst.tendsto z0).eventually (gt_mem_nhds h)
        filter_upwards [this] with z hz
        exact indicator_of_notMem (fun h' => absurd (mem_Iic.1 h') (not_le.2 hz)) _
      exact ContinuousAt.congr continuousAt_const (EventuallyEq.symm hev)

lemma den_cont (hA3 : G.Assumption3 ς) : Continuous (fun x => ∫ θ, G.postWeight ς x θ) := by
  obtain ⟨Bq, hB⟩ := pw_bound G hA3
  have hpi : Integrable G.p := hA3.2.2.2.2.2.2.2.2.1
  exact continuous_of_dominated (bound := fun θ => Bq * G.p θ)
    (fun x => (pw_cont_θ G hA3 x).aestronglyMeasurable)
    (fun x => Eventually.of_forall (fun θ => hB x θ)) (hpi.const_mul Bq)
    (Eventually.of_forall (fun θ => pw_cont_x G hA3 θ))

lemma cdf_eq (x t : ℝ) : G.condCdfTheta ς x t =
    (∫ θ, (Iic t).indicator (fun θ => G.postWeight ς x θ) θ) / ∫ θ, G.postWeight ς x θ := by
  unfold RegimeGame.condCdfTheta RegimeGame.postDensity
  rw [integral_indicator measurableSet_Iic, integral_div]

end

end ReputationExit.T2L

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem cutoff_gain_continuous_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς)
    (hA3 : G.Assumption3 ς)
    (θh : ℝ → ℝ) (hθh : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k) :
    Continuous (fun z : ℝ × ℝ => G.condCdfTheta ς z.2 z.1) ∧ Continuous θh ∧
    (∀ c k, Continuous (fun x => G.gain ς c (RegimeGame.cutoff k).1 x)) ∧
    (∀ c, Continuous (fun x => G.gain ς c (RegimeGame.cutoff x).1 x)) := by
  have hqpos : ∀ x, 0 < G.q x := hA3.2.2.1
  have hqi : Integrable G.q := hA3.2.2.2.2.2.2.1
  have hF : Continuous (fun z : ℝ × ℝ => G.condCdfTheta ς z.2 z.1) := by
    have e : (fun z : ℝ × ℝ => G.condCdfTheta ς z.2 z.1) = fun z =>
        (∫ θ, (Iic z.1).indicator (fun θ => G.postWeight ς z.2 θ) θ) /
          ∫ θ, G.postWeight ς z.2 θ := by
      funext z; exact T2L.cdf_eq G z.2 z.1
    rw [e]
    exact (T2L.num_cont G hA3).div ((T2L.den_cont G hA3).comp continuous_snd)
      (fun z => (P5.pw_pos G hς hA3 z.2).ne')
  have hAc : ∀ a : ℝ, Continuous (fun k => G.attackMass ς (RegimeGame.cutoff k).1 a) := by
    intro a
    have e : (fun k => G.attackMass ς (RegimeGame.cutoff k).1 a) =
        fun k => P5.Qc G.q ((k - a) / ς) := by
      funext k; exact P5.attack_cutoff G hς k a
    rw [e]
    exact (P5.Qc_cont hqi).comp ((continuous_id.sub continuous_const).div_const ς)
  have hθc : Continuous θh := by
    rw [continuous_iff_continuousAt]
    intro k0
    rw [ContinuousAt, tendsto_order]
    constructor
    · intro a ha
      set a' := (a + θh k0) / 2
      have h1 : a' < θh k0 := by simp only [a']; linarith
      have h2 := T2.below_threshold_lt G hς hqi hqpos k0 (θh k0) (hθh k0) a' h1
      filter_upwards [((hAc a').tendsto k0).eventually (lt_mem_nhds h2)] with k hk
      have := (hθh k a').1 hk.le
      simp only [a'] at this ⊢; linarith
    · intro b hb
      set b' := (b + θh k0) / 2
      have h1 : θh k0 < b' := by simp only [b']; linarith
      have h2 : G.attackMass ς (RegimeGame.cutoff k0).1 b' < b' := by
        by_contra hc
        exact absurd ((hθh k0 b').1 (not_lt.1 hc)) (not_le.2 h1)
      filter_upwards [((hAc b').tendsto k0).eventually (gt_mem_nhds h2)] with k hk
      have : ¬ b' ≤ θh k := fun h' => absurd ((hθh k b').2 h') (not_le.2 hk)
      simp only [b'] at this ⊢; linarith [not_le.1 this]
  have hform := (gain_cutoff_monotone_main G hς hA3 θh hθh).1
  refine ⟨hF, hθc, fun c k => ?_, fun c => ?_⟩
  · simp only [hform]
    exact (continuous_const.mul (hF.comp (continuous_const.prodMk continuous_id))).sub
      continuous_const
  · simp only [hform]
    exact (continuous_const.mul (hF.comp (hθc.prodMk continuous_id))).sub continuous_const

end ReputationExit

-- ===== part T2M =====


namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem idsds_sandwich_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {c : ℝ} (hc : 0 < c)
    (θh : ℝ → ℝ) (hθh : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k) :
    (∀ ℓ0 ℓ : ℝ, (∀ x < ℓ0, c / (1 + c) < G.condCdfTheta ς x 0) →
      (∀ y, ℓ0 ≤ y → y < ℓ → 0 < G.gain ς c (RegimeGame.cutoff y).1 y) →
      ∀ π : AttackProfile, G.SurvivesIDSDS ς c π → ∀ x < ℓ, π.1 x = 1) ∧
    (∀ u0 u : ℝ, (∀ x, u0 ≤ x → G.condCdfTheta ς x 1 < c / (1 + c)) →
      (∀ y, u < y → y ≤ u0 → G.gain ς c (RegimeGame.cutoff y).1 y < 0) →
      ∀ π : AttackProfile, G.SurvivesIDSDS ς c π → ∀ x, u < x → π.1 x = 0) := by
  obtain ⟨hF, hθc, -, -⟩ := cutoff_gain_continuous_main G hς hA3 θh hθh
  have hform := (gain_cutoff_monotone_main G hς hA3 θh hθh).1
  -- joint continuity of `H(m,x) = U(c, cutoff m, x)`
  have hH : Continuous (fun z : ℝ × ℝ => G.gain ς c (RegimeGame.cutoff z.1).1 z.2) := by
    simp only [hform]
    exact (continuous_const.mul (hF.comp ((hθc.comp continuous_fst).prodMk continuous_snd))).sub
      continuous_const
  have hsub : ∀ k π, π ∈ G.undominated ς c (k + 1) → π ∈ G.undominated ς c k := fun k π h => h.1
  have hc1 : -1 ≤ c := by linarith
  have hstep := fun k => idsds_step_main G hς hA3 hc1 k
  -- a neighbourhood where `H` keeps its sign
  have hnbhd : ∀ m0 : ℝ, ∀ s : Set ℝ, IsOpen s → G.gain ς c (RegimeGame.cutoff m0).1 m0 ∈ s →
      ∃ δ > 0, ∀ m x, |m - m0| < δ → |x - m0| < δ →
        G.gain ς c (RegimeGame.cutoff m).1 x ∈ s := by
    intro m0 s hs hm0
    set F : ℝ × ℝ → ℝ := fun z => G.gain ς c (RegimeGame.cutoff z.1).1 z.2 with hFdef
    have hm0' : F (m0, m0) ∈ s := hm0
    have : F ⁻¹' s ∈ 𝓝 (m0, m0) :=
      (hH.tendsto (m0, m0)) (hs.mem_nhds hm0')
    rw [Metric.mem_nhds_iff] at this
    obtain ⟨δ, hδ, hball⟩ := this
    refine ⟨δ, hδ, fun m x hm hx => ?_⟩
    have hmem : (m, x) ∈ F ⁻¹' s := hball (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by rwa [Real.dist_eq], by rwa [Real.dist_eq]⟩)
    exact hmem
  constructor
  · intro ℓ0 ℓ hdom hpos π hπ
    set M := {m : ℝ | ∃ k, ∀ π' ∈ G.undominated ς c k, ∀ x < m, π'.1 x = 1} with hM
    have hℓ0 : ℓ0 ∈ M := ⟨1, fun π' hπ' x hx =>
      (idsds_first_round_main G hς hA3 hc π' hπ' x).1 (hdom x hx)⟩
    suffices hall : ∀ x < ℓ, ∃ m ∈ M, x < m by
      intro x hx
      obtain ⟨m, ⟨k, hk⟩, hxm⟩ := hall x hx
      exact hk π (hπ k) x hxm
    intro x0 hx0
    by_contra hne
    push Not at hne
    have hbdd : BddAbove M := ⟨x0, fun m hm => hne m hm⟩
    set ms := sSup M with hms
    have hle : ℓ0 ≤ ms := le_csSup hbdd hℓ0
    have hms0 : ms ≤ x0 := csSup_le ⟨ℓ0, hℓ0⟩ hne
    have hpos' := hpos ms hle (lt_of_le_of_lt hms0 hx0)
    obtain ⟨δ, hδ, hδH⟩ := hnbhd ms (Ioi 0) isOpen_Ioi hpos'
    obtain ⟨m, ⟨k, hk⟩, hmlt⟩ := exists_lt_of_lt_csSup ⟨ℓ0, hℓ0⟩ (show ms - δ < ms by linarith)
    have hmle : m ≤ ms := le_csSup hbdd ⟨k, hk⟩
    have hnew : ms + δ / 2 ∈ M := by
      refine ⟨k + 1, fun π' hπ' x hx => ?_⟩
      by_cases hxm : x < m
      · exact hk π' (hsub k π' hπ') x hxm
      · push Not at hxm
        refine (hstep k).1 m hk π' hπ' x (hδH m x ?_ ?_)
        · rw [abs_lt]; constructor <;> linarith
        · rw [abs_lt]; constructor <;> linarith
    have := le_csSup hbdd hnew
    linarith
  · intro u0 u hdom hneg π hπ
    set N := {m : ℝ | ∃ k, ∀ π' ∈ G.undominated ς c k, ∀ x, m ≤ x → π'.1 x = 0} with hN
    have hu0 : u0 ∈ N := ⟨1, fun π' hπ' x hx =>
      (idsds_first_round_main G hς hA3 hc π' hπ' x).2 (hdom x hx)⟩
    suffices hall : ∀ x, u < x → ∃ m ∈ N, m ≤ x by
      intro x hx
      obtain ⟨m, ⟨k, hk⟩, hxm⟩ := hall x hx
      exact hk π (hπ k) x hxm
    intro x0 hx0
    by_contra hne
    push Not at hne
    have hbdd : BddBelow N := ⟨x0, fun m hm => (hne m hm).le⟩
    set ms := sInf N with hms
    have hle : ms ≤ u0 := csInf_le hbdd hu0
    have hms0 : x0 ≤ ms := le_csInf ⟨u0, hu0⟩ (fun m hm => (hne m hm).le)
    have hneg' := hneg ms (lt_of_lt_of_le hx0 hms0) hle
    obtain ⟨δ, hδ, hδH⟩ := hnbhd ms (Iio 0) isOpen_Iio hneg'
    obtain ⟨m, ⟨k, hk⟩, hmlt⟩ := exists_lt_of_csInf_lt ⟨u0, hu0⟩ (show ms < ms + δ by linarith)
    have hmle : ms ≤ m := csInf_le hbdd ⟨k, hk⟩
    have hnew : ms - δ / 2 ∈ N := by
      refine ⟨k + 1, fun π' hπ' x hx => ?_⟩
      by_cases hxm : m ≤ x
      · exact hk π' (hsub k π' hπ') x hxm
      · push Not at hxm
        refine (hstep k).2 m hk π' hπ' x (hδH m x ?_ ?_)
        · rw [abs_lt]; constructor <;> linarith
        · rw [abs_lt]; constructor <;> linarith
    have := csInf_le hbdd hnew
    linarith

end ReputationExit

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

-- ===== part T2P =====


namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem signal_dominance_small_noise_main (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς → ∀ c ∈ Set.Icc c₁ c₂,
      (∀ x < -1, c / (1 + c) < G.condCdfTheta ς x 0) ∧
      (∀ x, 2 ≤ x → G.condCdfTheta ς x 1 < c / (1 + c)) := by
  have hL := (posterior_concentration_main G hqc hpc hqpos hppos hqb hpb hqi hq1 hpi (-1) 0).1
    (by norm_num)
  have hU := (posterior_concentration_main G hqc hpc hqpos hppos hqb hpb hqi hq1 hpi 2 1).2
    (by norm_num)
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hr2 : c₂ / (1 + c₂) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hr1 : 0 < c₁ / (1 + c₁) := div_pos hc₁ (by linarith)
  have hev : ∀ᶠ ς in 𝓝[>] (0 : ℝ),
      c₂ / (1 + c₂) < G.condCdfTheta ς (-1) 0 ∧ G.condCdfTheta ς 2 1 < c₁ / (1 + c₁) :=
    (hL.eventually (lt_mem_nhds hr2)).and (hU.eventually (gt_mem_nhds hr1))
  obtain ⟨ς0, hς0, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨ς0, hς0, fun ς hς hA3 c hc => ?_⟩
  obtain ⟨h1, h2⟩ := hsub hς
  have hanti : ∀ θ, Antitone (fun x => G.condCdfTheta ς x θ) :=
    hA3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  constructor
  · intro x hx
    have := hanti 0 (show x ≤ -1 from hx.le)
    have hc2 : c / (1 + c) ≤ c₂ / (1 + c₂) := by
      have hc0 : 0 ≤ c := le_trans hc₁.le hc.1
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [hc.2]
    simp only at this
    linarith
  · intro x hx
    have := hanti 1 hx
    have hc1 : c₁ / (1 + c₁) ≤ c / (1 + c) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith [hc.1])]; nlinarith [hc.1]
    simp only at this
    linarith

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

-- ===== part T2S =====


namespace ReputationExit.T2S

open MeasureTheory Set Filter Topology

/-- The critical state solves `θ̂ = Q((x - θ̂)/ς)`. -/
lemma threshold_fixed (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqi : Integrable G.q)
    (x θh : ℝ) (hθh : ∀ θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh) :
    θh = ∫ u in Iic ((x - θh) / ς), G.q u := by
  have hA : ∀ θ, G.attackMass ς (RegimeGame.cutoff x).1 θ = P5.Qc G.q ((x - θ) / ς) :=
    fun θ => P5.attack_cutoff G hς x θ
  have hcont : Continuous (fun θ => P5.Qc G.q ((x - θ) / ς)) :=
    (P5.Qc_cont hqi).comp ((continuous_const.sub continuous_id).div_const ς)
  have h1 : θh ≤ P5.Qc G.q ((x - θh) / ς) := by rw [← hA]; exact (hθh θh).2 le_rfl
  have h2 : P5.Qc G.q ((x - θh) / ς) ≤ θh := by
    have hlim : Tendsto (fun θ => P5.Qc G.q ((x - θ) / ς)) (𝓝[>] θh)
        (𝓝 (P5.Qc G.q ((x - θh) / ς))) := hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun θ : ℝ => θ) (𝓝[>] θh) (𝓝 θh) := tendsto_nhdsWithin_of_tendsto_nhds
      continuous_id.continuousAt.tendsto
    refine le_of_tendsto_of_tendsto hlim hlim2 (eventually_nhdsWithin_of_forall (fun θ hθ => ?_))
    have : ¬ θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ := fun h =>
      absurd ((hθh θ).1 h) (not_le.2 hθ)
    rw [hA] at this; exact (not_le.1 this).le
  unfold P5.Qc at h1 h2
  linarith

end ReputationExit.T2S

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem phi_laplace_main (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    (a b : ℝ) (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς →
      ∀ θh : ℝ → ℝ, (∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k) →
      ∀ c : ℝ, ∀ y ∈ Set.Icc a b,
        |G.gain ς c (RegimeGame.cutoff y).1 y - (1 - (1 + c) * θh y)| ≤ |1 + c| * ε := by
  obtain ⟨ς0, hς0, hlap⟩ := laplacian_uniform_main G hqc hpc hqpos hppos hqb hpb hqi hq1 hpi
    a b hab hε
  refine ⟨ς0, hς0, fun ς hς hA3 θh hθh c y hy => ?_⟩
  have hform := (gain_cutoff_monotone_main G hς.1 hA3 θh hθh).1 c y y
  have hfix := T2S.threshold_fixed G hς.1 hqi y (θh y) (hθh y)
  have h := hlap ς hς y hy (θh y)
  rw [← hfix] at h
  rw [hform]
  have e : (1 + c) * G.condCdfTheta ς y (θh y) - c - (1 - (1 + c) * θh y) =
      (1 + c) * (G.condCdfTheta ς y (θh y) - (1 - θh y)) := by ring
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

end ReputationExit

-- ===== part T2B =====


namespace ReputationExit

open MeasureTheory Set

theorem gainMixed_pure (G : RegimeGame) (ς : ℝ) {C : Set ℝ} (c : C) (π : ℝ → ℝ) (x : ℝ) :
    G.gainMixed ς (PMF.pure c) π x = G.gain ς c π x := by
  unfold RegimeGame.gainMixed
  rw [tsum_eq_single c]
  · simp
  · intro b hb
    simp [PMF.pure_apply, hb]

theorem nash_survives_IDSDS (G : RegimeGame) (ς : ℝ) {C : Set ℝ} (c : C) (π : AttackProfile)
    (hπ : π ∈ G.nash ς (PMF.pure c)) : G.SurvivesIDSDS ς c π := by
  intro k
  induction k with
  | zero => trivial
  | succ k ih =>
    refine ⟨ih, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have := (hπ x).2
      rw [gainMixed_pure] at this
      exact this (h π ih)
    · have := (hπ x).1
      rw [gainMixed_pure] at this
      exact this (h π ih)

end ReputationExit

-- ===== part T2T =====


namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem nash_survival_risk_dominant_main (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    {c : ℝ} (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς →
      ∀ {C : Set ℝ} (cc : C), (cc : ℝ) = c → ∀ π ∈ G.nash ς (PMF.pure cc),
        1 - ∫ θ in Iic (1 / (1 + c) + η), G.p θ ≤ G.survivalProb ς π.1 := by
  have h1c : (0 : ℝ) < 1 + c := by linarith
  obtain ⟨ς1, hς1, hdom⟩ := signal_dominance_small_noise_main G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hc (le_refl c)
  obtain ⟨ς2, hς2, hlap⟩ := phi_laplace_main G hqc hpc hqpos hppos hqb hpb hqi hq1 hpi
    (-1) 2 (by norm_num) (show 0 < η / 2 by linarith)
  refine ⟨min ς1 ς2, lt_min hς1 hς2, fun ς hς hA3 C cc hcc π hπ => ?_⟩
  have hς0 : 0 < ς := hς.1
  have hςa : ς ∈ Ioo (0 : ℝ) ς1 := ⟨hς0, lt_of_lt_of_le hς.2 (min_le_left _ _)⟩
  have hςb : ς ∈ Ioo (0 : ℝ) ς2 := ⟨hς0, lt_of_lt_of_le hς.2 (min_le_right _ _)⟩
  obtain ⟨hdomL, hdomU⟩ := hdom ς hςa hA3 c ⟨le_rfl, le_rfl⟩
  obtain ⟨θh, -, hθh⟩ := P5.cutoff_threshold G hς0 hqpos hqi hq1
  obtain ⟨-, hθc, -, hΦc⟩ := cutoff_gain_continuous_main G hς0 hA3 θh hθh
  have hL := hlap ς hςb hA3 θh hθh c
  rw [abs_of_pos h1c] at hL
  set t0 := 1 / (1 + c) + η / 2 with ht0
  -- `Φ(c,·) < 0` wherever `θ̂ > t0` on `[-1,2]`
  have hneg : ∀ y ∈ Icc (-1 : ℝ) 2, t0 < θh y → G.gain ς c (RegimeGame.cutoff y).1 y < 0 := by
    intro y hy hty
    have := (abs_le.1 (hL y hy)).2
    have e : (1 + c) * t0 = 1 + (1 + c) * (η / 2) := by
      simp only [t0]; field_simp
    have : (1 + c) * t0 < (1 + c) * θh y := mul_lt_mul_of_pos_left hty h1c
    linarith
  -- `θ̂(-1) ≤ t0`
  have hm1 : θh (-1) ≤ t0 := by
    have hge : 0 ≤ G.gain ς c (RegimeGame.cutoff (-1)).1 (-1) := by
      have hlim : Tendsto (fun y => G.gain ς c (RegimeGame.cutoff y).1 y) (𝓝[<] (-1))
          (𝓝 (G.gain ς c (RegimeGame.cutoff (-1)).1 (-1))) :=
        (hΦc c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall (fun y hy => ?_))
      have hb := ((dominance_regions_main G hς0 hA3 (RegimeGame.cutoff y)).2.2 c (by linarith) y).1
      have hd := hdomL y hy
      rw [div_lt_iff₀ h1c] at hd
      linarith
    by_contra hcon
    exact absurd (hneg (-1) ⟨le_rfl, by norm_num⟩ (not_le.1 hcon)) (not_lt.2 hge)
  -- `u = sup {y ∈ [-1,2] | θ̂ y ≤ t0}`
  set S := {y ∈ Icc (-1 : ℝ) 2 | θh y ≤ t0} with hS
  have hSne : S.Nonempty := ⟨-1, ⟨le_rfl, by norm_num⟩, hm1⟩
  have hSbdd : BddAbove S := ⟨2, fun y hy => hy.1.2⟩
  have hScl : IsClosed S := isClosed_Icc.inter (isClosed_le hθc continuous_const)
  set u := sSup S
  have huS : u ∈ S := hScl.csSup_mem hSne hSbdd
  have hneg' : ∀ y, u < y → y ≤ 2 → G.gain ς c (RegimeGame.cutoff y).1 y < 0 := by
    intro y huy hy2
    have hy : y ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [huS.1.1], hy2⟩
    have hyS : y ∉ S := fun h => absurd (le_csSup hSbdd h) (not_le.2 huy)
    have : t0 < θh y := by
      by_contra hcon; exact hyS ⟨hy, not_lt.1 hcon⟩
    exact hneg y hy this
  -- every IDSDS survivor abstains above `u`
  have hsurv : G.SurvivesIDSDS ς c π := by
    have := nash_survives_IDSDS G ς cc π hπ
    rw [hcc] at this; exact this
  have habst := (idsds_sandwich_main G hς0 hA3 hc θh hθh).2 2 u hdomU
    (fun y hy hy2 => hneg' y hy hy2) π hsurv
  -- a slightly larger cutoff with critical state below `1/(1+c) + η`
  have hcont := hθc.continuousAt (x := u)
  have hev : ∀ᶠ y in 𝓝 u, θh y < 1 / (1 + c) + η :=
    hcont.eventually (gt_mem_nhds (by linarith [huS.2] : θh u < 1 / (1 + c) + η))
  obtain ⟨u', hu'1, hu'2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi u ∈ 𝓝[>] u)).exists
  -- `π ≤ cutoff u'`
  have hle : ∀ x, π.1 x ≤ (RegimeGame.cutoff u').1 x := by
    intro x
    by_cases hx : x < u'
    · have : (RegimeGame.cutoff u').1 x = 1 := by simp [RegimeGame.cutoff, Set.indicator, hx]
      rw [this]; exact (π.2.2 x).2
    · have h0 := habst x (lt_of_lt_of_le hu'2 (not_lt.1 hx))
      have : (RegimeGame.cutoff u').1 x = 0 := by simp [RegimeGame.cutoff, Set.indicator, hx]
      rw [h0, this]
  have hAle := T2K.attackMass_mono G hA3 π (RegimeGame.cutoff u') hle
  -- survival comparison
  have hsub : Ioi (1 / (1 + c) + η) ⊆ {θ | G.attackMass ς π.1 θ ≤ θ} := by
    intro θ hθ
    have hθ' : θh u' < θ := lt_trans hu'1 hθ
    have : ¬ θ ≤ G.attackMass ς (RegimeGame.cutoff u').1 θ := fun h =>
      absurd ((hθh u' θ).1 h) (not_le.2 hθ')
    exact le_trans (hAle θ) (not_le.1 this).le
  have h1 : ∫ θ in Ioi (1 / (1 + c) + η), G.p θ ≤ G.survivalProb ς π.1 :=
    setIntegral_mono_set hpi.integrableOn (Eventually.of_forall (fun θ => (hppos θ).le))
      (Eventually.of_forall hsub)
  have h2 := integral_add_compl (measurableSet_Iic : MeasurableSet (Iic (1 / (1 + c) + η))) hpi
  rw [compl_Iic] at h2
  have hp1 : ∫ θ, G.p θ = 1 := hA3.2.2.2.2.2.2.2.2.2.1
  linarith

end ReputationExit

-- ===== part T2U =====


namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem nash_survival_upper_main (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    {cs : ℝ} (hcs : 0 < cs) {η : ℝ} (hη : 0 < η) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς →
      ∀ {C : Set ℝ}, C ⊆ Set.Icc 0 cs → ∀ (γ : PMF C), ∀ π ∈ G.nash ς γ,
        G.survivalProb ς π.1 ≤ ∫ θ in Ici (1 / (1 + cs) - η), G.p θ := by
  have h1c : (0 : ℝ) < 1 + cs := by linarith
  obtain ⟨ς1, hς1, hdom⟩ := signal_dominance_small_noise_main G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hcs (le_refl cs)
  obtain ⟨ς2, hς2, hlap⟩ := phi_laplace_main G hqc hpc hqpos hppos hqb hpb hqi hq1 hpi
    (-1) 2 (by norm_num) (show 0 < η / 2 by linarith)
  refine ⟨min ς1 ς2, lt_min hς1 hς2, fun ς hς hA3 C hC γ π hπ => ?_⟩
  have hς0 : 0 < ς := hς.1
  have hςa : ς ∈ Ioo (0 : ℝ) ς1 := ⟨hς0, lt_of_lt_of_le hς.2 (min_le_left _ _)⟩
  have hςb : ς ∈ Ioo (0 : ℝ) ς2 := ⟨hς0, lt_of_lt_of_le hς.2 (min_le_right _ _)⟩
  obtain ⟨hdomL, hdomU⟩ := hdom ς hςa hA3 cs ⟨le_rfl, le_rfl⟩
  obtain ⟨θh, -, hθh⟩ := P5.cutoff_threshold G hς0 hqpos hqi hq1
  obtain ⟨-, hθc, -, hΦc⟩ := cutoff_gain_continuous_main G hς0 hA3 θh hθh
  have hp0 : ∀ θ, 0 ≤ G.p θ := fun θ => (hppos θ).le
  -- the mean punishment
  set cb := ∑' c : C, (γ c).toReal * (c : ℝ) with hcb
  have hγs : Summable (fun c : C => (γ c).toReal) :=
    ENNReal.summable_toReal (PMF.tsum_coe γ ▸ ENNReal.one_ne_top)
  have hγ1 : ∑' c : C, (γ c).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun c => PMF.apply_ne_top γ c), PMF.tsum_coe]; simp
  have hγc : Summable (fun c : C => (γ c).toReal * c) := by
    refine Summable.of_norm_bounded (g := fun c : C => (γ c).toReal * cs) (hγs.mul_right cs)
      (fun c => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg (hC c.2).1]
    exact mul_le_mul_of_nonneg_left (hC c.2).2 ENNReal.toReal_nonneg
  have hcb0 : 0 ≤ cb := tsum_nonneg (fun c => mul_nonneg ENNReal.toReal_nonneg (hC c.2).1)
  have hcbs : cb ≤ cs := by
    have := hγc.tsum_le_tsum (fun c => mul_le_mul_of_nonneg_left (hC c.2).2
      ENNReal.toReal_nonneg) (hγs.mul_right cs)
    rwa [tsum_mul_right, hγ1, one_mul] at this
  have hnash := (gainMixed_mean_main G hς0 hA3 ⟨cs, fun c hc => by
    rw [abs_of_nonneg (hC hc).1]; exact (hC hc).2⟩ γ).1
  -- Nash conditions at cost `cb`
  have hN : ∀ x, (0 < G.gain ς cb π.1 x → π.1 x = 1) ∧ (G.gain ς cb π.1 x < 0 → π.1 x = 0) := by
    intro x; have := hπ x; rw [hnash] at this; exact this
  set t1 := 1 / (1 + cs) - η with ht1
  have ht1le : t1 ≤ 1 := by
    have : 1 / (1 + cs) ≤ 1 := by rw [div_le_one h1c]; linarith
    linarith
  -- the regime falls below any critical state the profile dominates
  have hfinal : ∀ ℓ : ℝ, t1 ≤ θh ℓ → (∀ x < ℓ, π.1 x = 1) →
      G.survivalProb ς π.1 ≤ ∫ θ in Ici t1, G.p θ := by
    intro ℓ hℓ hatt
    have hle : ∀ x, (RegimeGame.cutoff ℓ).1 x ≤ π.1 x := by
      intro x
      by_cases hx : x < ℓ
      · rw [hatt x hx]; exact ((RegimeGame.cutoff ℓ).2.2 x).2
      · have : (RegimeGame.cutoff ℓ).1 x = 0 := by simp [RegimeGame.cutoff, Set.indicator, hx]
        rw [this]; exact (π.2.2 x).1
    have hAle := T2K.attackMass_mono G hA3 (RegimeGame.cutoff ℓ) π hle
    unfold RegimeGame.survivalProb
    refine setIntegral_mono_set hpi.integrableOn (Eventually.of_forall hp0)
      (Eventually.of_forall (fun θ hθ => ?_))
    by_contra hc
    have hθ' : θ < θh ℓ := lt_of_lt_of_le (not_le.1 hc) hℓ
    have := T2.below_threshold_lt G hς0 hqi hqpos ℓ (θh ℓ) (hθh ℓ) θ hθ'
    have h2 := hAle θ
    have h3 : G.attackMass ς π.1 θ ≤ θ := hθ
    linarith
  rcases eq_or_lt_of_le hcb0 with hcb00 | hcbpos
  · -- zero mean cost: attacking is strictly better everywhere
    have hall : ∀ x, π.1 x = 1 := by
      intro x
      refine (hN x).1 ?_
      have hb := ((dominance_regions_main G hς0 hA3 π).2.2 cb (by linarith) x).1
      have hpos : 0 < G.condCdfTheta ς x 0 := by
        unfold RegimeGame.condCdfTheta
        have hpd := P5.pd_int G hς0 hA3 x
        rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (fun θ =>
          (hA3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x θ).le)) hpd.integrableOn]
        have : Function.support (G.postDensity ς x) = univ := by
          ext θ; simp only [Function.mem_support, mem_univ, iff_true]
          exact (hA3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x θ).ne'
        rw [this, univ_inter, Real.volume_Iic]; simp
      rw [← hcb00] at hb ⊢; linarith
    -- `θh` at some large cutoff is above `t1`; any cutoff works since `π ≡ 1`
    have hθ2 : t1 ≤ θh 2 := by
      have := (abs_le.1 (hlap ς hςb hA3 θh hθh cs 2 ⟨by norm_num, le_rfl⟩)).1
      have hneg : G.gain ς cs (RegimeGame.cutoff 2).1 2 < 0 := by
        have hb := ((dominance_regions_main G hς0 hA3 (RegimeGame.cutoff 2)).2.2 cs
          (by linarith) 2).2
        have hd := hdomU 2 le_rfl
        rw [lt_div_iff₀ h1c] at hd; linarith
      rw [abs_of_pos h1c] at this
      have e : (1 + cs) * (1 / (1 + cs)) = 1 := by field_simp
      by_contra hcon; push Not at hcon
      have : (1 + cs) * θh 2 < (1 + cs) * t1 := mul_lt_mul_of_pos_left hcon h1c
      simp only [t1, mul_sub] at this
      nlinarith
    exact hfinal 2 hθ2 (fun x _ => hall x)
  · -- positive mean cost: IDSDS sandwich from below
    have hsurv : G.SurvivesIDSDS ς cb π := by
      intro k
      induction k with
      | zero => trivial
      | succ k ih =>
        exact ⟨ih, fun x => ⟨fun h => (hN x).2 (h π ih), fun h => (hN x).1 (h π ih)⟩⟩
    have h1cb : (0 : ℝ) < 1 + cb := by linarith
    have hratio : cb / (1 + cb) ≤ cs / (1 + cs) := by
      rw [div_le_div_iff₀ h1cb h1c]; nlinarith
    have hdomL' : ∀ x < -1, cb / (1 + cb) < G.condCdfTheta ς x 0 :=
      fun x hx => lt_of_le_of_lt hratio (hdomL x hx)
    -- positivity of `Φ(cb,·)` where `θ̂ < t1 + η/2`
    have hposΦ : ∀ y ∈ Icc (-1 : ℝ) 2, θh y < 1 / (1 + cs) - η / 2 →
        0 < G.gain ς cb (RegimeGame.cutoff y).1 y := by
      intro y hy hty
      have := (abs_le.1 (hlap ς hςb hA3 θh hθh cb y hy)).1
      rw [abs_of_pos h1cb] at this
      have hcmp : 1 / (1 + cs) ≤ 1 / (1 + cb) := one_div_le_one_div_of_le h1cb (by linarith)
      have : (1 + cb) * (θh y + η / 2) < (1 + cb) * (1 / (1 + cb)) := by
        refine mul_lt_mul_of_pos_left ?_ h1cb; linarith
      have e : (1 + cb) * (1 / (1 + cb)) = 1 := by field_simp
      nlinarith
    -- `θ̂(2) ≥ 1/(1+cs) - η/2` (upper dominance at `cs`)
    have hθ2 : 1 / (1 + cs) - η / 2 ≤ θh 2 := by
      have := (abs_le.1 (hlap ς hςb hA3 θh hθh cs 2 ⟨by norm_num, le_rfl⟩)).1
      have hneg : G.gain ς cs (RegimeGame.cutoff 2).1 2 < 0 := by
        have hb := ((dominance_regions_main G hς0 hA3 (RegimeGame.cutoff 2)).2.2 cs
          (by linarith) 2).2
        have hd := hdomU 2 le_rfl
        rw [lt_div_iff₀ h1c] at hd; linarith
      rw [abs_of_pos h1c] at this
      have e : (1 + cs) * (1 / (1 + cs)) = 1 := by field_simp
      by_contra hcon; push Not at hcon
      have : (1 + cs) * θh 2 < (1 + cs) * (1 / (1 + cs) - η / 2) := mul_lt_mul_of_pos_left hcon h1c
      nlinarith
    -- `ℓ = inf {y ∈ [-1,2] | θ̂ y ≥ 1/(1+cs) - η/2}`
    set S := {y ∈ Icc (-1 : ℝ) 2 | 1 / (1 + cs) - η / 2 ≤ θh y} with hS
    have hSne : S.Nonempty := ⟨2, ⟨by norm_num, le_rfl⟩, hθ2⟩
    have hSbdd : BddBelow S := ⟨-1, fun y hy => hy.1.1⟩
    have hScl : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hθc)
    set ℓ := sInf S
    have hℓS : ℓ ∈ S := hScl.csInf_mem hSne hSbdd
    have hpos' : ∀ y, -1 ≤ y → y < ℓ → 0 < G.gain ς cb (RegimeGame.cutoff y).1 y := by
      intro y hy1 hyℓ
      have hy : y ∈ Icc (-1 : ℝ) 2 := ⟨hy1, by linarith [hℓS.1.2]⟩
      have hyS : y ∉ S := fun h => absurd (csInf_le hSbdd h) (not_le.2 hyℓ)
      have : θh y < 1 / (1 + cs) - η / 2 := by
        by_contra hcon; exact hyS ⟨hy, not_lt.1 hcon⟩
      exact hposΦ y hy this
    have hatt := (idsds_sandwich_main G hς0 hA3 hcbpos θh hθh).1 (-1) ℓ hdomL' hpos' π hsurv
    exact hfinal ℓ (by linarith [hℓS.2]) hatt

end ReputationExit

-- ===== part T2V =====


namespace ReputationExit

open MeasureTheory Set Filter Topology

namespace T2V

/-- The constant attack profile with value `a ∈ {0,1}`. -/
noncomputable def constProfile (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : AttackProfile :=
  ⟨fun _ => a, measurable_const, fun _ => ⟨h0, h1⟩⟩

/-- Existence of an equilibrium at a deterministic cost `c ≥ 0`. -/
lemma exists_eq_pure (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς) {c : ℝ}
    (hc : 0 ≤ c) : ∃ π : AttackProfile, ∀ x,
      (0 < G.gain ς c π.1 x → π.1 x = 1) ∧ (G.gain ς c π.1 x < 0 → π.1 x = 0) := by
  obtain ⟨θh, -, hθh⟩ := P5.cutoff_threshold G hς hA3.2.2.1 hA3.2.2.2.2.2.2.1 hA3.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, hΦc⟩ := cutoff_gain_continuous_main G hς hA3 θh hθh
  have hmono := gain_cutoff_monotone_main G hς hA3 θh hθh
  set Φ := fun y => G.gain ς c (RegimeGame.cutoff y).1 y with hΦ
  have hc1 : (-1 : ℝ) ≤ c := by linarith
  by_cases hz : ∃ y, Φ y = 0
  · obtain ⟨y, hy⟩ := hz
    refine ⟨RegimeGame.cutoff y, fun x => ⟨fun hpos => ?_, fun hneg => ?_⟩⟩
    · -- positive gain forces `x < y`
      have : x < y := by
        by_contra hxy; push Not at hxy
        have := hmono.2.2.2 c hc1 y hxy
        simp only [Φ] at hy; linarith
      simp [RegimeGame.cutoff, Set.indicator, this]
    · have : ¬ x < y := by
        intro hxy
        have := hmono.2.2.2 c hc1 y hxy.le
        simp only [Φ] at hy; linarith
      simp [RegimeGame.cutoff, Set.indicator, this]
  · push Not at hz
    by_cases hsign : ∃ a b, 0 < Φ a ∧ Φ b < 0
    · exfalso
      obtain ⟨a, b, ha, hb⟩ := hsign
      have := intermediate_value_univ b a (hΦc c) ⟨hb.le, ha.le⟩
      obtain ⟨y, hy⟩ := this
      exact hz y hy
    · push Not at hsign
      by_cases hpos : ∃ a, 0 < Φ a
      · -- `Φ > 0` everywhere: everybody attacks
        obtain ⟨a, ha⟩ := hpos
        have hall : ∀ y, 0 < Φ y := fun y => by
          rcases lt_or_gt_of_ne (hz y) with h | h
          · exact absurd h (not_lt.2 (hsign a y ha))
          · exact h
        refine ⟨constProfile 1 zero_le_one le_rfl, fun x => ⟨fun _ => rfl, fun hneg => ?_⟩⟩
        exfalso
        have hle : ∀ z, (RegimeGame.cutoff x).1 z ≤ (constProfile 1 zero_le_one le_rfl).1 z :=
          fun z => ((RegimeGame.cutoff x).2.2 z).2
        have := T2K.gain_mono G hς hA3 hc1 _ _ hle x
        have := hall x
        simp only [Φ] at this
        linarith
      · push Not at hpos
        have hall : ∀ y, Φ y < 0 := fun y => lt_of_le_of_ne (hpos y) (hz y)
        refine ⟨constProfile 0 le_rfl zero_le_one, fun x => ⟨fun hp => ?_, fun _ => rfl⟩⟩
        exfalso
        have hle : ∀ z, (constProfile 0 le_rfl zero_le_one).1 z ≤ (RegimeGame.cutoff x).1 z :=
          fun z => ((RegimeGame.cutoff x).2.2 z).1
        have := T2K.gain_mono G hς hA3 hc1 _ _ hle x
        have := hall x
        simp only [Φ] at this
        linarith

end T2V

theorem regime_nash_nonempty_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς)
    (hA3 : G.Assumption3 ς) {C : Set ℝ} {cs : ℝ} (hC : C ⊆ Set.Icc 0 cs) (γ : PMF C) :
    (G.nash ς γ).Nonempty := by
  set cb := ∑' c : C, (γ c).toReal * (c : ℝ) with hcb
  have hcb0 : 0 ≤ cb := tsum_nonneg (fun c => mul_nonneg ENNReal.toReal_nonneg (hC c.2).1)
  have hnash := (gainMixed_mean_main G hς hA3 ⟨cs, fun c hc => by
    rw [abs_of_nonneg (hC hc).1]; exact (hC hc).2⟩ γ).2
  obtain ⟨π, hπ⟩ := T2V.exists_eq_pure G hς hA3 hcb0
  exact ⟨π, by rw [hnash]; exact hπ⟩

end ReputationExit

-- ===== part L3A =====


namespace ReputationExit.ValueAux

open Filter Topology Finset

lemma pmf_summable {C : Type*} (τ : PMF C) : Summable (fun c => (τ c).toReal) :=
  ENNReal.summable_toReal (by simp [PMF.tsum_coe])

lemma pmf_tsum_toReal {C : Type*} (τ : PMF C) : ∑' c, (τ c).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun c => PMF.apply_ne_top τ c), PMF.tsum_coe]; simp

lemma w_summable {C : Type*} (τ : PMF C) (g : C → ℝ) (K : ℝ) (hg : ∀ c, |g c| ≤ K) :
    Summable (fun c => (τ c).toReal * g c) :=
  Summable.of_norm_bounded ((pmf_summable τ).mul_right K) (fun c => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hg c) ENNReal.toReal_nonneg)

lemma w_const {C : Type*} (τ : PMF C) (k : ℝ) : ∑' c, (τ c).toReal * k = k := by
  rw [(pmf_summable τ).tsum_mul_right, pmf_tsum_toReal, one_mul]

lemma w_mono {C : Type*} (τ : PMF C) (g g' : C → ℝ) (K K' : ℝ) (hg : ∀ c, |g c| ≤ K)
    (hg' : ∀ c, |g' c| ≤ K') (hle : ∀ c, g c ≤ g' c) :
    ∑' c, (τ c).toReal * g c ≤ ∑' c, (τ c).toReal * g' c :=
  Summable.tsum_le_tsum (fun c => mul_le_mul_of_nonneg_left (hle c) ENNReal.toReal_nonneg)
    (w_summable τ g K hg) (w_summable τ g' K' hg')

lemma w_le_const {C : Type*} (τ : PMF C) (g : C → ℝ) (K k : ℝ) (hg : ∀ c, |g c| ≤ K)
    (hle : ∀ c, g c ≤ k) : ∑' c, (τ c).toReal * g c ≤ k := by
  calc _ ≤ ∑' c, (τ c).toReal * k := w_mono τ g (fun _ => k) K |k| hg (fun _ => le_refl _) hle
    _ = k := w_const τ k

lemma const_le_w {C : Type*} (τ : PMF C) (g : C → ℝ) (K k : ℝ) (hg : ∀ c, |g c| ≤ K)
    (hle : ∀ c, k ≤ g c) : k ≤ ∑' c, (τ c).toReal * g c := by
  calc k = ∑' c, (τ c).toReal * k := (w_const τ k).symm
    _ ≤ _ := w_mono τ (fun _ => k) g |k| K (fun _ => le_refl _) hg hle

lemma w_abs_le {C : Type*} (τ : PMF C) (g : C → ℝ) (K : ℝ) (hg : ∀ c, |g c| ≤ K) :
    |∑' c, (τ c).toReal * g c| ≤ K := by
  rw [abs_le]; constructor
  · exact const_le_w τ g K (-K) hg (fun c => (abs_le.mp (hg c)).1)
  · exact w_le_const τ g K K hg (fun c => (abs_le.mp (hg c)).2)

lemma w_add {C : Type*} (τ : PMF C) (g g' : C → ℝ) (K K' : ℝ) (hg : ∀ c, |g c| ≤ K)
    (hg' : ∀ c, |g' c| ≤ K') :
    ∑' c, (τ c).toReal * (g c + g' c) = ∑' c, (τ c).toReal * g c + ∑' c, (τ c).toReal * g' c := by
  simp_rw [mul_add]; exact (w_summable τ g K hg).tsum_add (w_summable τ g' K' hg')

lemma w_pure {C : Type*} (c0 : C) (g : C → ℝ) : ∑' c, ((PMF.pure c0) c).toReal * g c = g c0 := by
  rw [tsum_eq_single c0]
  · simp
  · intro c hc; simp [PMF.pure_apply, hc]

variable {R Y : Type*} [Fintype Y] (E : Env R Y)

/-- Standing bounds on an environment used by the value estimates. -/
structure Bounds (δ q B : ℝ) : Prop where
  hδ : 0 ≤ δ
  hq : 0 ≤ q
  hB : 0 ≤ B
  hss : ∀ r c y, 0 ≤ E.survSig r c y
  hsum : ∀ r c, ∑ y, E.survSig r c y ≤ q
  hpay : ∀ r c, |E.pay r c| ≤ B

lemma depth_succ (δ : ℝ) (τ : E.History → PMF E.C) (σS : E.History → R) (t : ℕ)
    (h : E.History) :
    E.depthValue δ τ σS (t + 1) h = δ * ∑' c, (τ h c).toReal *
      ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS t (h ++ [(y, c)]) := by
  simp only [Env.depthValue, Finset.mul_sum, mul_assoc]

lemma sum_ss_abs {δ q B : ℝ} (hb : Bounds E δ q B) (r : R) (c : E.C) (g : Y → ℝ) (K : ℝ)
    (hK : 0 ≤ K) (hg : ∀ y, |g y| ≤ K) : |∑ y, E.survSig r c y * g y| ≤ q * K := by
  calc |∑ y, E.survSig r c y * g y| ≤ ∑ y, |E.survSig r c y * g y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, E.survSig r c y * K := by
        apply Finset.sum_le_sum; intro y _
        rw [abs_mul, abs_of_nonneg (hb.hss r c y)]
        exact mul_le_mul_of_nonneg_left (hg y) (hb.hss r c y)
    _ = (∑ y, E.survSig r c y) * K := by rw [Finset.sum_mul]
    _ ≤ q * K := mul_le_mul_of_nonneg_right (hb.hsum r c) hK

lemma depth_abs_le {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) : ∀ t h, |E.depthValue δ τ σS t h| ≤ B * (δ * q) ^ t := by
  intro t
  induction t with
  | zero =>
    intro h
    simp only [Env.depthValue, Env.stageValue, pow_zero, mul_one]
    exact w_abs_le (τ h) _ B (fun c => hb.hpay _ c)
  | succ t ih =>
    intro h
    rw [depth_succ, abs_mul, abs_of_nonneg hb.hδ]
    have hK : 0 ≤ B * (δ * q) ^ t := mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _)
    have := w_abs_le (τ h)
      (fun c => ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS t (h ++ [(y, c)]))
      (q * (B * (δ * q) ^ t))
      (fun c => sum_ss_abs E hb (σS h) c (fun y => E.depthValue δ τ σS t (h ++ [(y, c)])) _ hK
        (fun y => ih _))
    calc δ * |_| ≤ δ * (q * (B * (δ * q) ^ t)) := mul_le_mul_of_nonneg_left this hb.hδ
      _ = B * (δ * q) ^ (t + 1) := by ring

/-- Partial sums of the continuation value. -/
noncomputable def psum (δ : ℝ) (τ : E.History → PMF E.C) (σS : E.History → R) (T : ℕ)
    (h : E.History) : ℝ :=
  ∑ t ∈ Finset.range T, E.depthValue δ τ σS t h

lemma psum_abs_le {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) (T : ℕ) (h : E.History) :
    |psum E δ τ σS T h| ≤ ∑ t ∈ Finset.range T, B * (δ * q) ^ t :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => depth_abs_le E hb τ σS t h)

lemma psum_succ {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) (T : ℕ) (h : E.History) :
    psum E δ τ σS (T + 1) h = ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * psum E δ τ σS T (h ++ [(y, c)])) := by
  set M : ℝ := ∑ t ∈ Finset.range T, B * (δ * q) ^ t
  have hM : 0 ≤ M := Finset.sum_nonneg fun t _ =>
    mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _)
  have hpb : ∀ c, |E.pay (σS h) c| ≤ B := fun c => hb.hpay _ c
  have hrest : ∀ c, |δ * ∑ y, E.survSig (σS h) c y * psum E δ τ σS T (h ++ [(y, c)])|
      ≤ δ * (q * M) := fun c => by
    rw [abs_mul, abs_of_nonneg hb.hδ]
    exact mul_le_mul_of_nonneg_left (sum_ss_abs E hb _ c
      (fun y => psum E δ τ σS T (h ++ [(y, c)])) M hM
      (fun y => psum_abs_le E hb τ σS T _)) hb.hδ
  rw [w_add (τ h) _ _ B (δ * (q * M)) hpb hrest]
  unfold psum
  rw [Finset.sum_range_succ']
  simp only [depth_succ]
  rw [add_comm]
  congr 1
  have hsum : ∀ x ∈ Finset.range T, Summable (fun c => (τ h c).toReal *
      ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS x (h ++ [(y, c)])) := fun x _ =>
    w_summable (τ h) _ (q * (B * (δ * q) ^ x)) (fun c => sum_ss_abs E hb (σS h) c
      (fun y => E.depthValue δ τ σS x (h ++ [(y, c)])) _
      (mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _))
      (fun y => depth_abs_le E hb τ σS x _))
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum hsum, ← tsum_mul_left]
  congr 1; funext c
  rw [← Finset.mul_sum]
  have : ∑ y, E.survSig (σS h) c y * ∑ t ∈ range T, E.depthValue δ τ σS t (h ++ [(y, c)]) =
      ∑ x ∈ range T, ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS x (h ++ [(y, c)]) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [this]; ring

lemma bell_abs {δ q B : ℝ} (hb : Bounds E δ q B) (r : R) (W : E.History → ℝ) (h : E.History)
    (K : ℝ) (hK : 0 ≤ K) (hW : ∀ h', |W h'| ≤ K) (c : E.C) :
    |E.pay r c + δ * ∑ y, E.survSig r c y * W (h ++ [(y, c)])| ≤ B + δ * (q * K) := by
  refine (abs_add_le _ _).trans (add_le_add (hb.hpay r c) ?_)
  rw [abs_mul, abs_of_nonneg hb.hδ]
  exact mul_le_mul_of_nonneg_left (sum_ss_abs E hb r c _ K hK (fun y => hW _)) hb.hδ

lemma psum_le_V {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) (V : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K) (hV : ∀ h, |V h| ≤ K)
    (hbell : ∀ h, ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)])) ≤ V h) :
    ∀ T h, psum E δ τ σS T h ≤ V h + K * (δ * q) ^ T := by
  have hdq : 0 ≤ δ * q := mul_nonneg hb.hδ hb.hq
  intro T
  induction T with
  | zero => intro h; simp [psum]; linarith [(abs_le.mp (hV h)).1]
  | succ T ih =>
    intro h
    rw [psum_succ E hb]
    set k := K * (δ * q) ^ T
    have hk : 0 ≤ k := mul_nonneg hK (pow_nonneg hdq _)
    set M : ℝ := ∑ t ∈ Finset.range T, B * (δ * q) ^ t
    have hM : 0 ≤ M := Finset.sum_nonneg fun t _ => mul_nonneg hb.hB (pow_nonneg hdq _)
    have hVk : ∀ h', |V h' + k| ≤ K + k := fun h' =>
      (abs_add_le _ _).trans (add_le_add (hV h') (abs_of_nonneg hk).le)
    have h1 := w_mono (τ h) _ _ (B + δ * (q * M)) (B + δ * (q * (K + k)))
      (bell_abs E hb (σS h) (psum E δ τ σS T) h M hM (fun h' => psum_abs_le E hb τ σS T h'))
      (bell_abs E hb (σS h) (fun h' => V h' + k) h (K + k) (add_nonneg hK hk) hVk)
      (fun c => by
        gcongr with y _
        · exact hb.hδ
        · exact hb.hss _ _ _
        · exact ih _)
    refine h1.trans ?_
    have hsplit : ∀ c, E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * (V (h ++ [(y, c)]) + k)
        = (E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)])) +
          δ * ((∑ y, E.survSig (σS h) c y) * k) := fun c => by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]; ring
    simp_rw [hsplit]
    have hkb : ∀ c, |δ * ((∑ y, E.survSig (σS h) c y) * k)| ≤ δ * (q * k) := fun c => by
      rw [abs_mul, abs_of_nonneg hb.hδ, abs_mul, abs_of_nonneg hk,
        abs_of_nonneg (Finset.sum_nonneg fun y _ => hb.hss _ _ _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb.hsum _ _) hk) hb.hδ
    rw [w_add (τ h) _ _ (B + δ * (q * K)) (δ * (q * k))
      (bell_abs E hb (σS h) V h K hK hV) hkb]
    have h2 := w_le_const (τ h) _ (δ * (q * k)) (δ * (q * k)) hkb
      (fun c => le_trans (le_abs_self _) (hkb c))
    have h3 := hbell h
    have : δ * (q * k) = K * (δ * q) ^ (T + 1) := by simp only [k]; ring
    linarith

lemma V_le_psum {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) (V : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K) (hV : ∀ h, |V h| ≤ K)
    (hbell : ∀ h, V h ≤ ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)]))) :
    ∀ T h, V h - K * (δ * q) ^ T ≤ psum E δ τ σS T h := by
  have hdq : 0 ≤ δ * q := mul_nonneg hb.hδ hb.hq
  intro T
  induction T with
  | zero => intro h; simp [psum]; linarith [(abs_le.mp (hV h)).2]
  | succ T ih =>
    intro h
    rw [psum_succ E hb]
    set k := K * (δ * q) ^ T
    have hk : 0 ≤ k := mul_nonneg hK (pow_nonneg hdq _)
    set M : ℝ := ∑ t ∈ Finset.range T, B * (δ * q) ^ t
    have hM : 0 ≤ M := Finset.sum_nonneg fun t _ => mul_nonneg hb.hB (pow_nonneg hdq _)
    have hVk : ∀ h', |V h' - k| ≤ K + k := fun h' =>
      (abs_sub _ _).trans (add_le_add (hV h') (abs_of_nonneg hk).le)
    have h1 := w_mono (τ h) _ _ (B + δ * (q * (K + k))) (B + δ * (q * M))
      (bell_abs E hb (σS h) (fun h' => V h' - k) h (K + k) (add_nonneg hK hk) hVk)
      (bell_abs E hb (σS h) (psum E δ τ σS T) h M hM (fun h' => psum_abs_le E hb τ σS T h'))
      (fun c => by
        gcongr with y _
        · exact hb.hδ
        · exact hb.hss _ _ _
        · exact ih _)
    refine le_trans ?_ h1
    have hsplit : ∀ c, E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * (V (h ++ [(y, c)]) - k)
        = (E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)])) +
          (-(δ * ((∑ y, E.survSig (σS h) c y) * k))) := fun c => by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]; ring
    simp_rw [hsplit]
    have hkb : ∀ c, |-(δ * ((∑ y, E.survSig (σS h) c y) * k))| ≤ δ * (q * k) := fun c => by
      rw [abs_neg, abs_mul, abs_of_nonneg hb.hδ, abs_mul, abs_of_nonneg hk,
        abs_of_nonneg (Finset.sum_nonneg fun y _ => hb.hss _ _ _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb.hsum _ _) hk) hb.hδ
    rw [w_add (τ h) _ _ (B + δ * (q * K)) (δ * (q * k))
      (bell_abs E hb (σS h) V h K hK hV) hkb]
    have h2 := const_le_w (τ h) _ (δ * (q * k)) (-(δ * (q * k))) hkb
      (fun c => by have := hkb c; rw [abs_le] at this; exact this.1)
    have h3 := hbell h
    have : δ * (q * k) = K * (δ * q) ^ (T + 1) := by simp only [k]; ring
    linarith

lemma depth_summable {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) :
    Summable (fun t => E.depthValue δ τ σS t h) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (mul_nonneg hb.hδ hb.hq) hdq).mul_left B)
    (fun t => by rw [Real.norm_eq_abs]; exact depth_abs_le E hb τ σS t h)

lemma psum_tendsto {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) :
    Tendsto (fun T => psum E δ τ σS T h) atTop (𝓝 (E.contValue δ τ σS h)) :=
  (depth_summable E hb hdq τ σS h).hasSum.tendsto_sum_nat

/-- Verification theorem (upper bound): a bounded supersolution of the Bellman equation bounds
the continuation value. -/
theorem cont_le_V {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (V : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hV : ∀ h, |V h| ≤ K)
    (hbell : ∀ h, ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)])) ≤ V h) (h : E.History) :
    E.contValue δ τ σS h ≤ V h := by
  have hlim : Tendsto (fun T : ℕ => V h + K * (δ * q) ^ T) atTop (𝓝 (V h + K * 0)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg hb.hδ hb.hq) hdq).const_mul K)
  rw [mul_zero, add_zero] at hlim
  exact le_of_tendsto_of_tendsto' (psum_tendsto E hb hdq τ σS h) hlim
    (fun T => psum_le_V E hb τ σS V K hK hV hbell T h)

/-- Verification theorem (lower bound). -/
theorem V_le_cont {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (V : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hV : ∀ h, |V h| ≤ K)
    (hbell : ∀ h, V h ≤ ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)]))) (h : E.History) :
    V h ≤ E.contValue δ τ σS h := by
  have hlim : Tendsto (fun T : ℕ => V h - K * (δ * q) ^ T) atTop (𝓝 (V h - K * 0)) :=
    tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg hb.hδ hb.hq) hdq).const_mul K)
  rw [mul_zero, sub_zero] at hlim
  exact le_of_tendsto_of_tendsto' hlim (psum_tendsto E hb hdq τ σS h)
    (fun T => V_le_psum E hb τ σS V K hK hV hbell T h)

lemma psum_abs_le' {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (T : ℕ) (h : E.History) :
    |psum E δ τ σS T h| ≤ ∑' t : ℕ, B * (δ * q) ^ t := by
  refine (psum_abs_le E hb τ σS T h).trans ?_
  exact Summable.sum_le_tsum _ (fun t _ => mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _))
    ((summable_geometric_of_lt_one (mul_nonneg hb.hδ hb.hq) hdq).mul_left B)

lemma cont_abs_le {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) :
    |E.contValue δ τ σS h| ≤ ∑' t : ℕ, B * (δ * q) ^ t := by
  have hlim := psum_tendsto E hb hdq τ σS h
  have := (continuous_abs.tendsto _).comp hlim
  exact le_of_tendsto' this (fun T => psum_abs_le' E hb hdq τ σS T h)

/-- Bellman decomposition of the continuation value. -/
theorem cont_eq {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) :
    E.contValue δ τ σS h = ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * E.contValue δ τ σS (h ++ [(y, c)])) := by
  set M := ∑' t : ℕ, B * (δ * q) ^ t
  have hM : 0 ≤ M := tsum_nonneg fun t => mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _)
  have h1 : Tendsto (fun T => psum E δ τ σS (T + 1) h) atTop (𝓝 (E.contValue δ τ σS h)) :=
    (psum_tendsto E hb hdq τ σS h).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun T => psum E δ τ σS (T + 1) h) atTop (𝓝 (∑' c, (τ h c).toReal *
      (E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * E.contValue δ τ σS (h ++ [(y, c)])))) := by
    simp_rw [psum_succ E hb]
    apply tendsto_tsum_of_dominated_convergence (bound := fun c => (τ h c).toReal * (B + δ * (q * M)))
      ((pmf_summable (τ h)).mul_right _)
    · intro c
      apply Tendsto.const_mul
      apply Tendsto.const_add
      apply Tendsto.const_mul
      apply tendsto_finsetSum
      intro y _
      exact (psum_tendsto E hb hdq τ σS _).const_mul _
    · apply Eventually.of_forall
      intro T c
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (bell_abs E hb (σS h) (psum E δ τ σS T) h M hM
        (fun h' => psum_abs_le' E hb hdq τ σS T h') c) ENNReal.toReal_nonneg
  exact tendsto_nhds_unique h1 h2



lemma depth_congr_ext (δ : ℝ) (τ τ' : E.History → PMF E.C) (σS : E.History → R) (h : E.History)
    (hτ : ∀ g, τ (h ++ g) = τ' (h ++ g)) :
    ∀ t g, E.depthValue δ τ σS t (h ++ g) = E.depthValue δ τ' σS t (h ++ g) := by
  intro t
  induction t with
  | zero => intro g; simp only [Env.depthValue, Env.stageValue, hτ g]
  | succ t ih =>
    intro g
    simp only [Env.depthValue, hτ g]
    congr 1; congr 1; funext c; congr 1; funext y
    rw [List.append_assoc, ih]

lemma cont_congr_ext (δ : ℝ) (τ τ' : E.History → PMF E.C) (σS : E.History → R) (h : E.History)
    (hτ : ∀ g, τ (h ++ g) = τ' (h ++ g)) :
    E.contValue δ τ σS h = E.contValue δ τ' σS h := by
  unfold Env.contValue
  have := depth_congr_ext E δ τ τ' σS h hτ
  congr 1; funext t; simpa using this t []

/-- Lemma 1: consistency forces the belief `1` after any action other than `cstar`. -/
lemma belief_one (cstar : E.C) (p : ℝ) (hp : 0 < p) (σ : E.Strategy) (μ : E.History → ℝ)
    (hc : E.IsConsistent cstar p σ μ) (h : E.History) (hh : ∃ yc ∈ h, yc.2 ≠ cstar) :
    μ h = 1 := by
  obtain ⟨yc, hyc, hne⟩ := hh
  obtain ⟨τn, hpos, -, hlim⟩ := hc
  have hcom : E.actionLik (Env.committed cstar) h = 0 := by
    obtain ⟨s, hs⟩ := List.mem_iff_get.mp hyc
    unfold Env.actionLik
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    simp only [Env.committed, hs]
    rw [PMF.pure_apply, if_neg hne]
    simp
  have hL : ∀ k, 0 < E.actionLik (τn k) h := by
    intro k
    unfold Env.actionLik
    apply Finset.prod_pos
    intro s _
    exact ENNReal.toReal_pos (hpos k _ _).ne' (PMF.apply_ne_top _ _)
  have hconst : ∀ k, E.actionPosterior p (τn k) cstar h = 1 := by
    intro k
    unfold Env.actionPosterior
    rw [hcom, mul_zero, add_zero]
    exact div_self (mul_pos hp (hL k)).ne'
  have := hlim h
  simp only [hconst] at this
  exact (tendsto_nhds_unique this tendsto_const_nhds)

lemma cont_nonneg {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (hpay : ∀ r c, 0 ≤ E.pay r c) (τ : E.History → PMF E.C) (σS : E.History → R)
    (h : E.History) : 0 ≤ E.contValue δ τ σS h := by
  have := V_le_cont E hb hdq τ σS (fun _ => 0) 0 le_rfl (fun _ => by simp)
    (fun h => by
      simp only [mul_zero, Finset.sum_const_zero, add_zero]
      exact const_le_w (τ h) _ B 0 (fun c => hb.hpay _ c) (fun c => hpay _ c)) h
  simpa using this


lemma depth_shift (δ : ℝ) (τ τ' : E.History → PMF E.C) (σS σS' : E.History → R)
    (h h' : E.History) (hτ : ∀ g, τ (h ++ g) = τ' (h' ++ g))
    (hs : ∀ g, σS (h ++ g) = σS' (h' ++ g)) :
    ∀ t g, E.depthValue δ τ σS t (h ++ g) = E.depthValue δ τ' σS' t (h' ++ g) := by
  intro t
  induction t with
  | zero => intro g; simp only [Env.depthValue, Env.stageValue, hτ g, hs g]
  | succ t ih =>
    intro g
    simp only [Env.depthValue, hτ g, hs g]
    congr 1; congr 1; funext c; congr 1; funext y
    rw [List.append_assoc, List.append_assoc, ih]

lemma cont_shift (δ : ℝ) (τ τ' : E.History → PMF E.C) (σS σS' : E.History → R)
    (h h' : E.History) (hτ : ∀ g, τ (h ++ g) = τ' (h' ++ g))
    (hs : ∀ g, σS (h ++ g) = σS' (h' ++ g)) :
    E.contValue δ τ σS h = E.contValue δ τ' σS' h' := by
  unfold Env.contValue
  have := depth_shift E δ τ τ' σS σS' h h' hτ hs
  congr 1; funext t; simpa using this t []


end ReputationExit.ValueAux

-- ===== part RV =====


namespace ReputationExit.RV

open Filter Topology ReputationExit.ValueAux

noncomputable section

variable {R : Type*} (E : Env R Unit) (cs : E.C)

/-! ## Small helpers -/

def eps (n : ℕ) : ℝ := 1 / 2 * (1 / ((n : ℝ) + 1))

lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
lemma eps_le (n : ℕ) : eps n ≤ 1 / 2 := by
  unfold eps
  have : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  linarith
lemma eps_tendsto : Tendsto eps atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at this; exact this

lemma clip_eq (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) : clip01 β = β := by
  unfold clip01; rw [min_eq_right h1, max_eq_right h0]

lemma coin_true' (β : ℝ) : (coin β true) = ENNReal.ofReal (clip01 β) := rfl
lemma coin_false' (β : ℝ) : (coin β false) = ENNReal.ofReal (1 - clip01 β) := rfl

lemma mixTwo_left' {C : Set ℝ} (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (c d : C) (hcd : c ≠ d) :
    mixTwo β c d c = ENNReal.ofReal β := by
  unfold mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [hcd, coin_true', coin_false', clip_eq β h0 h1]

lemma mixTwo_right' {C : Set ℝ} (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (c d : C) (hcd : c ≠ d) :
    mixTwo β c d d = ENNReal.ofReal (1 - β) := by
  unfold mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [hcd.symm, coin_true', coin_false', clip_eq β h0 h1]

/-! ## Revealed histories -/

/-- A history is revealed if it contains an action other than `cs`. -/
def Rev (h : E.History) : Prop := ∃ x ∈ h, x.2 ≠ cs

variable {E cs}

lemma rev_append (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (h : E.History)
    (c : E.C) : Rev E cs (h ++ [((), c)]) ↔ Rev E cs h ∨ c = E.zero := by
  unfold Rev
  constructor
  · rintro ⟨x, hx, hne⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact Or.inl ⟨x, hx, hne⟩
    · rw [List.mem_singleton] at hx; subst hx
      right; rcases hC c with h' | h'
      · exact h'
      · exact absurd h' hne
  · rintro (⟨x, hx, hne⟩ | rfl)
    · exact ⟨x, List.mem_append_left _ hx, hne⟩
    · exact ⟨((), E.zero), by simp, hz⟩

lemma not_rev_nil : ¬ Rev E cs [] := by simp [Rev]

lemma get_cs {h : E.History} (hh : ¬ Rev E cs h) (s : Fin h.length) : (h.get s).2 = cs := by
  by_contra hne; exact hh ⟨h.get s, List.get_mem _ _, hne⟩

/-! ## Trembles -/

variable (E cs)

/-- The tremble: `0` with probability `1 - ε_n`, `cs` with probability `ε_n`. -/
def tr (n : ℕ) : E.History → PMF E.C := fun _ => mixTwo (1 - eps n) E.zero cs

variable {E cs}

lemma b0 (n : ℕ) : 0 ≤ 1 - eps n := by linarith [eps_le n]
lemma b1 (n : ℕ) : 1 - eps n ≤ 1 := by linarith [eps_pos n]

lemma tr_val (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n : ℕ) (h : E.History)
    (c : E.C) : (tr E cs n h c).toReal = if c = E.zero then 1 - eps n else eps n := by
  unfold tr
  rcases hC c with rfl | rfl
  · rw [mixTwo_left' _ (b0 n) (b1 n) _ _ hz, ENNReal.toReal_ofReal (b0 n), if_pos rfl]
  · rw [mixTwo_right' _ (b0 n) (b1 n) _ _ hz, ENNReal.toReal_ofReal (by linarith [b1 n]),
      if_neg (Ne.symm hz)]
    ring

lemma tr_pos (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n : ℕ) (h : E.History)
    (c : E.C) : 0 < tr E cs n h c := by
  have : 0 < (tr E cs n h c).toReal := by
    rw [tr_val hz hC]; split_ifs <;> linarith [eps_pos n, eps_le n]
  exact (ENNReal.toReal_pos_iff.mp this).1

lemma tr_le_one (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n : ℕ)
    (h : E.History) (c : E.C) : (tr E cs n h c).toReal ≤ 1 := by
  rw [tr_val hz hC]; split_ifs <;> linarith [eps_pos n, eps_le n]

lemma lik_pos (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n : ℕ)
    (h : E.History) : 0 < E.actionLik (tr E cs n) h := by
  unfold Env.actionLik
  exact Finset.prod_pos fun s _ =>
    ENNReal.toReal_pos (tr_pos hz hC n _ _).ne' (PMF.apply_ne_top _ _)

lemma lik_committed_rev {h : E.History} (hr : Rev E cs h) :
    E.actionLik (Env.committed cs) h = 0 := by
  obtain ⟨x, hx, hne⟩ := hr
  obtain ⟨s, hs⟩ := List.mem_iff_get.mp hx
  unfold Env.actionLik
  apply Finset.prod_eq_zero (Finset.mem_univ s)
  simp only [Env.committed, hs]
  rw [PMF.pure_apply, if_neg hne]; simp

lemma lik_committed_clean {h : E.History} (hr : ¬ Rev E cs h) :
    E.actionLik (Env.committed cs) h = 1 := by
  unfold Env.actionLik
  apply Finset.prod_eq_one
  intro s _
  have := get_cs hr s
  simp only [List.get_eq_getElem] at this
  simp [Env.committed, this]

lemma lik_tr_small (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n : ℕ)
    {h : E.History} (hr : ¬ Rev E cs h) (hne : h ≠ []) :
    E.actionLik (tr E cs n) h ≤ eps n := by
  have hpos : 0 < h.length := List.length_pos_iff.mpr hne
  unfold Env.actionLik
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hpos⟩ : Fin h.length))]
  have hf : (tr E cs n (h.take (⟨0, hpos⟩ : Fin h.length)) (h.get ⟨0, hpos⟩).2).toReal
      = eps n := by
    rw [tr_val hz hC, get_cs hr, if_neg (Ne.symm hz)]
  rw [hf]
  have hrest : ∏ s ∈ Finset.univ.erase (⟨0, hpos⟩ : Fin h.length),
      (tr E cs n (h.take s) (h.get s).2).toReal ≤ 1 :=
    Finset.prod_le_one (fun s _ => ENNReal.toReal_nonneg) (fun s _ => tr_le_one hz hC n _ _)
  nlinarith [eps_pos n]

lemma lik_pure_zero_clean (hz : E.zero ≠ cs) {h : E.History} (hr : ¬ Rev E cs h)
    (hne : h ≠ []) : E.actionLik (fun _ => PMF.pure E.zero) h = 0 := by
  have hpos : 0 < h.length := List.length_pos_iff.mpr hne
  unfold Env.actionLik
  apply Finset.prod_eq_zero (Finset.mem_univ ⟨0, hpos⟩)
  simp only [get_cs hr]
  rw [PMF.pure_apply, if_neg (Ne.symm hz)]; simp

/-! ## Beliefs -/

variable (E cs)

open Classical in
/-- Beliefs of the revealing profile: `1` after a revealing action, `p` at the root, `0` after
a nonempty record of `cs`. -/
def mu (p : ℝ) (h : E.History) : ℝ := if Rev E cs h then 1 else if h = [] then p else 0

variable {E cs}

lemma histProb_eq (hsig : ∀ r c y, E.sig r c y = 1) (τ : E.History → PMF E.C)
    (σS : E.History → R) (h : E.History) : E.histProb τ σS h = E.actionLik τ h := by
  unfold Env.histProb Env.stepProb Env.actionLik; simp [hsig]

lemma consistent (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (σ : E.Strategy) (hσ : ∀ g, σ.long g = PMF.pure E.zero) :
    E.IsConsistent cs p σ (mu E cs p) := by
  refine ⟨tr E cs, fun n g c => tr_pos hz hC n g c, fun g c => ?_, fun g => ?_⟩
  · rw [hσ]
    simp_rw [tr_val hz hC]
    by_cases hc : c = E.zero
    · simp only [hc, if_true, PMF.pure_apply, ENNReal.toReal_one]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub eps_tendsto
    · simp only [hc, if_false, PMF.pure_apply, ENNReal.toReal_zero]
      exact eps_tendsto
  · by_cases hr : Rev E cs g
    · have : ∀ n, E.actionPosterior p (tr E cs n) cs g = 1 := fun n => by
        unfold Env.actionPosterior
        rw [lik_committed_rev hr, mul_zero, add_zero]
        exact div_self (mul_pos hp.1 (lik_pos hz hC n g)).ne'
      simp only [this, mu, hr, if_true]; exact tendsto_const_nhds
    · have hpost : ∀ n, E.actionPosterior p (tr E cs n) cs g =
          p * E.actionLik (tr E cs n) g / (p * E.actionLik (tr E cs n) g + (1 - p)) := fun n => by
        unfold Env.actionPosterior; rw [lik_committed_clean hr, mul_one]
      simp only [hpost]
      by_cases hne : g = []
      · subst hne
        simp only [mu, hr, if_false, if_true]
        simp [Env.actionLik]
      · simp only [mu, hr, hne, if_false]
        have h1p : 0 < 1 - p := by linarith [hp.2]
        apply squeeze_zero (fun n => ?_) (fun n => ?_)
          ((eps_tendsto.const_mul (p / (1 - p))).trans (by simp))
        · have := lik_pos hz hC n g; have := hp.1; positivity
        · have h1 := lik_pos hz hC n g
          have h2 := lik_tr_small hz hC n hr hne
          rw [div_le_iff₀ (by have := hp.1; positivity)]
          have : p * E.actionLik (tr E cs n) g ≤ p * eps n :=
            mul_le_mul_of_nonneg_left h2 hp.1.le
          have h3 : 0 ≤ p / (1 - p) * eps n * (p * E.actionLik (tr E cs n) g) := by
            have := hp.1; have := eps_pos n; positivity
          have h4 : p / (1 - p) * eps n * (1 - p) = p * eps n := by field_simp
          nlinarith

lemma bayes_ok (hz : E.zero ≠ cs) (hsig : ∀ r c y, E.sig r c y = 1) {p : ℝ}
    (σ : E.Strategy) (hσ : ∀ g, σ.long g = PMF.pure E.zero) (g : E.History)
    (hpos : 0 < E.uncondProb p σ cs g) : mu E cs p g = E.bayes p σ cs g := by
  unfold Env.bayes
  unfold Env.uncondProb at hpos ⊢
  simp only [histProb_eq hsig] at hpos ⊢
  have hl : σ.long = fun _ => PMF.pure E.zero := funext hσ
  by_cases hr : Rev E cs g
  · rw [lik_committed_rev hr] at hpos ⊢
    simp only [mul_zero, add_zero] at hpos ⊢
    rw [div_self hpos.ne']; simp [mu, hr]
  · rw [lik_committed_clean hr]
    by_cases hne : g = []
    · subst hne; simp [mu, hr, Env.actionLik]
    · rw [hl, lik_pure_zero_clean hz hr hne]; simp [mu, hr, hne]

/-! ## Verification of the long-run player's optimality -/

lemma verify (hss : ∀ r c y, E.survSig r c y = E.surv r c) {q B : ℝ} (hb : Bounds E 1 q B)
    (hdq : (1 : ℝ) * q < 1) (σ : E.Strategy) (V : E.History → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hV : ∀ g, |V g| ≤ M)
    (hle : ∀ g c, E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)]) ≤ V g)
    (hch : ∀ g, ∃ c, σ.long g = PMF.pure c ∧
      V g ≤ E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)])) :
    (∀ g τ, E.contValue 1 τ σ.short g ≤ E.contValue 1 σ.long σ.short g) ∧
      (∀ g, E.contValue 1 σ.long σ.short g = V g) := by
  have hX : ∀ g c, E.pay (σ.short g) c + 1 * ∑ y, E.survSig (σ.short g) c y * V (g ++ [(y, c)]) =
      E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)]) := fun g c => by
    simp [hss]
  have hup : ∀ τ g, E.contValue 1 τ σ.short g ≤ V g := fun τ g =>
    cont_le_V E hb hdq τ σ.short V M hM hV
      (fun g => w_le_const (τ g) _ _ (V g) (bell_abs E hb _ V g _ hM hV)
        (fun c => by rw [hX]; exact hle g c)) g
  have hlo : ∀ g, V g ≤ E.contValue 1 σ.long σ.short g := fun g =>
    V_le_cont E hb hdq σ.long σ.short V M hM hV
      (fun g => by
        obtain ⟨c, hc, hv⟩ := hch g
        rw [hc, w_pure, hX]; exact hv) g
  exact ⟨fun g τ => (hup τ g).trans (hlo g), fun g => le_antisymm (hup _ g) (hlo g)⟩

/-! ## The revealing Markov perfect equilibrium -/

variable (E cs)

open Classical in
/-- The revealing profile: the rational type always plays `0`; short-run play depends only on
the belief. -/
def revStrat (p : ℝ) (r1 rp r0 : R) : E.Strategy where
  long _ := PMF.pure E.zero
  short h := if mu E cs p h = 1 then r1 else if mu E cs p h = p then rp else r0

variable {E cs}

theorem reveal_mpe (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs)
    (hsig : ∀ r c y, E.sig r c y = 1) (hss : ∀ r c y, E.survSig r c y = E.surv r c)
    {q B : ℝ} (hb : Bounds E 1 q B) (hdq : (1 : ℝ) * q < 1)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (r1 rp r0 : R)
    (h1 : r1 ∈ E.resp (mixBelief 1 (PMF.pure E.zero) cs))
    (hpr : rp ∈ E.resp (mixBelief p (PMF.pure E.zero) cs))
    (h0 : r0 ∈ E.resp (mixBelief 0 (PMF.pure E.zero) cs))
    (V1 Vr V0 : ℝ)
    (hV1 : V1 = E.pay r1 E.zero + E.surv r1 E.zero * V1)
    (hV1c : E.pay r1 cs + E.surv r1 cs * V1 ≤ V1)
    (hVr : Vr = E.pay rp E.zero + E.surv rp E.zero * V1)
    (hVrc : E.pay rp cs + E.surv rp cs * V0 ≤ Vr)
    (hV0 : V0 = E.pay r0 E.zero + E.surv r0 E.zero * V1)
    (hV0c : E.pay r0 cs + E.surv r0 cs * V0 ≤ V0) :
    E.IsMarkovPerfect cs 1 p (revStrat E cs p r1 rp r0) (mu E cs p) ∧
      E.eqPayoff 1 (revStrat E cs p r1 rp r0) = Vr := by
  classical
  set σ := revStrat E cs p r1 rp r0 with hσdef
  have hp1 : p ≠ 1 := ne_of_lt hp.2
  have hp0 : (0 : ℝ) ≠ p := ne_of_lt hp.1
  -- the three classes of histories
  have hshort : ∀ g, σ.short g = if Rev E cs g then r1 else if g = [] then rp else r0 := by
    intro g
    show (if mu E cs p g = 1 then r1 else if mu E cs p g = p then rp else r0) = _
    by_cases hr : Rev E cs g
    · have : mu E cs p g = 1 := by simp [mu, hr]
      rw [this, if_pos rfl, if_pos hr]
    · by_cases hne : g = []
      · have : mu E cs p g = p := by subst hne; simp [mu, not_rev_nil]
        rw [this, if_neg hp1, if_pos rfl, if_neg hr, if_pos hne]
      · have : mu E cs p g = 0 := by simp [mu, hr, hne]
        rw [this, if_neg zero_ne_one, if_neg hp0, if_neg hr, if_neg hne]
  let V : E.History → ℝ := fun g => if Rev E cs g then V1 else if g = [] then Vr else V0
  have hVz : ∀ g, V (g ++ [((), E.zero)]) = V1 := fun g => by
    simp only [V, (rev_append hz hC g E.zero).2 (Or.inr rfl), if_true]
  have hVc : ∀ g, V (g ++ [((), cs)]) = if Rev E cs g then V1 else V0 := fun g => by
    have hiff := rev_append hz hC g cs
    by_cases hr : Rev E cs g
    · simp only [V, hiff.2 (Or.inl hr), hr, if_true]
    · have : ¬ Rev E cs (g ++ [((), cs)]) := fun h => by
        rcases hiff.1 h with h | h
        · exact hr h
        · exact hz h.symm
      simp only [V, this, hr, if_false, List.append_eq_nil_iff, List.cons_ne_nil, and_false]
  have hM : 0 ≤ |V1| + |Vr| + |V0| := by positivity
  have hVb : ∀ g, |V g| ≤ |V1| + |Vr| + |V0| := fun g => by
    simp only [V]; split_ifs <;> linarith [abs_nonneg V1, abs_nonneg Vr, abs_nonneg V0]
  have hle : ∀ g c, E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)]) ≤ V g := by
    intro g c
    rw [hshort g]
    rcases hC c with hc | hc <;> rw [hc]
    · rw [hVz]
      by_cases hr : Rev E cs g
      · simp only [V, hr, if_true]; linarith
      · by_cases hne : g = []
        · subst hne; simp only [V, not_rev_nil, if_false, if_true]; linarith
        · simp only [V, hr, hne, if_false]; linarith
    · rw [hVc]
      by_cases hr : Rev E cs g
      · simp only [V, hr, if_true]; linarith
      · by_cases hne : g = []
        · subst hne; simp only [V, not_rev_nil, if_false, if_true]; linarith
        · simp only [V, hr, hne, if_false]; linarith
  have hch : ∀ g, ∃ c, σ.long g = PMF.pure c ∧
      V g ≤ E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)]) := by
    intro g
    refine ⟨E.zero, rfl, ?_⟩
    rw [hshort g, hVz]
    by_cases hr : Rev E cs g
    · simp only [V, hr, if_true]; linarith
    · by_cases hne : g = []
      · subst hne; simp only [V, not_rev_nil, if_false, if_true]; linarith
      · simp only [V, hr, hne, if_false]; linarith
  obtain ⟨hopt, hval⟩ := verify hss hb hdq σ V _ hM hVb hle hch
  have hmu : ∀ g, mu E cs p g ∈ Set.Icc (0 : ℝ) 1 := fun g => by
    unfold mu; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨hp.1.le, hp.2.le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hresp : ∀ g, σ.short g ∈ E.resp (mixBelief (mu E cs p g) (σ.long g) cs) := by
    intro g
    have hl : σ.long g = PMF.pure E.zero := rfl
    rw [hl, hshort g]
    by_cases hr : Rev E cs g
    · simp only [mu, hr, if_true]; exact h1
    · by_cases hne : g = []
      · subst hne; simp only [mu, not_rev_nil, if_false, if_true]; exact hpr
      · simp only [mu, hr, hne, if_false]; exact h0
  refine ⟨⟨⟨hmu, hopt, hresp, fun g hg => bayes_ok hz hsig σ (fun _ => rfl) g hg,
    consistent hz hC hp σ (fun _ => rfl)⟩, fun g g' hgg => ⟨rfl, ?_⟩⟩, ?_⟩
  · simp only [σ, revStrat, hgg]
  · unfold Env.eqPayoff; rw [hval]; simp [V, not_rev_nil]

end

end ReputationExit.RV

-- ===== part T2F =====


namespace ReputationExit.T2F

open MeasureTheory Set Filter Topology

noncomputable section

variable {R Y : Type*} [Fintype Y] (E : Env R Y)

lemma tsum_pmf_bound (γ : PMF E.C) (g : E.C → ℝ) {K : ℝ} (hg : ∀ c, |g c| ≤ K) :
    Summable (fun c => (γ c).toReal * g c) ∧ |∑' c, (γ c).toReal * g c| ≤ K := by
  have hγ : Summable (fun c => (γ c).toReal) := ENNReal.summable_toReal (PMF.tsum_coe γ ▸ ENNReal.one_ne_top)
  have hγ1 : ∑' c, (γ c).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun c => PMF.apply_ne_top γ c), PMF.tsum_coe]; simp
  have hs : Summable (fun c => (γ c).toReal * g c) := by
    refine Summable.of_norm_bounded (g := fun c => (γ c).toReal * K) (hγ.mul_right K) (fun c => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hg c) ENNReal.toReal_nonneg
  refine ⟨hs, ?_⟩
  rw [abs_le]
  constructor
  · have h1 : ∀ c, (γ c).toReal * (-K) ≤ (γ c).toReal * g c := fun c =>
      mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hg c)) ENNReal.toReal_nonneg
    have : ∑' c, (γ c).toReal * (-K) ≤ ∑' c, (γ c).toReal * g c :=
      (hγ.mul_right (-K)).tsum_le_tsum h1 hs
    rw [tsum_mul_right, hγ1] at this; linarith
  · have : ∑' c, (γ c).toReal * g c ≤ ∑' c, (γ c).toReal * K :=
      hs.tsum_le_tsum (fun c => mul_le_mul_of_nonneg_left (le_of_abs_le (hg c))
        ENNReal.toReal_nonneg) (hγ.mul_right _)
    rw [tsum_mul_right, hγ1] at this; linarith

lemma depth_bound {δ s B : ℝ} (S : Set R) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hsurv : ∀ r ∈ S, ∀ c y, 0 ≤ E.survSig r c y) (hsum : ∀ r ∈ S, ∀ c, ∑ y, E.survSig r c y ≤ s)
    (hpay : ∀ r ∈ S, ∀ c, |E.pay r c| ≤ s * B) (τ : E.History → PMF E.C) (σS : E.History → R)
    (hσ : ∀ h, σS h ∈ S) :
    ∀ t h, |E.depthValue δ τ σS t h| ≤ s ^ t * (s * B) := by
  intro t
  induction t with
  | zero =>
    intro h
    simp only [Env.depthValue, Env.stageValue, pow_zero, one_mul]
    exact (tsum_pmf_bound E (τ h) _ (fun c => hpay (σS h) (hσ h) c)).2
  | succ t ih =>
    intro h
    simp only [Env.depthValue]
    have hin : ∀ c : E.C, |∑ y, E.survSig (σS h) c y *
        E.depthValue δ τ σS t (h ++ [(y, c)])| ≤ s ^ (t + 1) * (s * B) := by
      intro c
      calc |∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS t (h ++ [(y, c)])|
          ≤ ∑ y, |E.survSig (σS h) c y * E.depthValue δ τ σS t (h ++ [(y, c)])| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y, E.survSig (σS h) c y * (s ^ t * (s * B)) := by
            refine Finset.sum_le_sum (fun y _ => ?_)
            rw [abs_mul, abs_of_nonneg (hsurv _ (hσ h) _ _)]
            exact mul_le_mul_of_nonneg_left (ih _) (hsurv _ (hσ h) _ _)
        _ = (∑ y, E.survSig (σS h) c y) * (s ^ t * (s * B)) := by rw [Finset.sum_mul]
        _ ≤ s * (s ^ t * (s * B)) := by
            refine mul_le_mul_of_nonneg_right (hsum _ (hσ h) _) ?_
            exact le_trans (abs_nonneg _) (ih [])
        _ = s ^ (t + 1) * (s * B) := by ring
    have hrw : (fun c : E.C => ∑ y, ((τ h c).toReal * E.survSig (σS h) c y *
        E.depthValue δ τ σS t (h ++ [(y, c)]))) = fun c => (τ h c).toReal *
        ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS t (h ++ [(y, c)]) := by
      funext c; rw [Finset.mul_sum]; congr 1; funext y; ring
    rw [hrw, abs_mul, abs_of_nonneg hδ0]
    have := (tsum_pmf_bound E (τ h) _ hin).2
    calc δ * |∑' c, (τ h c).toReal *
          ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS t (h ++ [(y, c)])|
        ≤ 1 * (s ^ (t + 1) * (s * B)) :=
          mul_le_mul hδ1 this (abs_nonneg _) zero_le_one
      _ = s ^ (t + 1) * (s * B) := one_mul _

end

end ReputationExit.T2F

namespace ReputationExit

open Set

theorem payoff_bound_low_survival_main {R Y : Type*} [Fintype Y] (E : Env R Y) {δ s B : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hs0 : 0 ≤ s) (hs1 : s < 1) (hB : 0 ≤ B)
    (hsurv : ∀ γ, ∀ r ∈ E.resp γ, ∀ c y, 0 ≤ E.survSig r c y)
    (hsum : ∀ γ, ∀ r ∈ E.resp γ, ∀ c, ∑ y, E.survSig r c y ≤ s)
    (hpay : ∀ γ, ∀ r ∈ E.resp γ, ∀ c, |E.pay r c| ≤ s * B) :
    (∀ (τ : E.History → PMF E.C) (σS : E.History → R), (∀ h, ∃ γ, σS h ∈ E.resp γ) →
        ∀ h : E.History, |E.contValue δ τ σS h| ≤ s * B / (1 - s)) ∧
    ∀ (cstar : E.C) (p : ℝ),
      E.upperSeq cstar δ p ≤ s * B / (1 - s) ∧ E.lowerSeq cstar δ p ≤ s * B / (1 - s) ∧
      E.upperMarkov cstar δ p ≤ s * B / (1 - s) ∧ E.lowerMarkov cstar δ p ≤ s * B / (1 - s) := by
  have hbd0 : 0 ≤ s * B / (1 - s) := div_nonneg (mul_nonneg hs0 hB) (by linarith)
  have hgeo : HasSum (fun t : ℕ => s ^ t * (s * B)) (s * B / (1 - s)) := by
    have := (hasSum_geometric_of_lt_one hs0 hs1).mul_right (s * B)
    have e : s * B / (1 - s) = (1 - s)⁻¹ * (s * B) := by rw [div_eq_mul_inv, mul_comm]
    rw [e]; exact this
  set S : Set R := {r | ∃ γ, r ∈ E.resp γ}
  have key : ∀ (τ : E.History → PMF E.C) (σS : E.History → R), (∀ h, ∃ γ, σS h ∈ E.resp γ) →
      ∀ h : E.History, |E.contValue δ τ σS h| ≤ s * B / (1 - s) := by
    intro τ σS hσ h
    have hb := T2F.depth_bound E S hδ0 hδ1 (fun r ⟨γ, hr⟩ => hsurv γ r hr)
      (fun r ⟨γ, hr⟩ => hsum γ r hr) (fun r ⟨γ, hr⟩ => hpay γ r hr) τ σS hσ
    unfold Env.contValue
    have hsm : Summable (fun t => E.depthValue δ τ σS t h) :=
      Summable.of_norm_bounded hgeo.summable (fun t => by rw [Real.norm_eq_abs]; exact hb t h)
    rw [abs_le]
    constructor
    · have := hgeo.summable.neg.tsum_le_tsum (f := fun t => -(s ^ t * (s * B)))
        (fun t => neg_le_of_abs_le (hb t h)) hsm
      rw [tsum_neg, hgeo.tsum_eq] at this; linarith
    · have := hsm.tsum_le_tsum (fun t => le_of_abs_le (hb t h)) hgeo.summable
      rwa [hgeo.tsum_eq] at this
  refine ⟨key, fun cstar p => ?_⟩
  have hmem : ∀ x ∈ E.seqPayoffs cstar δ p, |x| ≤ s * B / (1 - s) := by
    rintro x ⟨σ, μ, hσ, rfl⟩; exact key _ _ (fun h => ⟨_, hσ.2.2.1 h⟩) _
  have hmemM : ∀ x ∈ E.markovPayoffs cstar δ p, |x| ≤ s * B / (1 - s) := by
    rintro x ⟨σ, μ, hσ, rfl⟩; exact key _ _ (fun h => ⟨_, hσ.1.2.2.1 h⟩) _
  have hsup : ∀ S : Set ℝ, (∀ x ∈ S, |x| ≤ s * B / (1 - s)) → sSup S ≤ s * B / (1 - s) :=
    fun S hS => Real.sSup_le (fun x hx => le_of_abs_le (hS x hx)) hbd0
  have hinf : ∀ S : Set ℝ, (∀ x ∈ S, |x| ≤ s * B / (1 - s)) → sInf S ≤ s * B / (1 - s) := by
    intro S hS
    rcases S.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · rw [he, Real.sInf_empty]; exact hbd0
    · exact (csInf_le ⟨-(s * B / (1 - s)), fun y hy => neg_le_of_abs_le (hS y hy)⟩ hx).trans
        (le_of_abs_le (hS x hx))
  exact ⟨hsup _ hmem, hinf _ hmem, hsup _ hmemM, hinf _ hmemM⟩

end ReputationExit

-- ===== part T2W =====


namespace ReputationExit

open MeasureTheory Set Filter Topology

namespace T2W

lemma cstarZero_sub (G : RegimeGame) : G.cstarZero ⊆ Icc 0 G.cmax := by
  rintro c ⟨ςn, cn, -, hcn, hlim⟩
  refine isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun k => ?_)
  obtain ⟨d, -, hd⟩ := hcn k
  rw [← hd]; exact d.2

lemma surv_nonneg (G : RegimeGame) (ς : ℝ) (π : AttackProfile) (hp0 : ∀ θ, 0 ≤ G.p θ) :
    0 ≤ G.survivalProb ς π.1 :=
  integral_nonneg (fun θ => hp0 θ)

lemma surv_le_q0 (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (π : AttackProfile) : G.survivalProb ς π.1 ≤ ∫ θ in Ici 0, G.p θ := by
  have hpi : Integrable G.p := hA3.2.2.2.2.2.2.2.2.1
  unfold RegimeGame.survivalProb
  refine setIntegral_mono_set hpi.integrableOn
    (Eventually.of_forall (fun θ => (hA3.2.2.2.1 θ).le)) (Eventually.of_forall (fun θ hθ => ?_))
  show θ ∈ Ici 0
  by_contra h
  have := (dominance_regions_main G hς hA3 π).1 θ (not_le.1 h)
  exact absurd (show G.attackMass ς π.1 θ ≤ θ from hθ) (not_le.2 this)

lemma q0_lt_one (G : RegimeGame) (hppos : ∀ x, 0 < G.p x) (hpi : Integrable G.p)
    (hp1 : ∫ x, G.p x = 1) : ∫ θ in Ici 0, G.p θ < 1 := by
  have h := integral_add_compl (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ))) hpi
  rw [compl_Iio] at h
  have hpos : 0 < ∫ θ in Iio 0, G.p θ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall (fun θ => (hppos θ).le)) hpi.integrableOn]
    have : Function.support G.p = univ := by
      ext θ; simp [(hppos θ).ne']
    rw [this, univ_inter, Real.volume_Iio]; simp
  linarith

end T2W

theorem theorem_2_part2_main (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ) :
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        ∀ p0 ∈ Set.Ioo (0 : ℝ) 1,
          (mu < 1 / (1 + cstar) →
            (E.seqPayoffs cs 1 p0).Nonempty ∧ (E.markovPayoffs cs 1 p0).Nonempty ∧
            max (E.lowerSeq cs 1 p0) (E.upperMarkov cs 1 p0) < η) := by
  intro η hη
  classical
  by_cases hmain : 0 < cstar ∧ cstar ≤ cmax ∧ mu < 1 / (1 + cstar)
  swap
  · refine ⟨1, one_pos, fun τ => τ, fun τ hτ => hτ.1,
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id, ?_⟩
    intro τ _ ς G _ _ _ _ _ hcz E cs p0 _ hlt
    exfalso; apply hmain
    have := T2W.cstarZero_sub G hcz
    exact ⟨lt_of_le_of_ne this.1 (Ne.symm hcstar), this.2, hlt⟩
  obtain ⟨hcs0, hcsm, hgap⟩ := hmain
  set gap := 1 / (1 + cstar) - mu with hgapdef
  have hgap0 : 0 < gap := by simp only [gap]; linarith
  have hκs : 0 < kappa cstar := by
    have := hκ.2.1 ⟨le_rfl, hcmax.le⟩ ⟨hcs0.le, hcsm⟩ hcs0
    rwa [hκ.2.2.1] at this
  set κs := kappa cstar with hκsdef
  set B := 1 + |1 - κs| with hBdef
  have hB1 : 1 ≤ B := by simp only [B]; linarith [abs_nonneg (1 - κs)]
  set s0 := min (1 / 2) (min (κs / (1 + κs)) (η / (4 * B))) with hs0def
  have hs0pos : 0 < s0 := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hs0h : s0 ≤ 1 / 2 := min_le_left _ _
  have hs0k : s0 ≤ κs / (1 + κs) := (min_le_right _ _).trans (min_le_left _ _)
  have hs0e : s0 ≤ η / (4 * B) := (min_le_right _ _).trans (min_le_right _ _)
  have hs0k' : s0 * (1 + κs) ≤ κs := by rwa [le_div_iff₀ (by linarith)] at hs0k
  set τbar := s0 * (gap / 2) ^ 2 with hτbar
  let Gt : ℝ → RegimeGame := fun τ => ⟨cmax, hcmax, kappa, mu, P τ, q⟩
  have hex : ∀ τ : ℝ, ∃ ς0 > 0, ((Continuous q ∧ Continuous (P τ) ∧ (∀ x, 0 < q x) ∧
      (∀ x, 0 < P τ x) ∧ BddAbove (Set.range q) ∧ BddAbove (Set.range (P τ)) ∧
      Integrable q ∧ ∫ x, q x = 1 ∧ Integrable (P τ)) →
      ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, (Gt τ).Assumption3 ς →
      ∀ {C : Set ℝ}, C ⊆ Set.Icc 0 cstar → ∀ (γ : PMF C), ∀ π ∈ (Gt τ).nash ς γ,
        (Gt τ).survivalProb ς π.1 ≤ ∫ θ in Ici (1 / (1 + cstar) - gap / 2), (Gt τ).p θ) := by
    intro τ
    by_cases h : Continuous q ∧ Continuous (P τ) ∧ (∀ x, 0 < q x) ∧
      (∀ x, 0 < P τ x) ∧ BddAbove (Set.range q) ∧ BddAbove (Set.range (P τ)) ∧
      Integrable q ∧ ∫ x, q x = 1 ∧ Integrable (P τ)
    · obtain ⟨ς0, h0, h1⟩ := nash_survival_upper_main (Gt τ) h.1 h.2.1 h.2.2.1 h.2.2.2.1
        h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2 hcs0
        (half_pos hgap0)
      exact ⟨ς0, h0, fun _ => h1⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose ς0 hς0pos hς0spec using hex
  refine ⟨τbar, by positivity, fun τ => min (ς0 τ) τ, fun τ hτ => lt_min (hς0pos τ) hτ.1, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_ (Eventually.of_forall
        (fun τ => min_le_right _ _))
    exact eventually_nhdsWithin_of_forall (fun τ hτ => le_min (hς0pos τ).le (le_of_lt hτ))
  intro τ hτ ς G hA3 hvar hV hς0 hςb hcz E cs p0 hp0 hlt
  have hGt : G = Gt τ := rfl
  have hReg := (⟨hA3.1, hA3.2.1, hA3.2.2.1, hA3.2.2.2.1, hA3.2.2.2.2.1, hA3.2.2.2.2.2.1,
    hA3.2.2.2.2.2.2.1, hA3.2.2.2.2.2.2.2.1, hA3.2.2.2.2.2.2.2.2.1⟩ : Continuous q ∧
      Continuous (P τ) ∧ (∀ x, 0 < q x) ∧
      (∀ x, 0 < P τ x) ∧ BddAbove (Set.range q) ∧ BddAbove (Set.range (P τ)) ∧
      Integrable q ∧ ∫ x, q x = 1 ∧ Integrable (P τ))
  have hsurvb : ∀ {C : Set ℝ}, C ⊆ Set.Icc 0 cstar → ∀ (γ : PMF C), ∀ π ∈ G.nash ς γ,
      G.survivalProb ς π.1 ≤ ∫ θ in Ici (1 / (1 + cstar) - gap / 2), G.p θ :=
    fun {C} hC γ π hπ => hς0spec τ hReg ς ⟨hς0, lt_of_lt_of_le hςb (min_le_left _ _)⟩ hA3 hC γ π hπ
  have hp0' : ∀ θ, 0 ≤ G.p θ := fun θ => (hA3.2.2.2.1 θ).le
  have hpi : Integrable G.p := hA3.2.2.2.2.2.2.2.2.1
  -- the tail bound
  have htail : ∫ θ in Ici (1 / (1 + cstar) - gap / 2), G.p θ < s0 := by
    have := T2.tail_le G hpi hp0' hvar (half_pos hgap0) (Ici (1 / (1 + cstar) - gap / 2))
      measurableSet_Ici (fun θ hθ => by
        have : mu + gap / 2 ≤ θ := by simp only [mem_Ici] at hθ; simp only [gap] at hθ ⊢; linarith
        rw [abs_of_nonneg (by linarith)]; show gap / 2 ≤ θ - mu; linarith)
    have hV' : G.variance = τ := hV
    rw [hV'] at this
    have : τ / (gap / 2) ^ 2 < s0 := by
      rw [div_lt_iff₀ (by positivity)]; exact hτ.2
    linarith
  -- environment facts
  have hCsub : ({0, cstar} : Set ℝ) ⊆ Icc 0 cstar := by
    intro c hc
    rcases hc with rfl | hc
    · exact ⟨le_rfl, hcs0.le⟩
    · rw [mem_singleton_iff] at hc; subst hc; exact ⟨hcs0.le, le_rfl⟩
  have hz : E.zero ≠ cs := fun h => hcstar (congrArg Subtype.val h).symm
  have hC : ∀ c : E.C, c = E.zero ∨ c = cs := by
    intro c
    rcases c.2 with h | h
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h
  have hpayE : ∀ r c, E.pay r c = G.survivalProb ς r.1 * (1 - kappa c) := fun _ _ => rfl
  have hsurvE : ∀ r c, E.surv r c = G.survivalProb ς r.1 := fun _ _ => rfl
  have hk0 : kappa (E.zero : ℝ) = 0 := hκ.2.2.1
  have hkc : kappa (cs : ℝ) = κs := rfl
  have hkB : ∀ c : E.C, |1 - kappa c| ≤ B := by
    intro c
    rcases hC c with h | h <;> rw [h]
    · rw [hk0]; simp only [B]; norm_num
    · rw [hkc]; simp only [B]; linarith
  have hq0 := T2W.q0_lt_one G hA3.2.2.2.1 hpi hA3.2.2.2.2.2.2.2.2.2.1
  have hbds : ValueAux.Bounds E 1 (∫ θ in Ici 0, G.p θ) B := {
    hδ := zero_le_one
    hq := setIntegral_nonneg measurableSet_Ici (fun θ _ => hp0' θ)
    hB := by linarith
    hss := fun r c y => T2W.surv_nonneg G ς r hp0'
    hsum := fun r c => by
      simp only [Fintype.univ_unit, Finset.sum_singleton]
      exact T2W.surv_le_q0 G hς0 hA3 r
    hpay := fun r c => by
      rw [hpayE, abs_mul, abs_of_nonneg (T2W.surv_nonneg G ς r hp0')]
      have h1 := T2W.surv_le_q0 G hς0 hA3 r
      have h2 := hkB c
      have h3 := T2W.surv_nonneg G ς r hp0'
      calc G.survivalProb ς r.1 * |1 - kappa c| ≤ 1 * B :=
            mul_le_mul (by linarith) h2 (abs_nonneg _) zero_le_one
        _ = B := one_mul B }
  have hdq : (1 : ℝ) * (∫ θ in Ici 0, G.p θ) < 1 := by rw [one_mul]; exact hq0
  -- survival of every Nash reply is below `s0`
  have hsmall : ∀ (γ : PMF E.C), ∀ r ∈ E.resp γ, G.survivalProb ς r.1 < s0 := by
    intro γ r hr
    exact lt_of_le_of_lt (hsurvb hCsub γ r hr) htail
  -- three Nash replies
  obtain ⟨r1, hr1⟩ := regime_nash_nonempty_main G hς0 hA3 hCsub
    (mixBelief 1 (PMF.pure E.zero) cs)
  obtain ⟨rp, hrp⟩ := regime_nash_nonempty_main G hς0 hA3 hCsub
    (mixBelief p0 (PMF.pure E.zero) cs)
  obtain ⟨r0, hr0⟩ := regime_nash_nonempty_main G hς0 hA3 hCsub
    (mixBelief 0 (PMF.pure E.zero) cs)
  set f1 := G.survivalProb ς r1.1
  set fp := G.survivalProb ς rp.1
  set f0 := G.survivalProb ς r0.1
  have hf1 : f1 < s0 := hsmall _ r1 hr1
  have hf0 : f0 < s0 := hsmall _ r0 hr0
  have hf1n : 0 ≤ f1 := T2W.surv_nonneg G ς r1 hp0'
  have hfpn : 0 ≤ fp := T2W.surv_nonneg G ς rp hp0'
  have hf0n : 0 ≤ f0 := T2W.surv_nonneg G ς r0 hp0'
  have h1f1 : 0 < 1 - f1 := by linarith
  set V1 := f1 / (1 - f1) with hV1def
  have hV1n : 0 ≤ V1 := div_nonneg hf1n h1f1.le
  have hV1e : (1 + V1) * (1 - f1) = 1 := by simp only [V1]; field_simp; ring
  have hV1f : V1 = f1 + f1 * V1 := by
    have : V1 * (1 - f1) = f1 := by simp only [V1]; field_simp
    linarith
  set V0 := f0 * (1 + V1) with hV0def
  set Vr := fp * (1 + V1) with hVrdef
  have hκ1 : s0 * (1 + V1) ≤ κs := by
    have : s0 ≤ κs * (1 - f1) := by
      have := mul_le_mul_of_nonneg_left hf1.le hκs.le
      have e : κs * (1 - f1) = κs - κs * f1 := by ring
      linarith
    calc s0 * (1 + V1) ≤ κs * (1 - f1) * (1 + V1) :=
          mul_le_mul_of_nonneg_right this (by linarith)
      _ = κs := by rw [mul_assoc, mul_comm (1 - f1), hV1e, mul_one]
  have hV0le : V0 ≤ κs := le_trans (mul_le_mul_of_nonneg_right hf0.le (by linarith)) hκ1
  obtain ⟨hmpe, hpay⟩ := RV.reveal_mpe hz hC (fun _ _ _ => rfl) (fun _ _ _ => rfl) hbds hdq hp0
    r1 rp r0 hr1 hrp hr0 V1 Vr V0
    (by rw [hpayE, hsurvE, hk0]; linarith)
    (by
      rw [hpayE, hsurvE, hkc]
      have := mul_nonneg hf1n hκs.le
      have e : f1 * (1 - κs) = f1 - f1 * κs := by ring
      linarith)
    (by rw [hpayE, hsurvE, hk0]; simp only [Vr]; ring)
    (by
      rw [hpayE, hsurvE, hkc]
      have h := mul_le_mul_of_nonneg_left (show 1 - κs + V0 ≤ 1 + V1 by linarith) hfpn
      have e : fp * (1 - κs + V0) = fp * (1 - κs) + fp * V0 := by ring
      simp only [Vr]; linarith)
    (by rw [hpayE, hsurvE, hk0]; simp only [V0]; ring)
    (by
      rw [hpayE, hsurvE, hkc]
      have hk : f0 ≤ κs := by have := mul_nonneg hs0pos.le hκs.le; linarith
      have : f0 * (1 - κs) ≤ (1 - f0) * V0 := by
        have e : (1 - f0) * (1 + V1) = (1 - f0) + (1 - f0) * V1 := by ring
        have h2 := mul_nonneg (show (0 : ℝ) ≤ 1 - f0 by linarith) hV1n
        have : 1 - κs ≤ (1 - f0) * (1 + V1) := by linarith
        calc f0 * (1 - κs) ≤ f0 * ((1 - f0) * (1 + V1)) := mul_le_mul_of_nonneg_left this hf0n
          _ = (1 - f0) * V0 := by simp only [V0]; ring
      linarith)
  refine ⟨⟨_, _, _, hmpe.1, rfl⟩, ⟨_, _, _, hmpe, rfl⟩, ?_⟩
  -- the payoff bound
  have hbnd := (payoff_bound_low_survival_main E (δ := 1) (s := s0) (B := B) zero_le_one le_rfl
    hs0pos.le (by linarith) (by linarith)
    (fun γ r _ c y => T2W.surv_nonneg G ς r hp0')
    (fun γ r hr c => by
      simp only [Fintype.univ_unit, Finset.sum_singleton]
      exact (hsmall γ r hr).le)
    (fun γ r hr c => by
      rw [hpayE, abs_mul, abs_of_nonneg (T2W.surv_nonneg G ς r hp0')]
      exact mul_le_mul (hsmall γ r hr).le (hkB c) (abs_nonneg _) hs0pos.le)).2 cs p0
  have hfin : s0 * B / (1 - s0) < η := by
    rw [div_lt_iff₀ (by linarith)]
    have h1 : s0 * (4 * B) ≤ η := (le_div_iff₀ (by positivity)).1 hs0e
    have h2 := mul_nonneg hη.le (show (0 : ℝ) ≤ 1 / 2 - s0 by linarith)
    have e : η * (1 / 2 - s0) = η * (1 - s0) - η / 2 := by ring
    linarith
  exact max_lt (lt_of_le_of_lt hbnd.2.1 hfin) (lt_of_le_of_lt hbnd.2.2.1 hfin)

end ReputationExit

-- ===== part T3A =====


namespace ReputationExit.T3A

open MeasureTheory Set Filter Topology

noncomputable section

variable {G : RegimeGame}

lemma attackMass_mem' (hR : T2O.Reg G) {ς : ℝ} (π : AttackProfile) (θ : ℝ) :
    G.attackMass ς π.1 θ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hqc, -, hqpos, -, -, -, hqi, hq1, -⟩ := hR
  unfold RegimeGame.attackMass
  have hm : AEStronglyMeasurable (fun e => π.1 (θ + ς * e)) volume :=
    (π.2.1.comp (measurable_const.add (measurable_id.const_mul ς))).aestronglyMeasurable
  have hint : Integrable (fun e => π.1 (θ + ς * e) * G.q e) :=
    hqi.bdd_mul (c := 1) hm (Eventually.of_forall (fun e => by
      have := π.2.2 (θ + ς * e)
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2))
  constructor
  · exact integral_nonneg (fun e => mul_nonneg (π.2.2 _).1 (hqpos e).le)
  · calc (∫ e, π.1 (θ + ς * e) * G.q e) ≤ ∫ e, G.q e :=
          integral_mono hint hqi (fun e => by
            have := π.2.2 (θ + ς * e)
            exact mul_le_of_le_one_left (hqpos e).le this.2)
      _ = 1 := hq1

lemma pw_pos' (hR : T2O.Reg G) (ς x : ℝ) : 0 < ∫ t, G.postWeight ς x t := by
  have hint := T2O.pw_int hR (ς := ς) x
  obtain ⟨hqc, hpc, hqpos, hppos, -⟩ := hR
  rw [integral_pos_iff_support_of_nonneg (f := G.postWeight ς x)
    (fun t => (mul_pos (hppos t) (hqpos _)).le) hint]
  have : Function.support (G.postWeight ς x) = univ := by
    ext t; simp only [Function.mem_support, mem_univ, iff_true]
    exact (mul_pos (hppos t) (hqpos _)).ne'
  rw [this, Measure.measure_univ_pos]; exact NeZero.ne _

/-- With no punishment, attacking is strictly better at every signal. -/
lemma gain_zero_pos (hR : T2O.Reg G) (ς : ℝ) (π : AttackProfile) (x : ℝ) :
    0 < G.gain ς 0 π.1 x := by
  have hqm : Measurable G.q := hR.1.measurable
  have hZ := pw_pos' hR ς x
  have hpd : Integrable (G.postDensity ς x) := (T2O.pw_int hR x).div_const _
  have hpdpos : ∀ θ, 0 < G.postDensity ς x θ := fun θ =>
    div_pos (mul_pos (hR.2.2.2.1 θ) (hR.2.2.1 _)) hZ
  have hS := T2G.fail_meas G (ς := ς) π hqm
  unfold RegimeGame.gain
  have e : (fun θ => ((1 + (0 : ℝ)) * ({θ' | θ' < G.attackMass ς π.1 θ'}.indicator
      (fun _ => (1 : ℝ)) θ) - 0) * G.postDensity ς x θ) =
      {θ' | θ' < G.attackMass ς π.1 θ'}.indicator (G.postDensity ς x) := by
    funext θ; by_cases h : θ ∈ {θ' | θ' < G.attackMass ς π.1 θ'} <;> simp [h]
  rw [e]
  rw [integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (fun θ => indicator_nonneg (fun t _ => (hpdpos t).le) θ))
    (hpd.indicator hS)]
  have hsub : Iio (0 : ℝ) ⊆ Function.support
      ({θ' | θ' < G.attackMass ς π.1 θ'}.indicator (G.postDensity ς x)) := by
    intro θ hθ
    have hA := (attackMass_mem' hR (ς := ς) π θ).1
    have hmem : θ ∈ {θ' | θ' < G.attackMass ς π.1 θ'} := by
      show θ < _; exact lt_of_lt_of_le hθ hA
    simp only [Function.mem_support, indicator_of_mem hmem]
    exact (hpdpos θ).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Iio]; simp

/-- The profile `π ≡ 1`. -/
def one : AttackProfile := ⟨fun _ => 1, measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩

lemma nash_zero_iff (hR : T2O.Reg G) (ς : ℝ) {C : Set ℝ} (z : C) (hz : (z : ℝ) = 0)
    (π : AttackProfile) : π ∈ G.nash ς (PMF.pure z) ↔ ∀ x, π.1 x = 1 := by
  constructor
  · intro hπ x
    have := (hπ x).1
    rw [gainMixed_pure, hz] at this
    exact this (gain_zero_pos hR ς π x)
  · intro h x
    refine ⟨fun _ => h x, fun hneg => ?_⟩
    rw [gainMixed_pure, hz] at hneg
    exact absurd hneg (not_lt.2 (gain_zero_pos hR ς π x).le)

lemma one_mem_nash (hR : T2O.Reg G) (ς : ℝ) {C : Set ℝ} (z : C) (hz : (z : ℝ) = 0) :
    one ∈ G.nash ς (PMF.pure z) := (nash_zero_iff hR ς z hz one).2 (fun _ => rfl)

lemma surv_all_attack (hR : T2O.Reg G) (ς : ℝ) (π : AttackProfile) (h : ∀ x, π.1 x = 1) :
    G.survivalProb ς π.1 = ∫ θ in Ici 1, G.p θ := by
  have hA : ∀ θ, G.attackMass ς π.1 θ = 1 := fun θ => by
    unfold RegimeGame.attackMass; simp only [h, one_mul]; exact hR.2.2.2.2.2.2.2.1
  unfold RegimeGame.survivalProb
  have : {θ | G.attackMass ς π.1 θ ≤ θ} = Ici 1 := by ext θ; simp [hA]
  rw [this]

lemma surv_ge (hR : T2O.Reg G) (ς : ℝ) (π : AttackProfile) :
    ∫ θ in Ici 1, G.p θ ≤ G.survivalProb ς π.1 := by
  unfold RegimeGame.survivalProb
  refine setIntegral_mono_set hR.2.2.2.2.2.2.2.2.integrableOn
    (Eventually.of_forall (fun θ => (hR.2.2.2.1 θ).le)) (Eventually.of_forall (fun θ hθ => ?_))
  show G.attackMass ς π.1 θ ≤ θ
  exact (attackMass_mem' hR π θ).2.trans hθ

lemma surv_le (hR : T2O.Reg G) (ς : ℝ) (π : AttackProfile) :
    G.survivalProb ς π.1 ≤ ∫ θ in Ici 0, G.p θ := by
  unfold RegimeGame.survivalProb
  refine setIntegral_mono_set hR.2.2.2.2.2.2.2.2.integrableOn
    (Eventually.of_forall (fun θ => (hR.2.2.2.1 θ).le)) (Eventually.of_forall (fun θ hθ => ?_))
  show (0 : ℝ) ≤ θ
  exact (attackMass_mem' hR π θ).1.trans hθ

lemma F1_pos (hR : T2O.Reg G) : 0 < ∫ θ in Ici 1, G.p θ := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (fun θ => (hR.2.2.2.1 θ).le)) hR.2.2.2.2.2.2.2.2.integrableOn]
  have : Function.support G.p = univ := by ext θ; simp [(hR.2.2.2.1 θ).ne']
  rw [this, univ_inter, Real.volume_Ici]; simp

lemma surv_nonneg' (hR : T2O.Reg G) (ς : ℝ) (π : AttackProfile) : 0 ≤ G.survivalProb ς π.1 :=
  integral_nonneg (fun θ => (hR.2.2.2.1 θ).le)

/-- **`κ(c*) < 1` for every `c* ∈ c*(0)`**: a lower Stackelberg action must beat the value of
static Nash play at `0`, which is positive. -/
theorem kappa_lt_one (hR : T2O.Reg G) (hp1 : ∫ x, G.p x = 1)
    (hκc : ContinuousOn G.kappa (Icc 0 G.cmax)) (hk0 : G.kappa 0 = 0) {c : ℝ}
    (hc : c ∈ G.cstarZero) : G.kappa c < 1 := by
  have hcI := T2W.cstarZero_sub G hc
  obtain ⟨ςn, cn, hςn, hcn, hlim⟩ := hc
  set F1 := ∫ θ in Ici 1, G.p θ
  set q0 := ∫ θ in Ici 0, G.p θ
  have hF1 : 0 < F1 := F1_pos hR
  have hq0 : q0 < 1 := T2W.q0_lt_one G hR.2.2.2.1 hR.2.2.2.2.2.2.2.2 hp1
  have hF1q : F1 ≤ q0 := setIntegral_mono_set hR.2.2.2.2.2.2.2.2.integrableOn
    (Eventually.of_forall (fun θ => (hR.2.2.2.1 θ).le))
    (Eventually.of_forall (fun θ (hθ : (1 : ℝ) ≤ θ) => (show (0 : ℝ) ≤ θ by linarith)))
  have hq0p : 0 < q0 := lt_of_lt_of_le hF1 hF1q
  set L0 := F1 / (1 - F1)
  have hL0 : 0 < L0 := div_pos hF1 (by linarith)
  set m := L0 * (1 - q0) / q0
  have hm : 0 < m := div_pos (mul_pos hL0 (by linarith)) hq0p
  have hev : ∀ᶠ n in atTop, G.kappa (cn n) ≤ 1 - m := by
    filter_upwards [hςn.eventually self_mem_nhdsWithin] with n hn
    set ς := ςn n with hςdef
    set E := G.fullEnv ς with hEdef
    obtain ⟨d, hd, hdv⟩ := hcn n
    have hzval : ((E.zero : E.C) : ℝ) = 0 := rfl
    -- the value of static Nash play at `0`
    have hlow0 : E.lowerResp 1 E.zero = L0 := by
      unfold Env.lowerResp
      have : ((fun r => E.repeatedValue 1 r E.zero) '' E.resp (PMF.pure E.zero)) = {L0} := by
        ext v
        simp only [mem_image, mem_singleton_iff]
        constructor
        · rintro ⟨r, hr, rfl⟩
          have h1 := (nash_zero_iff hR ς E.zero hzval r).1 hr
          unfold Env.repeatedValue
          show G.survivalProb ς r.1 * (1 - G.kappa 0) / (1 - 1 * G.survivalProb ς r.1) = L0
          rw [surv_all_attack hR ς r h1, hk0]; simp only [sub_zero, mul_one, one_mul]; rfl
        · intro hv
          refine ⟨one, one_mem_nash hR ς E.zero hzval, ?_⟩
          unfold Env.repeatedValue
          show G.survivalProb ς one.1 * (1 - G.kappa 0) / (1 - 1 * G.survivalProb ς one.1) = v
          rw [surv_all_attack hR ς one (fun _ => rfl), hk0, hv]
          simp only [sub_zero, mul_one, one_mul]; rfl
      rw [this, csInf_singleton]
    have hle := hd E.zero
    rw [hlow0] at hle
    -- the value at `d`
    set S := (fun r => E.repeatedValue 1 r d) '' E.resp (PMF.pure d)
    have hne : S.Nonempty := by
      by_contra hS
      rw [not_nonempty_iff_eq_empty] at hS
      have hle' : L0 ≤ sInf S := hle
      rw [hS, Real.sInf_empty] at hle'
      linarith
    obtain ⟨v, ⟨r, hr, rfl⟩⟩ := hne
    have hrv : E.repeatedValue 1 r d = G.survivalProb ς r.1 * (1 - G.kappa d) /
        (1 - G.survivalProb ς r.1) := by
      show G.survivalProb ς r.1 * (1 - G.kappa d) / (1 - 1 * G.survivalProb ς r.1) = _
      rw [one_mul]
    have hf0 := surv_nonneg' hR ς r
    have hf1 := surv_le hR ς r
    have hbdd : BddBelow S := by
      refine ⟨-(|1 - G.kappa d| * (q0 / (1 - q0))), ?_⟩
      rintro v ⟨r', -, rfl⟩
      have h0 := surv_nonneg' hR ς r'
      have h1 := surv_le hR ς r'
      have hden : 0 < 1 - G.survivalProb ς r'.1 := by linarith
      unfold Env.repeatedValue
      show -(|1 - G.kappa d| * (q0 / (1 - q0))) ≤
        G.survivalProb ς r'.1 * (1 - G.kappa d) / (1 - 1 * G.survivalProb ς r'.1)
      rw [one_mul]
      have hfr : G.survivalProb ς r'.1 / (1 - G.survivalProb ς r'.1) ≤ q0 / (1 - q0) := by
        rw [div_le_div_iff₀ hden (by linarith)]; nlinarith
      have hfr0 : 0 ≤ G.survivalProb ς r'.1 / (1 - G.survivalProb ς r'.1) := div_nonneg h0 hden.le
      have : G.survivalProb ς r'.1 * (1 - G.kappa d) / (1 - G.survivalProb ς r'.1) =
          (1 - G.kappa d) * (G.survivalProb ς r'.1 / (1 - G.survivalProb ς r'.1)) := by ring
      rw [this]
      have ha := neg_abs_le (1 - G.kappa d)
      have hb := le_abs_self (1 - G.kappa d)
      nlinarith [abs_nonneg (1 - G.kappa d)]
    have hmemS : E.repeatedValue 1 r d ∈ S := ⟨r, hr, rfl⟩
    have hle2 : L0 ≤ E.repeatedValue 1 r d := by
      have hle' : L0 ≤ sInf S := hle
      exact hle'.trans (csInf_le hbdd hmemS)
    rw [hrv] at hle2
    have hden : 0 < 1 - G.survivalProb ς r.1 := by linarith
    have hpos1 : 0 < 1 - G.kappa d := by
      by_contra hcon; push Not at hcon
      have : G.survivalProb ς r.1 * (1 - G.kappa d) / (1 - G.survivalProb ς r.1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hf0 hcon) hden.le
      linarith
    have hfr : G.survivalProb ς r.1 / (1 - G.survivalProb ς r.1) ≤ q0 / (1 - q0) := by
      rw [div_le_div_iff₀ hden (by linarith)]; nlinarith
    have : L0 ≤ (1 - G.kappa d) * (q0 / (1 - q0)) := by
      calc L0 ≤ _ := hle2
        _ = (1 - G.kappa d) * (G.survivalProb ς r.1 / (1 - G.survivalProb ς r.1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hfr hpos1.le
    rw [← hdv]
    have hm' : m ≤ 1 - G.kappa d := by
      simp only [m]
      rw [div_le_iff₀ hq0p]
      have hne1 : 1 - q0 ≠ 0 := by linarith
      have e : (1 - G.kappa d) * (q0 / (1 - q0)) * (1 - q0) = (1 - G.kappa d) * q0 := by
        field_simp
      nlinarith
    linarith
  have hmem : ∀ᶠ n in atTop, cn n ∈ Icc 0 G.cmax := by
    filter_upwards [hςn.eventually self_mem_nhdsWithin] with n hn
    obtain ⟨d, -, hdv⟩ := hcn n
    rw [← hdv]; exact d.2
  have hlimκ : Tendsto (fun n => G.kappa (cn n)) atTop (𝓝 (G.kappa c)) :=
    (hκc c hcI).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, hmem⟩)
  have := le_of_tendsto hlimκ hev
  linarith

end

end ReputationExit.T3A

-- ===== part T3B =====


namespace ReputationExit
namespace T3B

open MeasureTheory Set Filter Topology

theorem unif_pure (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    {c1 c2 : ℝ} (hc1 : 0 < c1) (hc12 : c1 ≤ c2) {η : ℝ} (hη : 0 < η) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς → ∀ c ∈ Set.Icc c1 c2,
      ∀ {C : Set ℝ} (cc : C), (cc : ℝ) = c → ∀ π ∈ G.nash ς (PMF.pure cc),
        1 - ∫ θ in Iic (1 / (1 + c) + η), G.p θ ≤ G.survivalProb ς π.1 := by
  obtain ⟨ς1, hς1, hdom⟩ := signal_dominance_small_noise_main G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hc1 hc12
  obtain ⟨ς2, hς2, hlap⟩ := phi_laplace_main G hqc hpc hqpos hppos hqb hpb hqi hq1 hpi
    (-1) 2 (by norm_num) (show 0 < η / 2 by linarith)
  refine ⟨min ς1 ς2, lt_min hς1 hς2, fun ς hς hA3 c hcI C cc hcc π hπ => ?_⟩
  have hc : 0 < c := lt_of_lt_of_le hc1 hcI.1
  have h1c : (0 : ℝ) < 1 + c := by linarith
  have hς0 : 0 < ς := hς.1
  have hςa : ς ∈ Ioo (0 : ℝ) ς1 := ⟨hς0, lt_of_lt_of_le hς.2 (min_le_left _ _)⟩
  have hςb : ς ∈ Ioo (0 : ℝ) ς2 := ⟨hς0, lt_of_lt_of_le hς.2 (min_le_right _ _)⟩
  obtain ⟨hdomL, hdomU⟩ := hdom ς hςa hA3 c hcI
  obtain ⟨θh, -, hθh⟩ := P5.cutoff_threshold G hς0 hqpos hqi hq1
  obtain ⟨-, hθc, -, hΦc⟩ := cutoff_gain_continuous_main G hς0 hA3 θh hθh
  have hL := hlap ς hςb hA3 θh hθh c
  rw [abs_of_pos h1c] at hL
  set t0 := 1 / (1 + c) + η / 2 with ht0
  -- `Φ(c,·) < 0` wherever `θ̂ > t0` on `[-1,2]`
  have hneg : ∀ y ∈ Icc (-1 : ℝ) 2, t0 < θh y → G.gain ς c (RegimeGame.cutoff y).1 y < 0 := by
    intro y hy hty
    have := (abs_le.1 (hL y hy)).2
    have e : (1 + c) * t0 = 1 + (1 + c) * (η / 2) := by
      simp only [t0]; field_simp
    have : (1 + c) * t0 < (1 + c) * θh y := mul_lt_mul_of_pos_left hty h1c
    linarith
  -- `θ̂(-1) ≤ t0`
  have hm1 : θh (-1) ≤ t0 := by
    have hge : 0 ≤ G.gain ς c (RegimeGame.cutoff (-1)).1 (-1) := by
      have hlim : Tendsto (fun y => G.gain ς c (RegimeGame.cutoff y).1 y) (𝓝[<] (-1))
          (𝓝 (G.gain ς c (RegimeGame.cutoff (-1)).1 (-1))) :=
        (hΦc c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall (fun y hy => ?_))
      have hb := ((dominance_regions_main G hς0 hA3 (RegimeGame.cutoff y)).2.2 c (by linarith) y).1
      have hd := hdomL y hy
      rw [div_lt_iff₀ h1c] at hd
      linarith
    by_contra hcon
    exact absurd (hneg (-1) ⟨le_rfl, by norm_num⟩ (not_le.1 hcon)) (not_lt.2 hge)
  -- `u = sup {y ∈ [-1,2] | θ̂ y ≤ t0}`
  set S := {y ∈ Icc (-1 : ℝ) 2 | θh y ≤ t0} with hS
  have hSne : S.Nonempty := ⟨-1, ⟨le_rfl, by norm_num⟩, hm1⟩
  have hSbdd : BddAbove S := ⟨2, fun y hy => hy.1.2⟩
  have hScl : IsClosed S := isClosed_Icc.inter (isClosed_le hθc continuous_const)
  set u := sSup S
  have huS : u ∈ S := hScl.csSup_mem hSne hSbdd
  have hneg' : ∀ y, u < y → y ≤ 2 → G.gain ς c (RegimeGame.cutoff y).1 y < 0 := by
    intro y huy hy2
    have hy : y ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [huS.1.1], hy2⟩
    have hyS : y ∉ S := fun h => absurd (le_csSup hSbdd h) (not_le.2 huy)
    have : t0 < θh y := by
      by_contra hcon; exact hyS ⟨hy, not_lt.1 hcon⟩
    exact hneg y hy this
  -- every IDSDS survivor abstains above `u`
  have hsurv : G.SurvivesIDSDS ς c π := by
    have := nash_survives_IDSDS G ς cc π hπ
    rw [hcc] at this; exact this
  have habst := (idsds_sandwich_main G hς0 hA3 hc θh hθh).2 2 u hdomU
    (fun y hy hy2 => hneg' y hy hy2) π hsurv
  -- a slightly larger cutoff with critical state below `1/(1+c) + η`
  have hcont := hθc.continuousAt (x := u)
  have hev : ∀ᶠ y in 𝓝 u, θh y < 1 / (1 + c) + η :=
    hcont.eventually (gt_mem_nhds (by linarith [huS.2] : θh u < 1 / (1 + c) + η))
  obtain ⟨u', hu'1, hu'2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi u ∈ 𝓝[>] u)).exists
  -- `π ≤ cutoff u'`
  have hle : ∀ x, π.1 x ≤ (RegimeGame.cutoff u').1 x := by
    intro x
    by_cases hx : x < u'
    · have : (RegimeGame.cutoff u').1 x = 1 := by simp [RegimeGame.cutoff, Set.indicator, hx]
      rw [this]; exact (π.2.2 x).2
    · have h0 := habst x (lt_of_lt_of_le hu'2 (not_lt.1 hx))
      have : (RegimeGame.cutoff u').1 x = 0 := by simp [RegimeGame.cutoff, Set.indicator, hx]
      rw [h0, this]
  have hAle := T2K.attackMass_mono G hA3 π (RegimeGame.cutoff u') hle
  -- survival comparison
  have hsub : Ioi (1 / (1 + c) + η) ⊆ {θ | G.attackMass ς π.1 θ ≤ θ} := by
    intro θ hθ
    have hθ' : θh u' < θ := lt_trans hu'1 hθ
    have : ¬ θ ≤ G.attackMass ς (RegimeGame.cutoff u').1 θ := fun h =>
      absurd ((hθh u' θ).1 h) (not_le.2 hθ')
    exact le_trans (hAle θ) (not_le.1 this).le
  have h1 : ∫ θ in Ioi (1 / (1 + c) + η), G.p θ ≤ G.survivalProb ς π.1 :=
    setIntegral_mono_set hpi.integrableOn (Eventually.of_forall (fun θ => (hppos θ).le))
      (Eventually.of_forall hsub)
  have h2 := integral_add_compl (measurableSet_Iic : MeasurableSet (Iic (1 / (1 + c) + η))) hpi
  rw [compl_Iic] at h2
  have hp1 : ∫ θ, G.p θ = 1 := hA3.2.2.2.2.2.2.2.2.2.1
  linarith


lemma nash_mean (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {C : Set ℝ} (hC : ∃ K, ∀ c ∈ C, |c| ≤ K) (γ : PMF C) (π : AttackProfile)
    (hπ : π ∈ G.nash ς γ) :
    π ∈ G.nash ς (PMF.pure (⟨∑' c : C, (γ c).toReal * c, rfl⟩ :
      ({∑' c : C, (γ c).toReal * c} : Set ℝ))) := by
  set m := ∑' c : C, (γ c).toReal * c
  have h1 := (gainMixed_mean_main G hς hA3 hC γ).2
  have h2 := (gainMixed_mean_main G hς hA3 (C := ({m} : Set ℝ)) ⟨|m|, fun c hc => by
    rw [mem_singleton_iff.1 hc]⟩ (PMF.pure ⟨m, rfl⟩)).2
  have hm : ∑' c : ({m} : Set ℝ), ((PMF.pure (⟨m, rfl⟩ : ({m} : Set ℝ))) c).toReal * (c : ℝ)
      = m := by
    rw [tsum_eq_single ⟨m, rfl⟩ (fun b hb => by simp [PMF.pure_apply, hb])]
    simp
  rw [h2, hm]; rw [h1] at hπ; exact hπ

theorem unif_mixed (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    {c1 c2 : ℝ} (hc1 : 0 < c1) (hc12 : c1 ≤ c2) {η : ℝ} (hη : 0 < η) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς →
      ∀ {C : Set ℝ}, (∃ K, ∀ c ∈ C, |c| ≤ K) → ∀ (γ : PMF C),
        (∑' c : C, (γ c).toReal * c) ∈ Set.Icc c1 c2 → ∀ π ∈ G.nash ς γ,
        1 - ∫ θ in Iic (1 / (1 + ∑' c : C, (γ c).toReal * c) + η), G.p θ ≤
          G.survivalProb ς π.1 := by
  obtain ⟨ς0, hς0, h⟩ := unif_pure G hqc hpc hqpos hppos hqb hpb hqi hq1 hpi hc1 hc12 hη
  refine ⟨ς0, hς0, fun ς hς hA3 C hC γ hm π hπ => ?_⟩
  exact h ς hς hA3 _ hm _ rfl π (nash_mean G hς.1 hA3 hC γ π hπ)

end T3B
end ReputationExit

-- ===== part T3C =====


namespace ReputationExit.MP

open Filter Topology ReputationExit.ValueAux ReputationExit.RV

noncomputable section

variable {R : Type*} {E : Env R Unit} {cs : E.C}

/-! ## Two-point sums -/

lemma tsum_two (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (g : E.C → ℝ) :
    ∑' c, g c = g E.zero + g cs := by
  classical
  rw [tsum_eq_sum (s := {E.zero, cs}) (fun c hc => by
    exfalso; apply hc; rcases hC c with h | h <;> simp [h])]
  exact Finset.sum_pair hz

lemma pmf_two (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (τ : PMF E.C) :
    (τ E.zero).toReal + (τ cs).toReal = 1 := by
  have := tsum_two hz hC (fun c => (τ c).toReal)
  rw [pmf_tsum_toReal] at this; linarith

lemma pmf_eq_pure_cs (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (τ : PMF E.C)
    (h : (τ cs).toReal = 1) : τ = PMF.pure cs := by
  have h0 : (τ E.zero).toReal = 0 := by have := pmf_two hz hC τ; linarith
  ext c
  rcases hC c with rfl | rfl
  · rw [PMF.pure_apply, if_neg hz]
    rcases (ENNReal.toReal_eq_zero_iff _).1 h0 with h' | h'
    · exact h'
    · exact absurd h' (PMF.apply_ne_top _ _)
  · rw [PMF.pure_apply, if_pos rfl]
    have := (ENNReal.toReal_eq_one_iff _).1 h
    exact this

lemma pmf_eq_pure_zero (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (τ : PMF E.C)
    (h : (τ cs).toReal = 0) : τ = PMF.pure E.zero := by
  have h1 : (τ E.zero).toReal = 1 := by have := pmf_two hz hC τ; linarith
  ext c
  rcases hC c with rfl | rfl
  · rw [PMF.pure_apply, if_pos rfl]; exact (ENNReal.toReal_eq_one_iff _).1 h1
  · rw [PMF.pure_apply, if_neg (Ne.symm hz)]
    rcases (ENNReal.toReal_eq_zero_iff _).1 h with h' | h'
    · exact h'
    · exact absurd h' (PMF.apply_ne_top _ _)

lemma clip_eq' (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) : clip01 β = β := by
  unfold clip01; rw [min_eq_right h1, max_eq_right h0]

lemma mixBelief_apply' {C : Set ℝ} (μ : ℝ) (τ : PMF C) (c x : C) :
    (mixBelief μ τ c x) = ENNReal.ofReal (clip01 μ) * τ x +
      ENNReal.ofReal (1 - clip01 μ) * (PMF.pure c x) := by
  unfold mixBelief
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [coin_true', coin_false']

/-- Weight of the commitment action under the posterior mixture. -/
lemma mixBelief_cs (μ : ℝ) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (τ : PMF E.C) :
    (mixBelief μ τ cs cs).toReal = μ * (τ cs).toReal + (1 - μ) := by
  rw [mixBelief_apply', clip_eq' μ h0 h1, PMF.pure_apply, if_pos rfl,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _))
      (by simp), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal (by linarith)]
  simp

lemma mixBelief_pure_self (μ : ℝ) : mixBelief μ (PMF.pure cs) cs = PMF.pure cs := by
  unfold mixBelief
  simp only [ite_self]
  exact PMF.bind_const _ _

lemma mixBelief_one (τ : PMF E.C) : mixBelief 1 τ cs = τ := by
  ext x
  rw [mixBelief_apply', clip_eq' 1 zero_le_one le_rfl]; simp

/-! ## The chain of clean histories -/

variable (cs) in
/-- The clean history `c*^k`. -/
def chain (k : ℕ) : E.History := List.replicate k ((), cs)

lemma chain_succ (k : ℕ) : chain cs (k + 1) = chain cs k ++ [((), cs)] := by
  unfold chain; rw [List.replicate_succ']

lemma chain_clean (k : ℕ) : ¬ Rev E cs (chain cs k) := by
  rintro ⟨x, hx, hne⟩
  unfold chain at hx
  rw [List.eq_of_mem_replicate hx] at hne
  exact hne rfl

lemma clean_eq_chain {h : E.History} (hh : ¬ Rev E cs h) : h = chain cs h.length := by
  unfold chain
  rw [List.eq_replicate_iff]
  refine ⟨rfl, fun x hx => ?_⟩
  have : x.2 = cs := by by_contra hne; exact hh ⟨x, hx, hne⟩
  exact Prod.ext rfl this

lemma rev_zero (hz : E.zero ≠ cs) (h : E.History) : Rev E cs (h ++ [((), E.zero)]) :=
  ⟨((), E.zero), by simp, hz⟩

lemma rev_ext {h : E.History} (hr : Rev E cs h) (g : E.History) : Rev E cs (h ++ g) := by
  obtain ⟨x, hx, hne⟩ := hr; exact ⟨x, List.mem_append_left _ hx, hne⟩

lemma lik_chain (τ : E.History → PMF E.C) (k : ℕ) :
    E.actionLik τ (chain cs k) = ∏ i ∈ Finset.range k, (τ (chain cs i) cs).toReal := by
  unfold Env.actionLik
  have hl : (chain cs k).length = k := by simp [chain]
  rw [← Fin.prod_univ_eq_prod_range (fun i => (τ (chain cs i) cs).toReal) k]
  refine Fintype.prod_equiv (finCongr hl) _ _ (fun s => ?_)
  have hs : (s : ℕ) < k := by have := s.2; simpa [chain] using this
  have h1 : (chain cs k).take (s : ℕ) = chain cs s := by
    simp [chain, List.take_replicate, min_eq_left hs.le]
  have h2 : ((chain cs k)[(s : ℕ)]).2 = cs := by simp [chain]
  simp [h1, h2]

lemma lik_chain_succ (τ : E.History → PMF E.C) (k : ℕ) :
    E.actionLik τ (chain cs (k + 1)) = E.actionLik τ (chain cs k) * (τ (chain cs k) cs).toReal := by
  rw [lik_chain, lik_chain, Finset.prod_range_succ]

/-! ## Bellman identities for an environment whose survival does not depend on the action -/

variable {q B : ℝ}

lemma bellman (hss : ∀ r c y, E.survSig r c y = E.surv r c) (hb : Bounds E 1 q B)
    (hdq : (1 : ℝ) * q < 1) (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) :
    E.contValue 1 τ σS h = ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      E.surv (σS h) c * E.contValue 1 τ σS (h ++ [((), c)])) := by
  rw [cont_eq E hb hdq τ σS h]
  congr 1; funext c
  simp [hss]

/-- One-shot deviation: no single action beats the continuation value. -/
lemma one_shot (hss : ∀ r c y, E.survSig r c y = E.surv r c) (hb : Bounds E 1 q B)
    (hdq : (1 : ℝ) * q < 1) (σ : E.Strategy)
    (hopt : ∀ h τ, E.contValue 1 τ σ.short h ≤ E.contValue 1 σ.long σ.short h)
    (h : E.History) (c : E.C) :
    E.pay (σ.short h) c + E.surv (σ.short h) c * E.contValue 1 σ.long σ.short (h ++ [((), c)])
      ≤ E.contValue 1 σ.long σ.short h := by
  classical
  let τ' : E.History → PMF E.C := fun g => if g = h then PMF.pure c else σ.long g
  have hext : E.contValue 1 τ' σ.short (h ++ [((), c)]) =
      E.contValue 1 σ.long σ.short (h ++ [((), c)]) := by
    apply cont_congr_ext
    intro g
    have : h ++ [((), c)] ++ g ≠ h := by
      intro heq
      have := congrArg List.length heq
      simp at this
    simp [τ', this]
  have hτh : τ' h = PMF.pure c := by simp [τ']
  have := hopt h τ'
  rw [bellman hss hb hdq τ' σ.short h, hτh, w_pure, hext] at this
  exact this

end

end ReputationExit.MP

-- ===== part T3D =====


namespace ReputationExit.MP

open Filter Topology ReputationExit.ValueAux ReputationExit.RV

noncomputable section

variable {R : Type*} {E : Env R Unit} {cs : E.C}

/-- **Every Markov perfect equilibrium pools on the commitment action** in a two-action
environment whose survival does not depend on the long-run action, under a strict incentive
constraint and a survival estimate for short-run replies to mostly-committed play. -/
theorem mpe_pools (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs)
    (hsig : ∀ r c y, E.sig r c y = 1) (hss : ∀ r c y, E.survSig r c y = E.surv r c)
    {q B : ℝ} (hb : Bounds E 1 q B) (hdq : (1 : ℝ) * q < 1)
    (s : R → ℝ) (hsv : ∀ r c, E.surv r c = s r) (hspos : ∀ r, 0 < s r)
    {κs : ℝ} (hκ : 0 < κs) (hκ1 : κs < 1)
    (hpz : ∀ r, E.pay r E.zero = s r) (hpc : ∀ r, E.pay r cs = s r * (1 - κs))
    {Wmax : ℝ} (hW1 : ∀ r ∈ E.resp (PMF.pure E.zero), s r / (1 - s r) ≤ Wmax)
    (hIC : ∀ r ∈ E.resp (PMF.pure cs), κs + Wmax < s r * (1 - κs) / (1 - s r))
    {wb : ℝ} (hwb0 : 0 < wb) (hwb1 : wb < 1)
    (hw : ∀ γ : PMF E.C, wb ≤ (γ cs).toReal → ∀ r ∈ E.resp γ,
      1 - (1 - κs) / (1 + Wmax) < s r)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (σ : E.Strategy) (μ : E.History → ℝ)
    (hmpe : E.IsMarkovPerfect cs 1 p σ μ) :
    σ.long [] = PMF.pure cs ∧ σ.short [] ∈ E.resp (PMF.pure cs) ∧
      E.eqPayoff 1 σ = s (σ.short []) * (1 - κs) / (1 - s (σ.short [])) := by
  classical
  obtain ⟨⟨hμ01, hopt, hresp, hbayes, hcons⟩, hmark⟩ := hmpe
  have hs1 : ∀ r, s r ≤ q := fun r => by
    have := hb.hsum r E.zero
    simpa [hss, hsv] using this
  have hslt : ∀ r, s r < 1 := fun r => lt_of_le_of_lt (hs1 r) (by linarith)
  set W : E.History → ℝ := fun h => E.contValue 1 σ.long σ.short h with hWdef
  -- generic Bellman and one-shot facts
  have hbell : ∀ h, W h = (σ.long h E.zero).toReal * (s (σ.short h) + s (σ.short h) *
      W (h ++ [((), E.zero)])) + (σ.long h cs).toReal * (s (σ.short h) * (1 - κs) +
      s (σ.short h) * W (h ++ [((), cs)])) := by
    intro h
    simp only [W]
    rw [bellman hss hb hdq σ.long σ.short h, tsum_two hz hC, hpz, hpc, hsv, hsv]
  have hdev : ∀ h c, E.pay (σ.short h) c + s (σ.short h) * W (h ++ [((), c)]) ≤ W h := by
    intro h c
    have := one_shot hss hb hdq σ hopt h c
    rw [hsv] at this; exact this
  have hsum1 : ∀ h, (σ.long h E.zero).toReal = 1 - (σ.long h cs).toReal := fun h => by
    have := pmf_two hz hC (σ.long h); linarith
  have hβ0 : ∀ h, 0 ≤ (σ.long h cs).toReal := fun _ => ENNReal.toReal_nonneg
  have hβ1 : ∀ h, (σ.long h cs).toReal ≤ 1 := fun h => by
    have := pmf_two hz hC (σ.long h); have := (ENNReal.toReal_nonneg : 0 ≤ (σ.long h E.zero).toReal)
    linarith
  -- (1) revealed histories
  set h1 : E.History := [((), E.zero)] with hh1
  have hr1 : Rev E cs h1 := ⟨((), E.zero), by simp [h1], hz⟩
  have hbel : ∀ h, Rev E cs h → μ h = 1 := fun h hr =>
    belief_one E cs p hp.1 σ μ hcons h hr
  have hrevσ : ∀ h, Rev E cs h → σ.long h = σ.long h1 ∧ σ.short h = σ.short h1 := fun h hr =>
    hmark h h1 (by rw [hbel h hr, hbel h1 hr1])
  have hWrev : ∀ h, Rev E cs h → W h = W h1 := by
    intro h hr
    exact cont_shift E 1 σ.long σ.long σ.short σ.short h h1
      (fun g => (hrevσ _ (rev_ext hr g)).1.trans (hrevσ _ (rev_ext hr1 g)).1.symm)
      (fun g => (hrevσ _ (rev_ext hr g)).2.trans (hrevσ _ (rev_ext hr1 g)).2.symm)
  set W1 := W h1 with hW1def
  set s1 := s (σ.short h1) with hs1def
  have hbell1 := hbell h1
  rw [hWrev _ (rev_zero hz h1), hWrev _ (rev_ext hr1 _), hsum1] at hbell1
  have hdev1 := hdev h1 E.zero
  rw [hpz, hWrev _ (rev_zero hz h1)] at hdev1
  have hτ1 : (σ.long h1 cs).toReal = 0 := by
    have hpos := hspos (σ.short h1)
    have h3 : (σ.long h1 cs).toReal * (s1 * κs) ≤ 0 := by
      have e : W1 = s1 + s1 * W1 - (σ.long h1 cs).toReal * (s1 * κs) := by
        show W h1 = _; rw [hbell1]; ring
      linarith
    have h4 : 0 < s1 * κs := mul_pos hpos hκ
    have := hβ0 h1
    nlinarith
  have hW1eq : W1 = s1 / (1 - s1) := by
    have e : W1 = s1 + s1 * W1 := by show W h1 = _; rw [hbell1, hτ1]; ring
    have h1s : 0 < 1 - s1 := by linarith [hslt (σ.short h1)]
    field_simp; linarith
  have hr1resp : σ.short h1 ∈ E.resp (PMF.pure E.zero) := by
    have := hresp h1
    rwa [hbel h1 hr1, mixBelief_one, pmf_eq_pure_zero hz hC _ hτ1] at this
  have hW1le : W1 ≤ Wmax := by rw [hW1eq]; exact hW1 _ hr1resp
  have hW1n : 0 ≤ W1 := by
    rw [hW1eq]; exact div_nonneg (hspos _).le (by linarith [hslt (σ.short h1)])
  -- (2) the clean chain
  set β : ℕ → ℝ := fun k => (σ.long (chain cs k) cs).toReal with hβdef
  set sk : ℕ → ℝ := fun k => s (σ.short (chain cs k)) with hskdef
  set Wk : ℕ → ℝ := fun k => W (chain cs k) with hWkdef
  have hbellk : ∀ k, Wk k = (1 - β k) * (sk k + sk k * W1) +
      β k * (sk k * (1 - κs) + sk k * Wk (k + 1)) := by
    intro k
    have := hbell (chain cs k)
    rw [hWrev _ (rev_zero hz _), hsum1, ← chain_succ] at this
    exact this
  have hdevz : ∀ k, sk k * (1 + W1) ≤ Wk k := fun k => by
    have := hdev (chain cs k) E.zero
    rw [hpz, hWrev _ (rev_zero hz _)] at this
    simp only [sk, Wk]; linarith
  have hdevc : ∀ k, sk k * (1 - κs + Wk (k + 1)) ≤ Wk k := fun k => by
    have := hdev (chain cs k) cs
    rw [hpc, ← chain_succ] at this
    simp only [sk, Wk] at this ⊢; linarith
  have hP1 : ∀ k, β k < 1 → Wk k = sk k * (1 + W1) ∧ 1 - κs + Wk (k + 1) ≤ 1 + W1 := by
    intro k hk
    have hpos := hspos (σ.short (chain cs k))
    have hb0 := hβ0 (chain cs k)
    have hA := hdevz k
    have hB := hdevc k
    have hE := hbellk k
    have hle : sk k * (1 - κs + Wk (k + 1)) ≤ sk k * (1 + W1) := by
      by_contra hcon
      push Not at hcon
      have : Wk k < sk k * (1 - κs + Wk (k + 1)) := by
        rw [hE]
        have h1b : 0 < 1 - β k := by linarith
        nlinarith
      linarith
    refine ⟨?_, le_of_mul_le_mul_left hle hpos⟩
    have : Wk k ≤ sk k * (1 + W1) := by rw [hE]; nlinarith
    linarith
  -- (3) beliefs along the chain
  set L : ℕ → ℝ := fun k => E.actionLik σ.long (chain cs k) with hLdef
  have hL0 : ∀ k, 0 ≤ L k := fun k => by
    simp only [L, lik_chain]; exact Finset.prod_nonneg (fun i _ => ENNReal.toReal_nonneg)
  have hL1 : ∀ k, L k ≤ 1 := fun k => by
    simp only [L, lik_chain]
    exact Finset.prod_le_one (fun i _ => ENNReal.toReal_nonneg) (fun i _ => hβ1 _)
  have hLs : ∀ k, L (k + 1) = L k * β k := fun k => lik_chain_succ _ k
  have hμk : ∀ k, μ (chain cs k) = p * L k / (p * L k + (1 - p)) := by
    intro k
    have hcl := chain_clean (E := E) (cs := cs) k
    have hu : E.uncondProb p σ cs (chain cs k) = p * L k + (1 - p) := by
      unfold Env.uncondProb
      rw [histProb_eq hsig, histProb_eq hsig, lik_committed_clean hcl]; ring
    have hpos : 0 < E.uncondProb p σ cs (chain cs k) := by
      rw [hu]; have := hL0 k; nlinarith [hp.1, hp.2]
    rw [hbayes _ hpos]
    unfold Env.bayes; rw [hu, histProb_eq hsig]
  -- (4) stationarity after a pooling state
  have hstat : ∀ k, β k = 1 → Wk k = sk k * (1 - κs) / (1 - sk k) ∧
      σ.short (chain cs k) ∈ E.resp (PMF.pure cs) ∧ σ.long (chain cs k) = PMF.pure cs := by
    intro k hk
    have hpure : σ.long (chain cs k) = PMF.pure cs := pmf_eq_pure_cs hz hC _ hk
    have hshort : σ.short (chain cs k) ∈ E.resp (PMF.pure cs) := by
      have := hresp (chain cs k)
      rwa [hpure, mixBelief_pure_self] at this
    -- all later clean states coincide with state `k`
    have hall : ∀ m, μ (chain cs (k + m)) = μ (chain cs k) ∧
        σ.long (chain cs (k + m)) = σ.long (chain cs k) ∧
        σ.short (chain cs (k + m)) = σ.short (chain cs k) := by
      intro m
      induction m with
      | zero => exact ⟨rfl, rfl, rfl⟩
      | succ m ih =>
        have hβm : β (k + m) = 1 := by simp only [β]; rw [ih.2.1]; exact hk
        have hμ' : μ (chain cs (k + (m + 1))) = μ (chain cs k) := by
          rw [← ih.1, show k + (m + 1) = (k + m) + 1 by ring, hμk, hμk, hLs, hβm, mul_one]
        exact ⟨hμ', (hmark _ _ hμ').1, (hmark _ _ hμ').2⟩
    have hμeq : ∀ g, μ (chain cs k ++ g) = μ (chain cs (k + 1) ++ g) := by
      intro g
      by_cases hg : Rev E cs g
      · have e1 : Rev E cs (chain cs k ++ g) := by
          obtain ⟨x, hx, hne⟩ := hg; exact ⟨x, List.mem_append_right _ hx, hne⟩
        have e2 : Rev E cs (chain cs (k + 1) ++ g) := by
          obtain ⟨x, hx, hne⟩ := hg; exact ⟨x, List.mem_append_right _ hx, hne⟩
        rw [hbel _ e1, hbel _ e2]
      · have hg' := clean_eq_chain hg
        generalize g.length = n at hg'
        subst hg'
        have a1 : chain cs k ++ chain cs n = chain cs (k + n) := by
          unfold chain; exact (List.replicate_add _ _ _).symm
        have a2 : chain cs (k + 1) ++ chain cs n = chain cs (k + (1 + n)) := by
          unfold chain; rw [← add_assoc]; exact (List.replicate_add _ _ _).symm
        rw [a1, a2, (hall _).1, (hall _).1]
    have hWeq : Wk k = Wk (k + 1) := by
      simp only [Wk, W]
      exact cont_shift E 1 σ.long σ.long σ.short σ.short _ _
        (fun g => (hmark _ _ (hμeq g)).1) (fun g => (hmark _ _ (hμeq g)).2)
    have hE := hbellk k
    rw [hk, ← hWeq] at hE
    have hsl := hslt (σ.short (chain cs k))
    refine ⟨?_, hshort, hpure⟩
    have h1s : 0 < 1 - sk k := by simp only [sk]; linarith
    field_simp
    simp only [sk] at hE h1s ⊢
    linarith
  -- (5) the case analysis at the root
  by_cases hroot : β 0 = 1
  · obtain ⟨hv, hsh, hl⟩ := hstat 0 hroot
    refine ⟨hl, hsh, ?_⟩
    unfold Env.eqPayoff; exact hv
  exfalso
  have hβlt : ∀ k, β k < 1 := by
    by_contra hcon
    push Not at hcon
    have hex : ∃ k, β k = 1 := by
      obtain ⟨k, hk⟩ := hcon; exact ⟨k, le_antisymm (hβ1 _) hk⟩
    set k0 := Nat.find hex with hk0
    have hk0spec : β k0 = 1 := Nat.find_spec hex
    have hk0ne : k0 ≠ 0 := fun h => hroot (h ▸ hk0spec)
    obtain ⟨j, hj⟩ : ∃ j, k0 = j + 1 := ⟨k0 - 1, by omega⟩
    have hjlt : β j < 1 := by
      have := Nat.find_min hex (show j < k0 by omega)
      exact lt_of_le_of_ne (hβ1 _) this
    have h1 := (hP1 j hjlt).2
    rw [← hj] at h1
    obtain ⟨hv, hsh, -⟩ := hstat k0 hk0spec
    have := hIC _ hsh
    simp only [Wk, sk] at hv h1
    rw [← hv] at this
    linarith
  -- surviving below `f̂` along the whole chain
  have hlow : ∀ k, sk (k + 1) ≤ 1 - (1 - κs) / (1 + Wmax) := by
    intro k
    have h1 := (hP1 k (hβlt k)).2
    have h2 := (hP1 (k + 1) (hβlt (k + 1))).1
    have h3 : sk (k + 1) * (1 + W1) ≤ κs + W1 := by linarith
    have hW1p : 0 < 1 + W1 := by linarith
    have h4 : sk (k + 1) ≤ 1 - (1 - κs) / (1 + W1) := by
      rw [show 1 - (1 - κs) / (1 + W1) = (κs + W1) / (1 + W1) by field_simp; ring,
        le_div_iff₀ hW1p]; linarith
    have h5 : (1 - κs) / (1 + Wmax) ≤ (1 - κs) / (1 + W1) :=
      div_le_div_of_nonneg_left (by linarith) hW1p (by linarith)
    linarith
  -- the weights of the commitment action telescope
  set D : ℕ → ℝ := fun k => p * L k + (1 - p) with hDdef
  have hD : ∀ k, 1 - p ≤ D k := fun k => by simp only [D]; nlinarith [hL0 k, hp.1]
  have hDle : ∀ k, D k ≤ 1 := fun k => by simp only [D]; nlinarith [hL1 k, hp.1]
  set w : ℕ → ℝ := fun k => (mixBelief (μ (chain cs k)) (σ.long (chain cs k)) cs cs).toReal
  have hwD : ∀ k, w k * D k = D (k + 1) := by
    intro k
    have hDk : 0 < D k := lt_of_lt_of_le (by linarith [hp.2]) (hD k)
    have hμ := hμk k
    have h01 := hμ01 (chain cs k)
    simp only [w]
    rw [mixBelief_cs _ h01.1 h01.2, hμ]
    simp only [D] at hDk ⊢
    rw [hLs]
    field_simp
    ring
  have hex : ∃ k, w (k + 1) ≥ wb := by
    by_contra hcon
    push Not at hcon
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < 1 - p by linarith [hp.2]) hwb1
    have hind : ∀ m, D (m + 1) ≤ wb ^ m * D 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have := hwD (m + 1)
        have hDp : 0 ≤ D (m + 1) := le_trans (by linarith [hp.2]) (hD _)
        have hwm := hcon m
        calc D (m + 1 + 1) = w (m + 1) * D (m + 1) := this.symm
          _ ≤ wb * D (m + 1) := mul_le_mul_of_nonneg_right hwm.le hDp
          _ ≤ wb * (wb ^ m * D 1) := mul_le_mul_of_nonneg_left ih hwb0.le
          _ = wb ^ (m + 1) * D 1 := by ring
    have h1 := hind K
    have h2 := hD (K + 1)
    have h3 : wb ^ K * D 1 ≤ wb ^ K := by
      have := pow_pos hwb0 K
      nlinarith [hDle 1]
    linarith
  obtain ⟨k, hk⟩ := hex
  have := hw _ hk _ (hresp (chain cs (k + 1)))
  have := hlow k
  simp only [sk] at *
  linarith

end

end ReputationExit.MP

-- ===== part T3P =====


namespace ReputationExit.MP

open Filter Topology ReputationExit.ValueAux ReputationExit.RV

noncomputable section

variable {R : Type*} {E : Env R Unit} {cs : E.C}

variable (E cs) in
open Classical in
/-- Action of the pooling profile: `c*` on clean histories, `0` after a revelation. -/
def pact (h : E.History) : E.C := if Rev E cs h then E.zero else cs

variable (E cs) in
/-- Trembles of the pooling profile. -/
def ptr (n : ℕ) (h : E.History) : PMF E.C :=
  mixTwo (1 - eps n) (pact E cs h) (if pact E cs h = cs then E.zero else cs)

lemma pact_ne (hz : E.zero ≠ cs) (h : E.History) :
    pact E cs h ≠ (if pact E cs h = cs then E.zero else cs) := by
  classical
  unfold pact
  by_cases hr : Rev E cs h
  · rw [if_pos hr, if_neg hz]; exact hz
  · rw [if_neg hr, if_pos rfl]; exact Ne.symm hz

lemma ptr_val (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n : ℕ) (h : E.History)
    (c : E.C) : (ptr E cs n h c).toReal = if c = pact E cs h then 1 - eps n else eps n := by
  classical
  unfold ptr
  have hne := pact_ne hz h
  by_cases hc : c = pact E cs h
  · subst hc
    rw [mixTwo_left' _ (b0 n) (b1 n) _ _ hne, ENNReal.toReal_ofReal (b0 n), if_pos rfl]
  · have hc' : c = (if pact E cs h = cs then E.zero else cs) := by
      rcases hC (pact E cs h) with hp' | hp'
      · rw [hp', if_neg hz]
        rcases hC c with h1 | h1
        · exact absurd (h1.trans hp'.symm) hc
        · exact h1
      · rw [hp', if_pos rfl]
        rcases hC c with h1 | h1
        · exact h1
        · exact absurd (h1.trans hp'.symm) hc
    rw [hc', mixTwo_right' _ (b0 n) (b1 n) _ _ hne, ENNReal.toReal_ofReal (by linarith [b1 n]),
      if_neg (Ne.symm hne)]
    ring

lemma pact_clean {h : E.History} (hh : ¬ Rev E cs h) : pact E cs h = cs := by
  classical
  unfold pact; rw [if_neg hh]

lemma lik_ptr_clean (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n k : ℕ) :
    E.actionLik (ptr E cs n) (chain cs k) = (1 - eps n) ^ k := by
  rw [lik_chain]
  rw [Finset.prod_congr rfl (fun i _ => by
    rw [ptr_val hz hC, pact_clean (chain_clean i), if_pos rfl])]
  simp

theorem pool_mpe (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs)
    (hsig : ∀ r c y, E.sig r c y = 1) (hss : ∀ r c y, E.survSig r c y = E.surv r c)
    {q B : ℝ} (hb : Bounds E 1 q B) (hdq : (1 : ℝ) * q < 1)
    (s : R → ℝ) (hsv : ∀ r c, E.surv r c = s r)
    {κs : ℝ} (hκ0 : 0 ≤ κs)
    (hpz : ∀ r, E.pay r E.zero = s r) (hpc : ∀ r, E.pay r cs = s r * (1 - κs))
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (r1 rs : R)
    (h1 : r1 ∈ E.resp (mixBelief 1 (PMF.pure E.zero) cs)) (hrs : rs ∈ E.resp (PMF.pure cs))
    (hs1 : s r1 < 1) (hss1 : s rs < 1) (hs1n : 0 ≤ s r1) (hssn : 0 ≤ s rs)
    (hIC : κs + s r1 / (1 - s r1) ≤ s rs * (1 - κs) / (1 - s rs)) :
    ∃ σ μ, E.IsMarkovPerfect cs 1 p σ μ ∧ E.eqPayoff 1 σ = s rs * (1 - κs) / (1 - s rs) := by
  classical
  have hp1 : p ≠ 1 := ne_of_lt hp.2
  let μ : E.History → ℝ := fun h => if Rev E cs h then 1 else p
  let σ : E.Strategy :=
    { long := fun h => if μ h = 1 then PMF.pure E.zero else PMF.pure cs
      short := fun h => if μ h = 1 then r1 else rs }
  have hμrev : ∀ h, μ h = 1 ↔ Rev E cs h := fun h => by
    simp only [μ]; split_ifs with hh
    · simp [hh]
    · simp [hh, hp1]
  have hlong : ∀ h, σ.long h = PMF.pure (pact E cs h) := fun h => by
    simp only [σ, pact]
    by_cases hh : Rev E cs h
    · rw [if_pos ((hμrev h).2 hh), if_pos hh]
    · rw [if_neg (fun h' => hh ((hμrev h).1 h')), if_neg hh]
  set V1 := s r1 / (1 - s r1) with hV1
  set Vs := s rs * (1 - κs) / (1 - s rs) with hVs
  have h1s : 0 < 1 - s r1 := by linarith
  have h2s : 0 < 1 - s rs := by linarith
  have hV1e : V1 = s r1 + s r1 * V1 := by simp only [V1]; field_simp; ring
  have hVse : Vs = s rs * (1 - κs) + s rs * Vs := by simp only [Vs]; field_simp; ring
  have hV1n : 0 ≤ V1 := div_nonneg hs1n h1s.le
  let V : E.History → ℝ := fun h => if Rev E cs h then V1 else Vs
  have hVrev : ∀ h, Rev E cs h → V h = V1 := fun h hh => by simp [V, hh]
  have hVcl : ∀ h, ¬ Rev E cs h → V h = Vs := fun h hh => by simp [V, hh]
  have hshort : ∀ h, σ.short h = if Rev E cs h then r1 else rs := fun h => by
    simp only [σ]
    by_cases hh : Rev E cs h
    · rw [if_pos ((hμrev h).2 hh), if_pos hh]
    · rw [if_neg (fun h' => hh ((hμrev h).1 h')), if_neg hh]
  have hM : 0 ≤ |V1| + |Vs| := by positivity
  have hVb : ∀ g, |V g| ≤ |V1| + |Vs| := fun g => by
    simp only [V]; split_ifs <;> linarith [abs_nonneg V1, abs_nonneg Vs]
  have hle : ∀ g c, E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)]) ≤ V g := by
    intro g c
    rw [hshort g, hsv]
    by_cases hg : Rev E cs g
    · rw [if_pos hg, hVrev _ (rev_ext hg _), hVrev _ hg]
      rcases hC c with hc | hc <;> rw [hc]
      · rw [hpz]; linarith
      · rw [hpc]; nlinarith
    · rw [if_neg hg, hVcl _ hg]
      rcases hC c with hc | hc <;> rw [hc]
      · rw [hpz, hVrev _ (rev_zero hz _)]
        have : s rs * (1 + V1) ≤ s rs * (1 - κs + Vs) :=
          mul_le_mul_of_nonneg_left (by linarith) hssn
        linarith
      · have : ¬ Rev E cs (g ++ [((), cs)]) := by
          rw [clean_eq_chain hg, ← chain_succ]; exact chain_clean _
        rw [hpc, hVcl _ this]; linarith
  have hch : ∀ g, ∃ c, σ.long g = PMF.pure c ∧
      V g ≤ E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)]) := by
    intro g
    refine ⟨pact E cs g, hlong g, ?_⟩
    rw [hshort g, hsv]
    by_cases hg : Rev E cs g
    · simp only [pact, if_pos hg]
      rw [hpz, hVrev _ (rev_ext hg _), hVrev _ hg]; linarith
    · rw [pact_clean hg, if_neg hg, hpc, hVcl _ hg]
      have : ¬ Rev E cs (g ++ [((), cs)]) := by
        rw [clean_eq_chain hg, ← chain_succ]; exact chain_clean _
      rw [hVcl _ this]; linarith
  obtain ⟨hopt, hval⟩ := verify hss hb hdq σ V _ hM hVb hle hch
  have hμ01 : ∀ h, μ h ∈ Set.Icc (0 : ℝ) 1 := fun h => by
    simp only [μ]; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨hp.1.le, hp.2.le⟩
  have hresp : ∀ h, σ.short h ∈ E.resp (mixBelief (μ h) (σ.long h) cs) := by
    intro h
    rw [hlong h, hshort h]
    by_cases hh : Rev E cs h
    · simp only [pact, if_pos hh]
      rw [show μ h = 1 from (hμrev h).2 hh]; exact h1
    · rw [pact_clean hh, if_neg hh, mixBelief_pure_self]; exact hrs
  have hlik_long_clean : ∀ k, E.actionLik σ.long (chain cs k) = 1 := fun k => by
    rw [lik_chain]
    exact Finset.prod_eq_one (fun i _ => by
      rw [hlong, pact_clean (chain_clean i), PMF.pure_apply, if_pos rfl]; simp)
  have hbayes : ∀ h, 0 < E.uncondProb p σ cs h → μ h = E.bayes p σ cs h := by
    intro h hpos
    unfold Env.bayes
    unfold Env.uncondProb at hpos ⊢
    rw [histProb_eq hsig, histProb_eq hsig] at hpos ⊢
    by_cases hh : Rev E cs h
    · rw [lik_committed_rev hh] at hpos ⊢
      simp only [mul_zero, add_zero] at hpos ⊢
      rw [div_self hpos.ne']; simp [μ, hh]
    · have hL := hlik_long_clean h.length
      rw [← clean_eq_chain hh] at hL
      rw [lik_committed_clean hh, hL]
      simp only [μ, if_neg hh]; simp
  have hcons : E.IsConsistent cs p σ μ := by
    refine ⟨ptr E cs, fun n g c => ?_, fun g c => ?_, fun g => ?_⟩
    · have : 0 < (ptr E cs n g c).toReal := by
        rw [ptr_val hz hC]; split_ifs <;> linarith [eps_pos n, eps_le n]
      exact (ENNReal.toReal_pos_iff.mp this).1
    · rw [hlong]
      simp_rw [ptr_val hz hC]
      by_cases hc : c = pact E cs g
      · simp only [hc, if_true, PMF.pure_apply, ENNReal.toReal_one]
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub eps_tendsto
      · simp only [hc, if_false, PMF.pure_apply, ENNReal.toReal_zero]
        exact eps_tendsto
    · have hlpos : ∀ n, 0 < E.actionLik (ptr E cs n) g := fun n => by
        unfold Env.actionLik
        exact Finset.prod_pos fun s _ => by
          rw [ptr_val hz hC]; split_ifs <;> linarith [eps_pos n, eps_le n]
      by_cases hh : Rev E cs g
      · have : ∀ n, E.actionPosterior p (ptr E cs n) cs g = 1 := fun n => by
          unfold Env.actionPosterior
          rw [lik_committed_rev hh, mul_zero, add_zero]
          exact div_self (mul_pos hp.1 (hlpos n)).ne'
        simp only [this, μ, if_pos hh]; exact tendsto_const_nhds
      · have hpost : ∀ n, E.actionPosterior p (ptr E cs n) cs g =
            p * (1 - eps n) ^ g.length / (p * (1 - eps n) ^ g.length + (1 - p)) := fun n => by
          unfold Env.actionPosterior
          rw [lik_committed_clean hh, mul_one, clean_eq_chain hh, lik_ptr_clean hz hC]
          simp [chain]
        simp only [hpost, μ, if_neg hh]
        have ht : Tendsto (fun n => (1 - eps n) ^ g.length) atTop (𝓝 1) := by
          have := ((tendsto_const_nhds (x := (1 : ℝ))).sub eps_tendsto).pow g.length
          simpa using this
        have := (ht.const_mul p).div ((ht.const_mul p).add_const (1 - p))
          (by simp)
        simp only [mul_one, add_sub_cancel, div_one] at this
        exact this
  refine ⟨σ, μ, ⟨⟨hμ01, hopt, hresp, hbayes, hcons⟩, fun h h' hhh => ?_⟩, ?_⟩
  · simp only [σ, hhh, and_self]
  · unfold Env.eqPayoff; rw [hval]; simp [V, not_rev_nil]

end

end ReputationExit.MP

-- ===== part T3E =====


namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem theorem_2_markov_pooling_main (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ)
    (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ) :
    ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        ∀ p0 ∈ Set.Ioo (0 : ℝ) 1,
          (1 / (1 + cstar) < mu →
            (E.markovPayoffs cs 1 p0).Nonempty ∧
            E.markovPayoffs cs 1 p0 =
              (fun r => E.repeatedValue 1 r cs) '' E.resp (PMF.pure cs) ∧
            E.upperStackelberg 1 = E.upperResp 1 cs) := by
  classical
  by_cases hmain : 0 < cstar ∧ cstar ≤ cmax ∧ 1 / (1 + cstar) < mu ∧ mu < 1 ∧ kappa cstar < 1
  swap
  · refine ⟨1, one_pos, fun τ => τ, fun τ hτ => hτ.1,
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id, ?_⟩
    intro τ _ ς G hA3 _ _ _ _ hcz E cs p0 _ hlt
    exfalso; apply hmain
    have := T2W.cstarZero_sub G hcz
    have hR : T2O.Reg G := ⟨hA3.1, hA3.2.1, hA3.2.2.1, hA3.2.2.2.1, hA3.2.2.2.2.1,
      hA3.2.2.2.2.2.1, hA3.2.2.2.2.2.2.1, hA3.2.2.2.2.2.2.2.1, hA3.2.2.2.2.2.2.2.2.1⟩
    exact ⟨lt_of_le_of_ne this.1 (Ne.symm hcstar), this.2, hlt,
      (hA3.2.2.2.2.2.2.2.2.2.2.2.2.1).2,
      T3A.kappa_lt_one hR hA3.2.2.2.2.2.2.2.2.2.1 hκ.1 hκ.2.2.1 hcz⟩
  obtain ⟨hcs0, hcsm, hgap, hmu1, hκ1⟩ := hmain
  set gap := mu - 1 / (1 + cstar) with hgapdef
  have hgap0 : 0 < gap := by simp only [gap]; linarith
  have hκs : 0 < kappa cstar := by
    have := hκ.2.1 ⟨le_rfl, hcmax.le⟩ ⟨hcs0.le, hcsm⟩ hcs0
    rwa [hκ.2.2.1] at this
  set κs := kappa cstar with hκsdef
  have h1mu : 0 < 1 - mu := by linarith
  have h1κ : 0 < 1 - κs := by linarith
  set wb := 1 - min (1 / 2) (gap / (4 * cstar)) with hwbdef
  have hmin0 : 0 < min (1 / 2 : ℝ) (gap / (4 * cstar)) := lt_min (by norm_num) (by positivity)
  have hwb1 : wb < 1 := by simp only [wb]; linarith
  have hwb0 : 0 < wb := by simp only [wb]; linarith [min_le_left (1/2 : ℝ) (gap / (4 * cstar))]
  have hwbg : cstar * (1 - wb) ≤ gap / 4 := by
    have h := min_le_right (1/2 : ℝ) (gap / (4 * cstar))
    have e : 1 - wb = min (1 / 2) (gap / (4 * cstar)) := by simp only [wb]; ring
    rw [e]
    calc cstar * min (1 / 2) (gap / (4 * cstar)) ≤ cstar * (gap / (4 * cstar)) :=
          mul_le_mul_of_nonneg_left h hcs0.le
      _ = gap / 4 := by field_simp
  set τbar := min ((1 - mu) ^ 2 / 2) ((gap / 2) ^ 2 * ((1 - κs) / 4)) with hτbar
  have hτbar0 : 0 < τbar := lt_min (div_pos (pow_pos h1mu 2) two_pos)
    (mul_pos (pow_pos (half_pos hgap0) 2) (by linarith))
  let Gt : ℝ → RegimeGame := fun τ => ⟨cmax, hcmax, kappa, mu, P τ, q⟩
  have hex : ∀ τ : ℝ, ∃ ς0 > 0, (T2O.Reg (Gt τ) →
      ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, (Gt τ).Assumption3 ς →
      ∀ {C : Set ℝ}, (∃ K, ∀ c ∈ C, |c| ≤ K) → ∀ (γ : PMF C),
        (∑' c : C, (γ c).toReal * c) ∈ Set.Icc (wb * cstar) cstar → ∀ π ∈ (Gt τ).nash ς γ,
        1 - ∫ θ in Iic (1 / (1 + ∑' c : C, (γ c).toReal * c) + gap / 4), (Gt τ).p θ ≤
          (Gt τ).survivalProb ς π.1) := by
    intro τ
    by_cases h : T2O.Reg (Gt τ)
    · obtain ⟨ς0, h0, h1⟩ := T3B.unif_mixed (Gt τ) h.1 h.2.1 h.2.2.1 h.2.2.2.1
        h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2
        (mul_pos hwb0 hcs0) (mul_le_of_le_one_left hcs0.le hwb1.le)
        (show 0 < gap / 4 by linarith)
      exact ⟨ς0, h0, fun _ => h1⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose ς0 hς0pos hς0spec using hex
  refine ⟨τbar, hτbar0, fun τ => min (ς0 τ) τ, fun τ hτ => lt_min (hς0pos τ) hτ.1, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_ (Eventually.of_forall
        (fun τ => min_le_right _ _))
    exact eventually_nhdsWithin_of_forall (fun τ hτ => le_min (hς0pos τ).le (le_of_lt hτ))
  intro τ hτ ς G hA3 hvar hV hς0 hςb hcz E cs p0 hp0 hlt
  have hR : T2O.Reg G := ⟨hA3.1, hA3.2.1, hA3.2.2.1, hA3.2.2.2.1, hA3.2.2.2.2.1,
      hA3.2.2.2.2.2.1, hA3.2.2.2.2.2.2.1, hA3.2.2.2.2.2.2.2.1, hA3.2.2.2.2.2.2.2.2.1⟩
  have hp0' : ∀ θ, 0 ≤ G.p θ := fun θ => (hA3.2.2.2.1 θ).le
  have hpi : Integrable G.p := hA3.2.2.2.2.2.2.2.2.1
  have hK : ∃ K, ∀ c ∈ ({0, cstar} : Set ℝ), |c| ≤ K := ⟨cstar, fun c hc => by
      rcases hc with h | h
      · rw [h]; simp only [abs_zero]; exact hcs0.le
      · rw [mem_singleton_iff] at h; rw [h, abs_of_pos hcs0]⟩
  have hsurvb : ∀ γ : PMF E.C, ∀ π ∈ E.resp γ,
      (∑' c : E.C, (γ c).toReal * (c : ℝ)) ∈ Icc (wb * cstar) cstar →
      1 - ∫ θ in Iic (1 / (1 + ∑' c : E.C, (γ c).toReal * (c : ℝ)) + gap / 4), G.p θ ≤
        G.survivalProb ς π.1 := fun γ π hπ hm =>
    hς0spec τ hR ς ⟨hς0, lt_of_lt_of_le hςb (min_le_left _ _)⟩ hA3 hK γ hm π hπ
  -- environment facts
  have hz : E.zero ≠ cs := fun h => hcstar (congrArg Subtype.val h).symm
  have hC : ∀ c : E.C, c = E.zero ∨ c = cs := by
    intro c
    rcases c.2 with h | h
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h
  have hk0 : kappa ((E.zero : E.C) : ℝ) = 0 := hκ.2.2.1
  have hzv : ((E.zero : E.C) : ℝ) = 0 := rfl
  have hCsub : ({0, cstar} : Set ℝ) ⊆ Icc 0 cstar := by
    intro c hc
    rcases hc with h | hc
    · rw [h]; exact ⟨le_rfl, hcs0.le⟩
    · rw [mem_singleton_iff] at hc; rw [hc]; exact ⟨hcs0.le, le_rfl⟩
  set q0 := ∫ θ in Ici 0, G.p θ with hq0def
  have hq0 : q0 < 1 := T2W.q0_lt_one G hA3.2.2.2.1 hpi hA3.2.2.2.2.2.2.2.2.2.1
  have hbds : ValueAux.Bounds E 1 q0 1 := {
    hδ := zero_le_one
    hq := setIntegral_nonneg measurableSet_Ici (fun θ _ => hp0' θ)
    hB := zero_le_one
    hss := fun r c y => T2W.surv_nonneg G ς r hp0'
    hsum := fun r c => by
      simp only [Fintype.univ_unit, Finset.sum_singleton]
      exact T2W.surv_le_q0 G hς0 hA3 r
    hpay := fun r c => by
      show |G.survivalProb ς r.1 * (1 - kappa c)| ≤ 1
      rw [abs_mul, abs_of_nonneg (T2W.surv_nonneg G ς r hp0')]
      have h1 := T2W.surv_le_q0 G hς0 hA3 r
      have h2 : |1 - kappa c| ≤ 1 := by
        rcases hC c with h | h <;> rw [h]
        · rw [hk0]; norm_num
        · show |1 - κs| ≤ 1
          rw [abs_of_pos h1κ]; linarith
      calc G.survivalProb ς r.1 * |1 - kappa c| ≤ 1 * 1 :=
            mul_le_mul (by linarith) h2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1 }
  have hdq : (1 : ℝ) * q0 < 1 := by rw [one_mul]; exact hq0
  let s : AttackProfile → ℝ := fun r => G.survivalProb ς r.1
  -- the all-attack equilibrium at zero punishment
  set F1 := ∫ θ in Ici 1, G.p θ with hF1def
  have hF1pos : 0 < F1 := T3A.F1_pos hR
  have hF1h : F1 ≤ 1 / 2 := by
    have := T2.tail_le G hpi hp0' hvar h1mu (Ici 1) measurableSet_Ici (fun θ hθ => by
        have h1 : (1 : ℝ) ≤ θ := hθ
        rw [abs_of_nonneg (by linarith)]; show 1 - mu ≤ θ - mu; linarith)
    have hV' : G.variance = τ := hV
    rw [hV'] at this
    have : τ / (1 - mu) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := lt_of_lt_of_le hτ.2 (min_le_left _ _)
      linarith
    linarith
  have hnash0 : ∀ r ∈ E.resp (PMF.pure E.zero), s r = F1 := fun r hr =>
    T3A.surv_all_attack hR ς r ((T3A.nash_zero_iff hR ς E.zero hzv r).1 hr)
  have hspos : ∀ r, 0 < s r := fun r => lt_of_lt_of_le hF1pos (T3A.surv_ge hR ς r)
  have hsq : ∀ r, s r ≤ q0 := fun r => T2W.surv_le_q0 G hς0 hA3 r
  have hslt : ∀ r, s r < 1 := fun r => lt_of_le_of_lt (hsq r) hq0
  have hW1 : ∀ r ∈ E.resp (PMF.pure E.zero), s r / (1 - s r) ≤ 1 := by
    intro r hr
    rw [hnash0 r hr, div_le_one (by linarith)]; linarith
  -- uniform survival bound near `c*`
  have hsl : ∀ γ : PMF E.C, wb ≤ (γ cs).toReal → ∀ r ∈ E.resp γ,
      1 - (1 - κs) / 4 < s r := by
    intro γ hγ r hr
    have hmean : (∑' c : E.C, (γ c).toReal * (c : ℝ)) = (γ cs).toReal * cstar := by
      have := MP.tsum_two hz hC (fun c : E.C => (γ c).toReal * (c : ℝ))
      rw [this]; show (γ E.zero).toReal * 0 + (γ cs).toReal * cstar = _; ring
    have hγ1 : (γ cs).toReal ≤ 1 := by
      have := MP.pmf_two hz hC γ; linarith [ENNReal.toReal_nonneg (a := γ E.zero)]
    have hm1 : wb * cstar ≤ (γ cs).toReal * cstar := mul_le_mul_of_nonneg_right hγ hcs0.le
    have hm2 : (γ cs).toReal * cstar ≤ cstar := mul_le_of_le_one_left hcs0.le hγ1
    have hb := hsurvb γ r hr (by rw [hmean]; exact ⟨hm1, hm2⟩)
    rw [hmean] at hb
    set m := (γ cs).toReal * cstar with hmdef
    have hm0 : 0 ≤ m := le_trans (mul_pos hwb0 hcs0).le hm1
    have hfrac : 1 / (1 + m) ≤ 1 / (1 + cstar) + gap / 4 := by
      have e : 1 / (1 + m) = 1 / (1 + cstar) + (cstar - m) / ((1 + m) * (1 + cstar)) := by
        field_simp; ring
      have h2 : (cstar - m) / ((1 + m) * (1 + cstar)) ≤ cstar - m :=
        div_le_self (by linarith) (by nlinarith)
      have h3 : cstar - m ≤ cstar * (1 - wb) := by nlinarith
      linarith
    have htl := T2.tail_le G hpi hp0' hvar (half_pos hgap0) (Iic (1 / (1 + m) + gap / 4))
      measurableSet_Iic (fun θ hθ => by
        have : θ ≤ mu - gap / 2 := by
          simp only [mem_Iic] at hθ; linarith [hgapdef]
        rw [abs_of_nonpos (by linarith)]; show gap / 2 ≤ -(θ - mu); linarith)
    have hV' : G.variance = τ := hV
    rw [hV'] at htl
    have : τ / (gap / 2) ^ 2 < (1 - κs) / 4 := by
      rw [div_lt_iff₀ (by positivity)]
      calc τ < (gap / 2) ^ 2 * ((1 - κs) / 4) := lt_of_lt_of_le hτ.2 (min_le_right _ _)
        _ = _ := by ring
    show 1 - (1 - κs) / 4 < G.survivalProb ς r.1
    linarith
  have hsc : ∀ r ∈ E.resp (PMF.pure cs), 1 - (1 - κs) / 4 < s r := fun r hr =>
    hsl (PMF.pure cs) (by simp [PMF.pure_apply]; exact hwb1.le) r hr
  have hIC : ∀ r ∈ E.resp (PMF.pure cs), κs + 1 < s r * (1 - κs) / (1 - s r) := by
    intro r hr
    have h1 := hsc r hr
    have h2 := hslt r
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have hw : ∀ γ : PMF E.C, wb ≤ (γ cs).toReal → ∀ r ∈ E.resp γ,
      1 - (1 - κs) / (1 + 1) < s r := by
    intro γ hγ r hr
    have := hsl γ hγ r hr
    norm_num
    linarith
  have hpz : ∀ r, E.pay r E.zero = s r := fun r => by
    show G.survivalProb ς r.1 * (1 - kappa ((E.zero : E.C) : ℝ)) = G.survivalProb ς r.1
    rw [hk0]; ring
  have hpool := fun (σ : E.Strategy) (μ : E.History → ℝ)
      (hm : E.IsMarkovPerfect cs 1 p0 σ μ) =>
    MP.mpe_pools hz hC (fun _ _ _ => rfl) (fun _ _ _ => rfl) hbds hdq s (fun _ _ => rfl) hspos
      hκs hκ1 hpz (fun r => rfl) hW1 hIC hwb0 hwb1 hw hp0 σ μ hm
  have h1mem : T3A.one ∈ E.resp (mixBelief 1 (PMF.pure E.zero) cs) := by
    rw [MP.mixBelief_one (E := E) (cs := cs)]
    exact T3A.one_mem_nash hR ς E.zero hzv
  have h1zero : T3A.one ∈ E.resp (PMF.pure E.zero) := T3A.one_mem_nash hR ς E.zero hzv
  have hset : E.markovPayoffs cs 1 p0 =
      (fun r => E.repeatedValue 1 r cs) '' E.resp (PMF.pure cs) := by
    ext x
    constructor
    · rintro ⟨σ, μ, hm, rfl⟩
      obtain ⟨-, h2, h3⟩ := hpool σ μ hm
      refine ⟨σ.short [], h2, ?_⟩
      rw [h3]; show s (σ.short []) * (1 - κs) / (1 - 1 * s (σ.short [])) = _; rw [one_mul]
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨σ, μ, hm, hpay⟩ := MP.pool_mpe hz hC (fun _ _ _ => rfl) (fun _ _ _ => rfl) hbds
        hdq s (fun _ _ => rfl) hκs.le hpz (fun r => rfl) hp0 T3A.one r h1mem hr (hslt _)
        (hslt r) (hspos _).le (hspos r).le (by linarith [hW1 T3A.one h1zero, hIC r hr])
      refine ⟨σ, μ, hm, ?_⟩
      rw [hpay]; show s r * (1 - κs) / (1 - 1 * s r) = _; rw [one_mul]
  obtain ⟨rs, hrs⟩ := regime_nash_nonempty_main G hς0 hA3 hCsub (PMF.pure cs)
  have hbddcs : BddAbove ((fun r => E.repeatedValue 1 r cs) '' E.resp (PMF.pure cs)) := by
    refine ⟨1 / (1 - q0), ?_⟩
    rintro v ⟨r, -, rfl⟩
    show s r * (1 - κs) / (1 - 1 * s r) ≤ _
    have hsr := hslt r
    have hsq' := hsq r
    have hs0 := hspos r
    rw [one_mul, div_le_div_iff₀ (by linarith) (by linarith)]
    have ha : s r * (1 - κs) ≤ 1 := by nlinarith
    calc s r * (1 - κs) * (1 - q0) ≤ 1 * (1 - q0) :=
          mul_le_mul_of_nonneg_right ha (by linarith)
      _ ≤ 1 * (1 - s r) := by linarith
  have hup0 : E.upperResp 1 E.zero ≤ 1 := by
    unfold Env.upperResp
    refine csSup_le (Set.Nonempty.image _ (⟨T3A.one, h1zero⟩ : Set.Nonempty (E.resp (PMF.pure E.zero)))) ?_
    rintro v ⟨r, hr, rfl⟩
    show s r * (1 - kappa ((E.zero : E.C) : ℝ)) / (1 - 1 * s r) ≤ 1
    rw [hk0, sub_zero, mul_one, one_mul]; exact hW1 r hr
  have hupcs : 1 < E.upperResp 1 cs := by
    have hv : E.repeatedValue 1 rs cs ≤ E.upperResp 1 cs := le_csSup hbddcs ⟨rs, hrs, rfl⟩
    have e : E.repeatedValue 1 rs cs = s rs * (1 - κs) / (1 - s rs) := by
      show s rs * (1 - κs) / (1 - 1 * s rs) = _; rw [one_mul]
    have := hIC rs hrs
    linarith
  refine ⟨?_, hset, ?_⟩
  · rw [hset]; exact ⟨_, rs, hrs, rfl⟩
  · unfold Env.upperStackelberg
    apply IsGreatest.csSup_eq
    refine ⟨⟨cs, rfl⟩, ?_⟩
    rintro y ⟨c, rfl⟩
    rcases hC c with h | h
    · rw [h]; linarith
    · rw [h]

end ReputationExit

open ReputationExit MeasureTheory Set Filter Topology in
theorem solution (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ)
    (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ) :
    ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        ∀ p0 ∈ Set.Ioo (0 : ℝ) 1,
          (1 / (1 + cstar) < mu →
            (E.markovPayoffs cs 1 p0).Nonempty ∧
            E.markovPayoffs cs 1 p0 =
              (fun r => E.repeatedValue 1 r cs) '' E.resp (PMF.pure cs) ∧
            E.upperStackelberg 1 = E.upperResp 1 cs) :=
  ReputationExit.theorem_2_markov_pooling_main cmax hcmax kappa q mu cstar hκ hcstar P
