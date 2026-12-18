-- Prove2me | solution 1 for ReputationExit.idsds_unique_of_crossing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:12:10.884509+00:00
-- url     : https://prove2.me/submissions/bf9613e5-1a21-4210-af5d-0539d7074c8d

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

-- ===== part T2N =====


namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem idsds_unique_of_crossing_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς)
    (hA3 : G.Assumption3 ς) {c : ℝ} (hc : 0 < c) (xs ℓ0 u0 : ℝ)
    (hdomL : ∀ x < ℓ0, c / (1 + c) < G.condCdfTheta ς x 0)
    (hdomU : ∀ x, u0 ≤ x → G.condCdfTheta ς x 1 < c / (1 + c))
    (hpos : ∀ y < xs, 0 < G.gain ς c (RegimeGame.cutoff y).1 y)
    (hneg : ∀ y, xs < y → G.gain ς c (RegimeGame.cutoff y).1 y < 0) :
    G.gain ς c (RegimeGame.cutoff xs).1 xs = 0 ∧
    G.SurvivesIDSDS ς c (RegimeGame.cutoff xs) ∧
    ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
      π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff xs).1 := by
  obtain ⟨θh, -, hθh⟩ := P5.cutoff_threshold G hς hA3.2.2.1 hA3.2.2.2.2.2.2.1 hA3.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, hΦc⟩ := cutoff_gain_continuous_main G hς hA3 θh hθh
  have hmono := gain_cutoff_monotone_main G hς hA3 θh hθh
  -- `Φ(c, xs) = 0`
  have hzero : G.gain ς c (RegimeGame.cutoff xs).1 xs = 0 := by
    have hcont := (hΦc c).continuousAt (x := xs)
    apply le_antisymm
    · -- limit from the right of negative values
      have h1 : Tendsto (fun y => G.gain ς c (RegimeGame.cutoff y).1 y) (𝓝[>] xs)
          (𝓝 (G.gain ς c (RegimeGame.cutoff xs).1 xs)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto h1 (eventually_nhdsWithin_of_forall (fun y hy => (hneg y hy).le))
    · have h1 : Tendsto (fun y => G.gain ς c (RegimeGame.cutoff y).1 y) (𝓝[<] xs)
          (𝓝 (G.gain ς c (RegimeGame.cutoff xs).1 xs)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall (fun y hy => (hpos y hy).le))
  have hc1 : -1 ≤ c := by linarith
  refine ⟨hzero, ?_, ?_⟩
  · -- the cutoff `xs` is a Nash equilibrium, hence survives IDSDS
    intro k
    induction k with
    | zero => trivial
    | succ k ih =>
      refine ⟨ih, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
      · have hlt := h _ ih
        by_contra hne
        have hx : x < xs := by
          by_contra hx
          exact hne (by simp [RegimeGame.cutoff, Set.indicator, hx])
        have := hmono.2.2.2 c hc1 xs hx.le
        simp only at this
        linarith
      · have hgt := h _ ih
        by_contra hne
        have hx : xs ≤ x := by
          by_contra hx
          exact hne (by simp [RegimeGame.cutoff, Set.indicator, not_le.1 hx])
        have := hmono.2.2.2 c hc1 xs hx
        simp only at this
        linarith
  · intro π hπ
    have hsw := idsds_sandwich_main G hς hA3 hc θh hθh
    have hlow := hsw.1 ℓ0 xs hdomL (fun y _ hy => hpos y hy) π hπ
    have hup := hsw.2 u0 xs hdomU (fun y hy _ => hneg y hy) π hπ
    have hac : G.signalLaw ς ≪ volume := withDensity_absolutelyContinuous _ _
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ xs := by rw [ae_iff]; simp
    filter_upwards [hac.ae_le hne] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · rw [hlow x h]; simp [RegimeGame.cutoff, Set.indicator, h]
    · rw [hup x h]; simp [RegimeGame.cutoff, Set.indicator, not_lt.2 h.le]

end ReputationExit

open ReputationExit MeasureTheory Set Filter Topology in
theorem solution (G : RegimeGame) {ς : ℝ} (hς : 0 < ς)
    (hA3 : G.Assumption3 ς) {c : ℝ} (hc : 0 < c) (xs ℓ0 u0 : ℝ)
    (hdomL : ∀ x < ℓ0, c / (1 + c) < G.condCdfTheta ς x 0)
    (hdomU : ∀ x, u0 ≤ x → G.condCdfTheta ς x 1 < c / (1 + c))
    (hpos : ∀ y < xs, 0 < G.gain ς c (RegimeGame.cutoff y).1 y)
    (hneg : ∀ y, xs < y → G.gain ς c (RegimeGame.cutoff y).1 y < 0) :
    G.gain ς c (RegimeGame.cutoff xs).1 xs = 0 ∧
    G.SurvivesIDSDS ς c (RegimeGame.cutoff xs) ∧
    ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
      π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff xs).1 :=
  ReputationExit.idsds_unique_of_crossing_main G hς hA3 hc xs ℓ0 u0 hdomL hdomU hpos hneg
