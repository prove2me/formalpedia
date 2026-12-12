-- Prove2me | solution 1 for VSPSqrt.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:33:31.416602+00:00
-- url     : https://prove2.me/submissions/e59df7e2-9163-4450-b110-e9cdf1d0bb68

import Mathlib

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

namespace VSPSqrt.Lemma41Aux

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Powers of an `L^K` function: `f^j ∈ L^{K/j}` with `‖f^j‖_{K/j} = ‖f‖_K^j`. -/
lemma pow_memLp {𝕜 : Type} [RCLike 𝕜] {f : Ω → 𝕜} {K : ℕ} (hK : K ≠ 0)
    (hf : MemLp f K P) (j : ℕ) :
    MemLp (fun ω => f ω ^ j) ((K : ℝ≥0∞) / j) P ∧
      eLpNorm (fun ω => f ω ^ j) ((K : ℝ≥0∞) / j) P = eLpNorm f K P ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [pow_zero, Nat.cast_zero]
    rw [ENNReal.div_zero (by exact_mod_cast hK)]
    refine ⟨memLp_top_const _, ?_⟩
    rw [eLpNorm_const _ (by simp) (IsProbabilityMeasure.ne_zero _)]
    simp
  have hnorm : eLpNorm (fun ω => f ω ^ j) ((K : ℝ≥0∞) / j) P = eLpNorm f K P ^ j := by
    rw [← eLpNorm_norm]
    have h1 : (fun ω => ‖f ω ^ j‖) = fun ω => ‖f ω‖ ^ (j : ℝ) := by
      funext ω; rw [norm_pow, Real.rpow_natCast]
    rw [h1, eLpNorm_norm_rpow f (by exact_mod_cast hj), ENNReal.ofReal_natCast,
      ENNReal.div_mul_cancel (by exact_mod_cast hj.ne') (ENNReal.natCast_ne_top j),
      ENNReal.rpow_natCast]
  refine ⟨⟨hf.1.pow j, ?_⟩, hnorm⟩
  rw [hnorm]
  exact ENNReal.pow_lt_top hf.eLpNorm_lt_top

/-- Hölder exponents `K/i`, `K/j`, `K/(i+j)`. -/
lemma holderTriple (K i j : ℕ) (hK : K ≠ 0) :
    ENNReal.HolderTriple ((K : ℝ≥0∞) / i) ((K : ℝ≥0∞) / j) ((K : ℝ≥0∞) / ((i + j : ℕ) : ℝ≥0∞)) := by
  have hK' : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK
  constructor
  rw [ENNReal.inv_div (Or.inl (ENNReal.natCast_ne_top _)) (Or.inr hK'),
    ENNReal.inv_div (Or.inl (ENNReal.natCast_ne_top _)) (Or.inr hK'),
    ENNReal.inv_div (Or.inl (ENNReal.natCast_ne_top _)) (Or.inr hK'),
    ENNReal.div_add_div_same]
  push_cast; rfl

/-- `C(K,l) l^l ≤ (eK)^l`. -/
lemma choose_mul_pow_le (K l : ℕ) :
    (K.choose l : ℝ) * (l : ℝ) ^ l ≤ (Real.exp 1 * K) ^ l := by
  have h1 : (K.choose l : ℝ) ≤ (K : ℝ) ^ l / l.factorial := Nat.choose_le_pow_div l K
  have h2 : (l : ℝ) ^ l / l.factorial ≤ Real.exp l :=
    Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg l) l
  have hf : (0 : ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
  have h2' : (l : ℝ) ^ l ≤ Real.exp 1 ^ l * l.factorial := by
    have he : Real.exp (l : ℝ) = Real.exp 1 ^ l := by rw [← Real.exp_nat_mul, mul_one]
    rw [div_le_iff₀ hf, he] at h2; exact h2
  calc (K.choose l : ℝ) * (l : ℝ) ^ l ≤ ((K : ℝ) ^ l / l.factorial) * (Real.exp 1 ^ l * l.factorial) :=
        mul_le_mul h1 h2' (by positivity) (by positivity)
    _ = (Real.exp 1 * K) ^ l := by field_simp; ring

/-- The scalar step: `T^K ≤ ∑_{l=1}^K a^l T^{K-l}` forces `T ≤ 2a`. -/
lemma le_two_mul_of_pow_le {K : ℕ} (hK : 1 ≤ K) {T a : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a)
    (h : T ^ K ≤ ∑ l ∈ Finset.range K, a ^ (l + 1) * T ^ (K - (l + 1))) : T ≤ 2 * a := by
  by_contra hc
  push Not at hc
  have hTpos : 0 < T := by linarith
  set ρ := a / T with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg ha hT
  have hρ1 : ρ < 1 / 2 := by rw [hρ, div_lt_iff₀ hTpos]; linarith
  have hsum : ∑ l ∈ Finset.range K, a ^ (l + 1) * T ^ (K - (l + 1)) =
      T ^ K * ∑ l ∈ Finset.range K, ρ ^ (l + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl : l + 1 ≤ K := Finset.mem_range.mp hl
    rw [hρ, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ hTpos.ne'), mul_assoc,
      ← pow_add, Nat.sub_add_cancel hl, mul_comm]
  have hgeom : ∑ l ∈ Finset.range K, ρ ^ (l + 1) < 1 := by
    have hρne : ρ ≠ 1 := by linarith
    have : ∑ l ∈ Finset.range K, ρ ^ (l + 1) = ρ * ((ρ ^ K - 1) / (ρ - 1)) := by
      rw [← geom_sum_eq hρne, Finset.mul_sum]; congr 1; ext l; ring
    rw [this]
    have hden : ρ - 1 < 0 := by linarith
    have hpow : 0 ≤ ρ ^ K := pow_nonneg hρ0 K
    rw [mul_div_assoc', div_lt_one_of_neg hden]
    nlinarith
  have hTK : 0 < T ^ K := pow_pos hTpos K
  rw [hsum] at h
  nlinarith

variable (m : MeasurableSpace Ω) (hm : m ≤ mΩ)

/-- The binomial expansion `Q^K = ∑_l C(K,l) α^{K-l} (Q-α)^l`. -/
lemma binom_expand (K : ℕ) (Q : Ω → ℂ) (α : Ω → ℝ) :
    (fun ω => Q ω ^ K) = fun ω => ∑ l ∈ Finset.range (K + 1),
      ((K.choose l : ℂ)) • ((α ω ^ (K - l) : ℝ) • (Q ω - (α ω : ℂ)) ^ l) := by
  funext ω
  have := add_pow (Q ω - (α ω : ℂ)) (α ω : ℂ) K
  rw [sub_add_cancel] at this
  rw [this]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.real_smul, smul_eq_mul]; push_cast; ring

/-- The lemma, with the sub-σ-algebra `m` declared before the ambient instance `mΩ`, so that
instance search picks `mΩ`. -/
lemma main {Ω : Type} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) (k : ℕ) (hk : 1 ≤ k) (τ : ℝ) (hτ : 0 ≤ τ)
    (Q : Ω → ℂ) (α : Ω → ℝ) (hQ : MemLp Q (2 * k) P) (hα : MemLp α (2 * k) P)
    (hαm : StronglyMeasurable[m] α) (h0 : ∫ ω, Q ω ^ (2 * k) ∂P = 0)
    (hκ : ∀ l : ℕ, 1 ≤ l → l ≤ 2 * k →
      eLpNorm (P[fun ω => (Q ω - (α ω : ℂ)) ^ l | m]) ((2 * k : ENNReal) / l) P ≤
        ENNReal.ofReal ((l * τ) ^ l)) :
    eLpNorm α (2 * k) P ≤ ENNReal.ofReal (4 * Real.exp 1 * k * τ) ∧
      eLpNorm (P[fun ω => Q ω ^ k | m]) 2 P ≤ ENNReal.ofReal ((12 * k * τ) ^ k) := by
  classical
  set K : ℕ := 2 * k with hKdef
  have hK0 : K ≠ 0 := by omega
  have hK1 : 1 ≤ K := by omega
  have hKc : ((K : ℕ) : ℝ≥0∞) = 2 * (k : ℝ≥0∞) := by rw [hKdef]; push_cast; rfl
  rw [← hKc] at hQ hα hκ ⊢
  set D : Ω → ℂ := fun ω => Q ω - (α ω : ℂ) with hDdef
  have hD : MemLp D K P := hQ.sub hα.ofReal
  set κ : ℕ → Ω → ℂ := fun l => P[fun ω => D ω ^ l | m] with hκdef
  have hαs : StronglyMeasurable[mΩ] α := hαm.mono hm
  set t := eLpNorm α K P with htdef
  have ht : t ≠ ⊤ := hα.eLpNorm_lt_top.ne
  set T := t.toReal with hTdef
  have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
  have htT : t = ENNReal.ofReal T := (ENNReal.ofReal_toReal ht).symm
  -- κ₀ = 1
  have hκ0 : κ 0 = fun _ => (1 : ℂ) := by
    simp only [hκdef, pow_zero]; exact condExp_const hm (1 : ℂ)
  -- norm bounds for every κ_l, l ≤ K
  have hκb : ∀ l, l ≤ K → eLpNorm (κ l) ((K : ℝ≥0∞) / l) P ≤ ENNReal.ofReal ((l * τ) ^ l) := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with rfl | hl1
    · rw [hκ0, Nat.cast_zero, ENNReal.div_zero (by exact_mod_cast hK0),
        eLpNorm_const _ (by simp) (IsProbabilityMeasure.ne_zero _)]
      simp
    · exact hκ l hl1 hl
  -- the term `α^{i} • D^l` is in L^{K/(i+l)}
  have hterm : ∀ i l : ℕ, MemLp (fun ω => (α ω ^ i : ℝ) • D ω ^ l)
      ((K : ℝ≥0∞) / ((i + l : ℕ) : ℝ≥0∞)) P := by
    intro i l
    haveI := holderTriple K i l hK0
    exact (pow_memLp hK0 hD l).1.smul (pow_memLp hK0 hα i).1
  -- pull-out property
  have hpull : ∀ i l : ℕ, i + l ≤ K →
      P[fun ω => (α ω ^ i : ℝ) • D ω ^ l | m] =ᵐ[P] fun ω => (α ω ^ i : ℝ) • κ l ω := by
    intro i l hil
    have hint : Integrable (fun ω => (α ω ^ i : ℝ) • D ω ^ l) P := by
      refine (hterm i l).integrable ?_
      rw [ENNReal.le_div_iff_mul_le (Or.inr (by exact_mod_cast hK0))
        (Or.inr (ENNReal.natCast_ne_top _)), one_mul]
      exact_mod_cast hil
    have hDl : Integrable (fun ω => D ω ^ l) P := by
      refine (pow_memLp hK0 hD l).1.integrable ?_
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · rw [Nat.cast_zero, ENNReal.div_zero (by exact_mod_cast hK0)]; exact le_top
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hl.ne'))
        (Or.inr (ENNReal.natCast_ne_top _)), one_mul]
      exact_mod_cast (by omega : l ≤ K)
    exact condExp_smul_of_aestronglyMeasurable_left
      (StronglyMeasurable.aestronglyMeasurable (hαm.pow i)) hint hDl
  -- Hölder bound for `α^i • κ_l`
  have hholder : ∀ i l : ℕ, l ≤ K →
      eLpNorm (fun ω => (α ω ^ i : ℝ) • κ l ω) ((K : ℝ≥0∞) / ((i + l : ℕ) : ℝ≥0∞)) P ≤
        ENNReal.ofReal (T ^ i) * ENNReal.ofReal ((l * τ) ^ l) := by
    intro i l hl
    have hH := holderTriple K i l hK0
    have h := eLpNorm_smul_le_mul_eLpNorm (μ := P) (p := (K : ℝ≥0∞) / i)
      (q := (K : ℝ≥0∞) / l) (r := (K : ℝ≥0∞) / ((i + l : ℕ) : ℝ≥0∞)) (f := κ l)
      (φ := fun ω => α ω ^ i)
      (integrable_condExp (m := m) (μ := P) (f := fun ω => D ω ^ l)).aestronglyMeasurable
      (pow_memLp hK0 hα i).1.1 (hpqr := hH)
    calc eLpNorm (fun ω => (α ω ^ i : ℝ) • κ l ω) ((K : ℝ≥0∞) / ((i + l : ℕ) : ℝ≥0∞)) P
        ≤ eLpNorm (fun ω => α ω ^ i) ((K : ℝ≥0∞) / i) P *
            eLpNorm (κ l) ((K : ℝ≥0∞) / l) P := h
      _ ≤ ENNReal.ofReal (T ^ i) * ENNReal.ofReal ((l * τ) ^ l) := by
          rw [(pow_memLp hK0 hα i).2, ← htdef, htT, ENNReal.ofReal_pow hT0]
          gcongr
          exact hκb l hl
  ------------------------------------------------------------------ part 1
  have hpart1 : T ≤ 4 * Real.exp 1 * k * τ := by
    -- the expansion of `∫ Q^K = 0`
    have hexp : ∫ ω, Q ω ^ K ∂P = ∑ l ∈ Finset.range (K + 1),
        (K.choose l : ℂ) • ∫ ω, (α ω ^ (K - l) : ℝ) • κ l ω ∂P := by
      rw [show (fun ω => Q ω ^ K) = _ from binom_expand K Q α, integral_finsetSum]
      · refine Finset.sum_congr rfl fun l hl => ?_
        have hl' : l ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [integral_smul]
        congr 1
        rw [← integral_condExp hm]
        exact integral_congr_ae (hpull (K - l) l (by omega))
      · intro l hl
        have hl' : l ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        refine Integrable.smul (K.choose l : ℂ) ((hterm (K - l) l).integrable ?_)
        rw [Nat.sub_add_cancel hl', ENNReal.div_self (by exact_mod_cast hK0)
          (ENNReal.natCast_ne_top _)]
    rw [h0, Finset.sum_range_succ', hκ0] at hexp
    simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero] at hexp
    -- the `l = 0` term equals `t^K`
    have hI0 : (∫ ω, (α ω ^ K : ℝ) • (1 : ℂ) ∂P) = ((∫ ω, α ω ^ K ∂P : ℝ) : ℂ) := by
      simp only [Complex.real_smul, mul_one]; exact integral_ofReal
    have hαK : Integrable (fun ω => α ω ^ K) P := by
      have := (pow_memLp hK0 hα K).1
      rw [ENNReal.div_self (by exact_mod_cast hK0) (ENNReal.natCast_ne_top _)] at this
      exact memLp_one_iff_integrable.mp this
    have hEven : Even K := ⟨k, by omega⟩
    have hαK0 : ∀ ω, 0 ≤ α ω ^ K := fun ω => hEven.pow_nonneg _
    have hint0 : ∫ ω, α ω ^ K ∂P = T ^ K := by
      have h1 := (pow_memLp hK0 hα K).2
      rw [ENNReal.div_self (by exact_mod_cast hK0) (ENNReal.natCast_ne_top _),
        eLpNorm_one_eq_lintegral_enorm] at h1
      have h2 : ∫⁻ ω, ‖α ω ^ K‖ₑ ∂P = ENNReal.ofReal (∫ ω, α ω ^ K ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal hαK (Filter.Eventually.of_forall hαK0)]
        exact lintegral_congr fun ω => Real.enorm_eq_ofReal (hαK0 ω)
      rw [h2, ← htdef, htT, ← ENNReal.ofReal_pow hT0] at h1
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hαK0) (by positivity)).mp h1
    rw [hI0, hint0] at hexp
    -- `T^K ≤ ∑_{l ≥ 1} C(K,l) T^{K-l} (lτ)^l`
    have hineq : T ^ K ≤ ∑ l ∈ Finset.range K,
        (K.choose (l + 1) : ℝ) * (T ^ (K - (l + 1)) * ((l + 1 : ℕ) * τ) ^ (l + 1)) := by
      have heq : ((T ^ K : ℝ) : ℂ) = -∑ l ∈ Finset.range K, (K.choose (l + 1) : ℂ) •
          ∫ ω, (α ω ^ (K - (l + 1)) : ℝ) • κ (l + 1) ω ∂P := by
        rw [eq_neg_iff_add_eq_zero, add_comm]; exact hexp.symm
      have hn : ‖((T ^ K : ℝ) : ℂ)‖ = T ^ K := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [← hn, heq, norm_neg]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
      have hl' : l + 1 ≤ K := Finset.mem_range.mp hl
      rw [norm_smul, Complex.norm_natCast]
      gcongr
      -- `‖∫ α^{K-l} κ_l‖ ≤ ‖α^{K-l} κ_l‖_1 ≤ T^{K-l} (lτ)^l`
      have hb := hholder (K - (l + 1)) (l + 1) hl'
      rw [Nat.sub_add_cancel hl', ENNReal.div_self (by exact_mod_cast hK0)
        (ENNReal.natCast_ne_top _), eLpNorm_one_eq_lintegral_enorm] at hb
      have h3 := (enorm_integral_le_lintegral_enorm
        (fun ω => (α ω ^ (K - (l + 1)) : ℝ) • κ (l + 1) ω) (μ := P)).trans hb
      rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm] at h3
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h3
    -- reduce to the scalar lemma with `a = eKτ`
    have hscalar : T ^ K ≤ ∑ l ∈ Finset.range K,
        (Real.exp 1 * K * τ) ^ (l + 1) * T ^ (K - (l + 1)) := by
      refine hineq.trans (Finset.sum_le_sum fun l _ => ?_)
      have hc := choose_mul_pow_le K (l + 1)
      rw [mul_pow (Real.exp 1 * K) τ, mul_pow ((l + 1 : ℕ) : ℝ) τ]
      have hT' : 0 ≤ T ^ (K - (l + 1)) := pow_nonneg hT0 _
      have hτ' : 0 ≤ τ ^ (l + 1) := pow_nonneg hτ _
      calc (K.choose (l + 1) : ℝ) * (T ^ (K - (l + 1)) * (((l + 1 : ℕ) : ℝ) ^ (l + 1) * τ ^ (l + 1)))
          = ((K.choose (l + 1) : ℝ) * ((l + 1 : ℕ) : ℝ) ^ (l + 1)) * τ ^ (l + 1) *
              T ^ (K - (l + 1)) := by ring
        _ ≤ (Real.exp 1 * K) ^ (l + 1) * τ ^ (l + 1) * T ^ (K - (l + 1)) := by gcongr
    have := le_two_mul_of_pow_le hK1 hT0 (by positivity) hscalar
    rw [hKdef] at this; push_cast at this; linarith
  refine ⟨?_, ?_⟩
  · rw [htT]; exact ENNReal.ofReal_le_ofReal hpart1
  ------------------------------------------------------------------ part 2
  have hexp2 : P[fun ω => Q ω ^ k | m] =ᵐ[P] fun ω => ∑ l ∈ Finset.range (k + 1),
      (k.choose l : ℂ) • ((α ω ^ (k - l) : ℝ) • κ l ω) := by
    rw [show (fun ω => Q ω ^ k) = _ from binom_expand k Q α]
    have hsumfun : (fun ω => ∑ l ∈ Finset.range (k + 1), (k.choose l : ℂ) •
        ((α ω ^ (k - l) : ℝ) • (Q ω - (α ω : ℂ)) ^ l)) =
        ∑ l ∈ Finset.range (k + 1), fun ω => (k.choose l : ℂ) •
          ((α ω ^ (k - l) : ℝ) • D ω ^ l) := by
      funext ω; simp [Finset.sum_apply, hDdef]
    rw [hsumfun]
    have hintl : ∀ l ∈ Finset.range (k + 1), Integrable (fun ω => (k.choose l : ℂ) •
        ((α ω ^ (k - l) : ℝ) • D ω ^ l)) P := by
      intro l hl
      have hl' : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      refine Integrable.smul (k.choose l : ℂ) ((hterm (k - l) l).integrable ?_)
      rw [Nat.sub_add_cancel hl', ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast (by omega : k ≠ 0)))
        (Or.inr (ENNReal.natCast_ne_top _)), one_mul]
      exact_mod_cast (by omega : k ≤ K)
    refine (condExp_finsetSum hintl m).trans ?_
    have hfin : ∀ l ∈ Finset.range (k + 1), P[fun ω => (k.choose l : ℂ) •
        ((α ω ^ (k - l) : ℝ) • D ω ^ l) | m] =ᵐ[P]
        fun ω => (k.choose l : ℂ) • ((α ω ^ (k - l) : ℝ) • κ l ω) := by
      intro l hl
      have hl' : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      refine (condExp_smul (k.choose l : ℂ) _ m).trans ?_
      filter_upwards [hpull (k - l) l (by omega)] with ω hω
      simp only [Pi.smul_apply, hω]
    have hall := (Filter.eventually_all_finset (Finset.range (k + 1))).mpr hfin
    filter_upwards [hall] with ω hω
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun l hl => hω l hl
  rw [eLpNorm_congr_ae hexp2]
  have hKk : ∀ l, l ≤ k → ((K : ℝ≥0∞) / ((k - l + l : ℕ) : ℝ≥0∞)) = 2 := by
    intro l hl
    rw [Nat.sub_add_cancel hl, hKdef]; push_cast
    exact ENNReal.mul_div_cancel_right (by exact_mod_cast (by omega : k ≠ 0))
      (ENNReal.natCast_ne_top k)
  have hmeas : ∀ l ∈ Finset.range (k + 1), AEStronglyMeasurable
      (fun ω => (k.choose l : ℂ) • ((α ω ^ (k - l) : ℝ) • κ l ω)) P := by
    intro l _
    exact (((hαs.pow (k - l)).aestronglyMeasurable).smul
      (integrable_condExp (m := m) (μ := P) (f := fun ω => D ω ^ l)).aestronglyMeasurable).const_smul
        (k.choose l : ℂ)
  have hsumeq : (fun ω => ∑ l ∈ Finset.range (k + 1),
      (k.choose l : ℂ) • ((α ω ^ (k - l) : ℝ) • κ l ω)) =
      ∑ l ∈ Finset.range (k + 1), fun ω => (k.choose l : ℂ) • ((α ω ^ (k - l) : ℝ) • κ l ω) := by
    funext ω; rw [Finset.sum_apply]
  rw [hsumeq]
  calc eLpNorm (∑ l ∈ Finset.range (k + 1),
        fun ω => (k.choose l : ℂ) • ((α ω ^ (k - l) : ℝ) • κ l ω)) 2 P
      ≤ ∑ l ∈ Finset.range (k + 1),
          eLpNorm (fun ω => (k.choose l : ℂ) • ((α ω ^ (k - l) : ℝ) • κ l ω)) 2 P :=
        eLpNorm_sum_le (f := fun l ω => (k.choose l : ℂ) • ((α ω ^ (k - l) : ℝ) • κ l ω))
          hmeas (by norm_num)
    _ ≤ ∑ l ∈ Finset.range (k + 1),
          ENNReal.ofReal ((k.choose l : ℝ) * (T ^ (k - l) * (k * τ) ^ l)) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl' : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hfun : (fun ω => (k.choose l : ℂ) • ((α ω ^ (k - l) : ℝ) • κ l ω)) =
            (k.choose l : ℂ) • fun ω => (α ω ^ (k - l) : ℝ) • κ l ω := rfl
        rw [hfun, eLpNorm_const_smul]
        have hb := hholder (k - l) l (by omega)
        rw [hKk l hl'] at hb
        rw [ENNReal.ofReal_mul (by positivity), ← ofReal_norm, Complex.norm_natCast]
        gcongr
        refine hb.trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        gcongr
    _ = ENNReal.ofReal ((T + k * τ) ^ k) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => by positivity), add_comm T, add_pow]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ ≤ ENNReal.ofReal ((12 * k * τ) ^ k) := by
        apply ENNReal.ofReal_le_ofReal
        apply pow_le_pow_left₀ (by positivity)
        have he : Real.exp 1 < 2.72 := by
          have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
        have hkτ : 0 ≤ (k : ℝ) * τ := by positivity
        nlinarith

end VSPSqrt.Lemma41Aux

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (k : ℕ) (hk : 1 ≤ k) (τ : ℝ) (hτ : 0 ≤ τ)
    (Q : Ω → ℂ) (α : Ω → ℝ) (hQ : MemLp Q (2 * k) P) (hα : MemLp α (2 * k) P)
    (hαm : StronglyMeasurable[m] α) (h0 : ∫ ω, Q ω ^ (2 * k) ∂P = 0)
    (hκ : ∀ l : ℕ, 1 ≤ l → l ≤ 2 * k →
      eLpNorm (P[fun ω => (Q ω - (α ω : ℂ)) ^ l | m]) ((2 * k : ENNReal) / l) P ≤
        ENNReal.ofReal ((l * τ) ^ l)) :
    eLpNorm α (2 * k) P ≤ ENNReal.ofReal (4 * Real.exp 1 * k * τ) ∧
      eLpNorm (P[fun ω => Q ω ^ k | m]) 2 P ≤ ENNReal.ofReal ((12 * k * τ) ^ k) :=
  @VSPSqrt.Lemma41Aux.main Ω m mΩ P _ hm k hk τ hτ Q α hQ hα hαm h0 hκ
