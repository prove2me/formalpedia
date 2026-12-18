-- Prove2me | solution 1 for OptDQI.theorem_IV_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:59:09.400491+00:00
-- url     : https://prove2.me/submissions/e5896825-681a-48b4-be34-6dfda20b2d51

import Mathlib
import Definitions.hex_c7.hex_f4.Def_OptDQI_XP
import Theorems.hex_aa.hex_4a.Thm_OptDQI_eq_A9
import Theorems.hex_7f.hex_f3.Thm_OptDQI_eq_A11

open OptDQI
namespace IV7Aux

open MeasureTheory ProbabilityTheory

/-- Hoeffding's lemma for a Bernoulli(`p`) variable: `1 - p + p e^l ≤ e^{lp + l²/8}`. -/
lemma bern_hoeffding (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : ℝ) :
    1 - p + p * Real.exp l ≤ Real.exp (l * p + l ^ 2 / 8) := by
  set μ : Measure ℝ := ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1
    with hμ
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [hμ, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hp0]
    simp
  have hint : ∀ f : ℝ → ℝ, Continuous f → ∫ x, f x ∂μ = (1 - p) * f 0 + p * f 1 := by
    intro f hf
    rw [hμ, integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
      integral_dirac]
    · simp [ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ 1 - p), ENNReal.toReal_ofReal hp0]
    · exact (integrable_dirac enorm_lt_top).smul_measure (by simp)
    · exact (integrable_dirac enorm_lt_top).smul_measure (by simp)
  have hb : ∀ᵐ ω ∂μ, ω ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hμ, ae_add_measure_iff]
    constructor
    · exact Measure.ae_smul_measure ((ae_dirac_iff (measurableSet_Icc)).mpr (by simp)) _
    · exact Measure.ae_smul_measure ((ae_dirac_iff (measurableSet_Icc)).mpr (by simp)) _
  have hsub := hasSubgaussianMGF_of_mem_Icc (X := id) (μ := μ) aemeasurable_id hb
  have hmean : μ[id] = p := by
    have := hint id continuous_id
    simp only [id] at this ⊢
    rw [this]; ring
  have h := hsub.mgf_le l
  unfold mgf at h
  rw [hmean] at h
  rw [hint (fun x => Real.exp (l * (id x - p))) (by fun_prop)] at h
  simp only [id] at h
  have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) = (1 / 4 : NNReal) := by
    rw [sub_zero, nnnorm_one]; norm_num
  rw [hc] at h
  push_cast at h
  have e1 : Real.exp (l * p + l ^ 2 / 8) = Real.exp (l * p) * Real.exp (l ^ 2 / 8) := by
    rw [← Real.exp_add]
  have e2 : (1 - p) * Real.exp (l * (0 - p)) + p * Real.exp (l * (1 - p)) =
      Real.exp (-(l * p)) * (1 - p + p * Real.exp l) := by
    rw [show l * (0 - p) = -(l * p) by ring, show l * (1 - p) = -(l * p) + l by ring, Real.exp_add]
    ring
  rw [e2] at h
  rw [e1]
  have hpos : 0 < Real.exp (l * p) := Real.exp_pos _
  have hinv : Real.exp (l * p) * Real.exp (-(l * p)) = 1 := by
    rw [← Real.exp_add]; simp
  calc 1 - p + p * Real.exp l = Real.exp (l * p) * (Real.exp (-(l * p)) * (1 - p + p * Real.exp l)) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ Real.exp (l * p) * Real.exp (1 / 4 * l ^ 2 / 2) := mul_le_mul_of_nonneg_left h hpos.le
    _ = Real.exp (l * p) * Real.exp (l ^ 2 / 8) := by ring_nf


open Classical in
/-- The exponential-moment (Chernoff) bound for the Poisson-binomial tail. -/
lemma chernoff {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (t : ℕ) (l : ℝ)
    (hl : 0 ≤ l) :
    atLeastProb p t ≤ Real.exp (-(l * t)) * ∏ i, (1 - p i + p i * Real.exp l) := by
  unfold atLeastProb
  have hw : ∀ A : Finset (Fin m), 0 ≤ CommitteeVoting.SingleVoter.pbWeight p Finset.univ A := by
    intro A
    unfold CommitteeVoting.SingleVoter.pbWeight
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun i _ => (hp i).1)
    · exact Finset.prod_nonneg (fun i _ => by linarith [(hp i).2])
  have hprod : ∏ i, (1 - p i + p i * Real.exp l) =
      ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
        CommitteeVoting.SingleVoter.pbWeight p Finset.univ A * Real.exp (l * A.card) := by
    rw [show (fun i => 1 - p i + p i * Real.exp l) = (fun i => p i * Real.exp l + (1 - p i)) from
      funext (fun i => by ring)]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    unfold CommitteeVoting.SingleVoter.pbWeight
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_nat_mul]
    ring_nf
  rw [hprod, Finset.mul_sum]
  calc ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun A => t ≤ A.card),
        CommitteeVoting.SingleVoter.pbWeight p Finset.univ A
      ≤ ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun A => t ≤ A.card),
          Real.exp (-(l * t)) *
            (CommitteeVoting.SingleVoter.pbWeight p Finset.univ A * Real.exp (l * A.card)) := by
        refine Finset.sum_le_sum (fun A hA => ?_)
        rw [Finset.mem_filter] at hA
        have h1 : 1 ≤ Real.exp (-(l * t)) * Real.exp (l * A.card) := by
          rw [← Real.exp_add]
          apply Real.one_le_exp
          have : (t : ℝ) ≤ A.card := by exact_mod_cast hA.2
          nlinarith
        have := hw A
        nlinarith
    _ ≤ ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
          Real.exp (-(l * t)) *
            (CommitteeVoting.SingleVoter.pbWeight p Finset.univ A * Real.exp (l * A.card)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro A _ _
        have := hw A
        positivity

/-- Hoeffding's inequality for the Poisson-binomial tail. -/
lemma hoeffding_pb {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (t : ℕ)
    (ht : ∑ i, p i ≤ t) :
    atLeastProb p t ≤ Real.exp (-(2 * (t - ∑ i, p i) ^ 2 / m)) := by
  set E := ∑ i, p i with hE
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set l := 4 * (t - E) / m with hl
  have hl0 : 0 ≤ l := by rw [hl]; apply div_nonneg _ hm'.le; linarith
  have h1 := chernoff p hp t l hl0
  have h2 : ∏ i, (1 - p i + p i * Real.exp l) ≤ ∏ i, Real.exp (l * p i + l ^ 2 / 8) := by
    apply Finset.prod_le_prod
    · intro i _
      have := (hp i).2
      have := (hp i).1
      have := Real.exp_pos l
      nlinarith
    · intro i _
      exact bern_hoeffding (p i) (hp i).1 (hp i).2 l
  rw [← Real.exp_sum] at h2
  have h3 : Real.exp (-(l * t)) * Real.exp (∑ i, (l * p i + l ^ 2 / 8)) =
      Real.exp (-(2 * (t - E) ^ 2 / m)) := by
    rw [← Real.exp_add]
    congr 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← hE, hl]
    field_simp
    ring
  calc atLeastProb p t ≤ Real.exp (-(l * t)) * ∏ i, (1 - p i + p i * Real.exp l) := h1
    _ ≤ Real.exp (-(l * t)) * Real.exp (∑ i, (l * p i + l ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = _ := h3

/-! ### The overlap with a twisted target -/

lemma ncard_affine_eq {k : ℕ} (L : V k ≃ₗ[ZMod 2] V k) (C : AffineSubspace (ZMod 2) (V k)) (T : Set (V k)) :
    (((C.map L.symm.toLinearMap.toAffineMap : AffineSubspace (ZMod 2) (V k)) : Set (V k)) ∩ T).ncard =
      (((C : Set (V k))) ∩ L '' T).ncard := by
  rw [AffineSubspace.coe_map]
  have : (L.symm.toLinearMap.toAffineMap : V k → V k) '' (C : Set (V k)) ∩ T =
      (L.symm : V k → V k) '' ((C : Set (V k)) ∩ L '' T) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_image, LinearMap.coe_toAffineMap,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, hT⟩
      exact ⟨c, ⟨hc, L.symm c, hT, by simp⟩, rfl⟩
    · rintro ⟨c, ⟨hc, u, hu, rfl⟩, rfl⟩
      exact ⟨⟨L u, hc, rfl⟩, by simpa using hu⟩
  rw [this, Set.ncard_image_of_injective _ L.symm.injective]

lemma xpOverlap_twist (k : ℕ) (L : V k ≃ₗ[ZMod 2] V k) (s : ℕ) :
    xpOverlap k (twistedTarget k L) s = xpOverlap k (Sset k) s := by
  unfold xpOverlap
  congr 1
  ext r
  constructor
  · rintro ⟨C, hC, hd, rfl⟩
    refine ⟨C.map L.symm.toLinearMap.toAffineMap, ?_, ?_, ?_⟩
    · rw [AffineSubspace.coe_map]; exact hC.image _
    · rw [AffineSubspace.map_direction]
      rw [← hd]
      congr 1
      exact LinearEquiv.finrank_map_eq L.symm C.direction
    · unfold overlapFrac twistedTarget
      rw [ncard_affine_eq L C (Sset k)]
      congr 2
      rw [AffineSubspace.coe_map]
      exact (Set.ncard_image_of_injective _ (fun a b h => L.symm.injective h)).symm
  · rintro ⟨C, hC, hd, rfl⟩
    refine ⟨C.map L.toLinearMap.toAffineMap, ?_, ?_, ?_⟩
    · rw [AffineSubspace.coe_map]; exact hC.image _
    · rw [AffineSubspace.map_direction]
      rw [← hd]
      congr 1
      exact LinearEquiv.finrank_map_eq L C.direction
    · unfold overlapFrac twistedTarget
      rw [AffineSubspace.coe_map]
      have himg : (L.toLinearMap.toAffineMap : V k → V k) '' (C : Set (V k)) ∩ L '' Sset k =
          (L : V k → V k) '' ((C : Set (V k)) ∩ Sset k) := by
        rw [Set.image_inter L.injective]
        rfl
      rw [himg, Set.ncard_image_of_injective _ L.injective]
      congr 2
      exact (Set.ncard_image_of_injective _ (fun a b h => L.injective h)).symm

end IV7Aux

open IV7Aux in
/-- Theorem IV.7 (arXiv:2510.10967v2, p. 28; corrected: $k \ge 2$). There is a rate $R$ with
$|R - 1/10| \le 1/100$ such that, with $\mu = \mu_{DQI} = \tfrac12 + \sqrt{\tfrac R2 (1 - \tfrac R2)}$, for every
$k \ge 2$, $m = 2^{2k} - 1$ and $b = 2k$: for every choice of the twists $A_\alpha \in GL_{2k}(\mathbb F_2)$ and
every XP allocation $(s_\alpha)$ with $s_\alpha \le b$ and $\sum_\alpha s_\alpha \le nb$, $n = \lceil Rm\rceil + 1$
the number of coefficients of a polynomial of degree at most $\lceil Rm \rceil$ (Definition IV.5), a single trial
of XP — independent coins of success probabilities $P_\alpha[s_\alpha]$, the best overlap of an affine subspace of
codimension $s_\alpha$ with $A_\alpha S_k$ — satisfies at least $\lfloor \mu m \rfloor$ constraints with probability
at most $\exp(-0.02 m)$. Hence XP needs at least $\exp(0.02 m)$ trials. (At $k = 1$ the printed claim fails.) -/
theorem solution :
    ∃ R : ℝ, |R - 1 / 10| ≤ 1 / 100 ∧
      ∀ k : ℕ, 2 ≤ k →
        ∀ (L : Fin (tbtM k) → (V k ≃ₗ[ZMod 2] V k)) (s : Fin (tbtM k) → ℕ),
          IsXPAllocation k R s →
          atLeastProb (fun i => xpOverlap k (twistedTarget k (L i)) (s i))
              ⌊muDQI R * (tbtM k : ℝ)⌋₊ ≤
            Real.exp (-(2 / 100 : ℝ) * (tbtM k : ℝ)) := by
  refine ⟨1 / 10, by norm_num, ?_⟩
  intro k hk L s hs
  obtain ⟨hs1, hs2⟩ := hs
  -- the success probabilities are the (A9) table values
  have hp : (fun i => xpOverlap k (twistedTarget k (L i)) (s i)) =
      (fun i => overlapTableA9 k (s i)) := by
    funext i
    rw [xpOverlap_twist, eq_A9 k (s i) (by omega) (hs1 i)]
  rw [hp]
  have htab : ∀ s' : ℕ, 0 ≤ overlapTableA9 k s' ∧ overlapTableA9 k s' ≤ 1 := by
    intro s'
    unfold overlapTableA9
    have h1 : (1 : ℝ) / 2 ^ (k + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (2 : ℝ) ≤ 2 ^ (k + 1) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have h2 : (1 : ℝ) / 2 ^ (k - s' + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (2 : ℝ) ≤ 2 ^ (k - s' + 2) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k - s' + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have h3 : (0 : ℝ) ≤ 1 / 2 ^ (k - s' + 2) := by positivity
    have h4 : (0 : ℝ) ≤ 1 / 2 ^ (k + 1) := by positivity
    split_ifs <;> constructor <;> linarith
  -- the rate parameter
  have hmu : (7175 / 10000 : ℝ) ≤ muDQI (1 / 10) := by
    unfold muDQI
    have : (2175 / 10000 : ℝ) ≤ Real.sqrt (1 / 10 / 2 * (1 - 1 / 10 / 2)) := by
      rw [show (2175 / 10000 : ℝ) = Real.sqrt ((2175 / 10000) ^ 2) from
        (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  set E := ∑ i, overlapTableA9 k (s i) with hE
  set t := ⌊muDQI (1 / 10) * ((tbtM k) : ℝ)⌋₊ with ht
  have hm1 : 1 ≤ (tbtM k) := by
    rw [tbtM]
    have : 2 ^ 2 ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmR : (0 : ℝ) < (tbtM k) := by exact_mod_cast hm1
  -- the key estimate `E + (tbtM k)/10 ≤ t`
  have hkey : E + (tbtM k) / 10 ≤ t := by
    rcases (show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with hk2 | hk3 | hk4
    · -- k = 2: (tbtM k) = 15, budget 12
      have hm15 : ((tbtM k : ℕ) : ℝ) = 15 := by rw [hk2]; norm_num [tbtM]
      have hlin : ∀ s' : ℕ, s' ≤ 2 * k → overlapTableA9 k s' ≤ 3 / 8 + 5 / 24 * s' := by
        intro s' hs'
        rw [hk2] at hs' ⊢
        interval_cases s' <;> norm_num [overlapTableA9]
      have hceil : ⌈(1 / 10 : ℝ) * ((tbtM k) : ℝ)⌉₊ = 2 := by
        rw [hm15, Nat.ceil_eq_iff (by norm_num)]
        norm_num
      rw [hceil] at hs2
      have h12 : (2 + 1) * (2 * k) = 12 := by rw [hk2]
      rw [h12] at hs2
      have hsum : (∑ i, (s i : ℝ)) ≤ 12 := by exact_mod_cast hs2
      have hE' : E ≤ 65 / 8 := by
        calc E ≤ ∑ i, (3 / 8 + 5 / 24 * (s i : ℝ)) :=
              Finset.sum_le_sum (fun i _ => hlin (s i) (hs1 i))
          _ = ((tbtM k) : ℝ) * (3 / 8) + 5 / 24 * ∑ i, (s i : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
          _ ≤ 65 / 8 := by rw [hm15]; nlinarith
      have ht10 : 10 ≤ t := by
        rw [ht]
        apply Nat.le_floor
        rw [hm15]
        nlinarith
      have : (10 : ℝ) ≤ t := by exact_mod_cast ht10
      rw [hm15]
      linarith
    · -- k = 3: (tbtM k) = 63, budget 48
      have hm63 : ((tbtM k : ℕ) : ℝ) = 63 := by rw [hk3]; norm_num [tbtM]
      have hlin : ∀ s' : ℕ, s' ≤ 2 * k → overlapTableA9 k s' ≤ 7 / 16 + 9 / 64 * s' := by
        intro s' hs'
        rw [hk3] at hs' ⊢
        interval_cases s' <;> norm_num [overlapTableA9]
      have hceil : ⌈(1 / 10 : ℝ) * ((tbtM k) : ℝ)⌉₊ = 7 := by
        rw [hm63, Nat.ceil_eq_iff (by norm_num)]
        norm_num
      rw [hceil] at hs2
      have h48 : (7 + 1) * (2 * k) = 48 := by rw [hk3]
      rw [h48] at hs2
      have hsum : (∑ i, (s i : ℝ)) ≤ 48 := by exact_mod_cast hs2
      have hE' : E ≤ 549 / 16 := by
        calc E ≤ ∑ i, (7 / 16 + 9 / 64 * (s i : ℝ)) :=
              Finset.sum_le_sum (fun i _ => hlin (s i) (hs1 i))
          _ = ((tbtM k) : ℝ) * (7 / 16) + 9 / 64 * ∑ i, (s i : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
          _ ≤ 549 / 16 := by rw [hm63]; nlinarith
      have ht45 : 45 ≤ t := by
        rw [ht]
        apply Nat.le_floor
        rw [hm63]
        nlinarith
      have : (45 : ℝ) ≤ t := by exact_mod_cast ht45
      rw [hm63]
      linarith
    · -- k ≥ 4: Proposition (A11) with the budget rate `(⌈(tbtM k)/10⌉ + 1)/(tbtM k)`
      have hm255 : 255 ≤ (tbtM k) := by
        rw [tbtM]
        have : 2 ^ 8 ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hm255R : (255 : ℝ) ≤ (tbtM k) := by exact_mod_cast hm255
      set c := ⌈(1 / 10 : ℝ) * ((tbtM k) : ℝ)⌉₊ with hc
      have hc1 : (c : ℝ) < 1 / 10 * (tbtM k) + 1 := Nat.ceil_lt_add_one (by positivity)
      set R' : ℝ := ((c : ℝ) + 1) / (tbtM k) with hR'
      have hR'm : R' * (tbtM k) = c + 1 := by rw [hR']; field_simp
      have hR0 : 0 < R' := by rw [hR']; positivity
      have hR1 : R' < 1 := by
        rw [hR', div_lt_one hmR]
        linarith
      have hB : (((∑ i, s i : ℕ)) : ℝ) ≤ (2 * k : ℝ) * R' * (tbtM k) := by
        rw [mul_assoc, hR'm]
        have : ((∑ i, s i : ℕ) : ℝ) ≤ ((c + 1) * (2 * k) : ℕ) := by exact_mod_cast hs2
        push_cast at this ⊢
        linarith
      have hA11 := eq_A11 k (tbtM k) (by omega) hm1 R' hR0 hR1 s hs1 hB
      have hEm : E < 1 / 2 * (tbtM k) + (c + 1) := by
        have : (1 / 2 + R') * (tbtM k) = 1 / 2 * (tbtM k) + R' * (tbtM k) := by ring
        rw [this, hR'm] at hA11
        exact hA11
      have htm : muDQI (1 / 10) * (tbtM k) < t + 1 := Nat.lt_floor_add_one _
      nlinarith
  -- Hoeffding's inequality
  have hEt : E ≤ t := by
    have : (0 : ℝ) ≤ (tbtM k) / 10 := by positivity
    linarith
  have hH := hoeffding_pb hm1 (fun i => overlapTableA9 k (s i)) (fun i => htab (s i)) t hEt
  refine hH.trans (Real.exp_le_exp.mpr ?_)
  have hd : ((tbtM k) : ℝ) / 10 ≤ t - E := by linarith
  have hd0 : (0 : ℝ) ≤ (tbtM k) / 10 := by positivity
  have hsq : (((tbtM k) : ℝ) / 10) ^ 2 ≤ (t - E) ^ 2 := by nlinarith
  have hfin : (2 / 100 : ℝ) * (tbtM k) ≤ 2 * (t - E) ^ 2 / (tbtM k) := by
    rw [le_div_iff₀ hmR]
    nlinarith
  linarith
