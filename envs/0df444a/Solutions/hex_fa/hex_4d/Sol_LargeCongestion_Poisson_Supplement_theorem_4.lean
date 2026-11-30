-- Prove2me | solution 1 for LargeCongestion.Poisson.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:15:07.096374+00:00
-- url     : https://prove2.me/submissions/6f51e468-68ac-471e-8022-00163c3760c1

import Mathlib
import Definitions.hex_20.hex_30.Def_LargeCongestion_Poisson_Supplement_FinitePopulation
import Definitions.hex_06.hex_1d.Def_LargeCongestion_Poisson_Supplement_PoissonCongestion

open LargeCongestion
open LargeCongestion.Poisson
open LargeCongestion.Poisson.Supplement

open Filter
open scoped Topology

theorem solution {T : Type*} [Fintype T] [DecidableEq T]
    (A : T → Type*) [∀ t, Fintype (A t)] [∀ t, DecidableEq (A t)] [∀ t, Nonempty (A t)]
    (C : (Sigma A → ℕ) → Sigma A → ℝ) (hC : BoundedPopulationCosts C)
    (N : ℕ → ℕ) (τ : ∀ n, Fin (N n) → T) (u : ∀ n, Fin (N n) → ℝ)
    (hu : ∀ n, IsBernoulliGame (u n)) (d : T → ℝ) (hd : ∀ t, 0 < d t)
    (h14 : Condition14 N τ u d) (σ : ∀ n i, A (τ n i) → ℝ)
    (heq : ∀ n, (FinitePopulationGame.mk (τ n) (u n) C).IsNash (σ n)) :
    Bornology.IsBounded (Set.range (fun n => bMean (τ n) (u n) (σ n))) ∧
    ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ y : Sigma A → ℝ,
      Tendsto (fun n => bMean (τ (φ n)) (u (φ n)) (σ (φ n))) atTop (𝓝 y) →
      (poissonGame d C).IsEquilibrium (fun t a => y ⟨t, a⟩ / d t) := by
        obtain ⟨hN, hmax, hdem⟩ := h14
        have hprof : ∀ n, IsFiniteProfile (τ n) (σ n) := fun n => (heq n).1
        have hσle : ∀ n i a, σ n i a ≤ 1 := by
          intro n i a
          rw [← (hprof n).2 i]
          exact Finset.single_le_sum (fun b _ => (hprof n).1 i b) (Finset.mem_univ a)
        have hsel : ∀ (s t : T) (a' : A s) (x : ℝ),
            (∑ a : A t, if (⟨s, a'⟩ : Sigma A) = ⟨t, a⟩ then x else 0) = if s = t then x else 0 := by
          intro s t a' x
          by_cases h : s = t
          · subst h
            simp
          · rw [if_neg h]
            apply Finset.sum_eq_zero
            intro a _
            rw [if_neg]
            intro h'
            exact h (Sigma.mk.inj_iff.mp h').1
        have hsumMean : ∀ n t, ∑ a : A t, bMean (τ n) (u n) (σ n) ⟨t, a⟩ = demand (τ n) (u n) t := by
          intro n t
          unfold bMean demand
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
          simp_rw [hsel]
          by_cases h : τ n i = t
          · simp only [h, if_true]
            rw [← Finset.mul_sum, (hprof n).2 i, mul_one]
          · simp [h]
        have hmean_nn : ∀ n p, 0 ≤ bMean (τ n) (u n) (σ n) p := by
          intro n p
          unfold bMean
          apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro a _
          split_ifs
          · exact mul_nonneg (hu n i).1.le ((hprof n).1 i a)
          · exact le_refl _
        have hmean_le : ∀ n (p : Sigma A), bMean (τ n) (u n) (σ n) p ≤ demand (τ n) (u n) p.1 := by
          intro n p
          rw [← hsumMean n p.1]
          exact Finset.single_le_sum (f := fun a => bMean (τ n) (u n) (σ n) ⟨p.1, a⟩)
            (fun b _ => hmean_nn n _) (Finset.mem_univ p.2)
        constructor
        · obtain ⟨M, hM⟩ : ∃ M, ∀ n t, demand (τ n) (u n) t ≤ M := by
            have : ∀ t, BddAbove (Set.range fun n => demand (τ n) (u n) t) :=
              fun t => (hdem t).bddAbove_range
            choose M hM using this
            refine ⟨∑ t, M t, fun n t => ?_⟩
            have h1 : demand (τ n) (u n) t ≤ M t := hM t ⟨n, rfl⟩
            have h2 : M t ≤ ∑ t, M t := by
              apply Finset.single_le_sum (f := M) _ (Finset.mem_univ t)
              intro s _
              have := hM s ⟨0, rfl⟩
              have h0 : 0 ≤ demand (τ 0) (u 0) s := by
                unfold demand
                apply Finset.sum_nonneg; intro i _; split_ifs
                · exact (hu 0 i).1.le
                · exact le_refl _
              linarith
            linarith
          rw [Metric.isBounded_iff_subset_closedBall 0]
          refine ⟨max M 0, ?_⟩
          rintro _ ⟨n, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 (fun p => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (hmean_nn n p)]
          exact le_trans (hmean_le n p) (le_trans (hM n _) (le_max_left _ _))
        · intro φ hφ y hy
          have hyp : ∀ p, Tendsto (fun n => bMean (τ (φ n)) (u (φ n)) (σ (φ n)) p) atTop (𝓝 (y p)) :=
            fun p => (continuous_apply p).continuousAt.tendsto.comp hy
          have hy_nn : ∀ p, 0 ≤ y p := fun p =>
            ge_of_tendsto (hyp p) (Eventually.of_forall fun n => hmean_nn _ p)
          have hysum : ∀ t, ∑ a : A t, y ⟨t, a⟩ = d t := by
            intro t
            have h1 := tendsto_finsetSum (Finset.univ : Finset (A t)) (fun a _ => hyp ⟨t, a⟩)
            simp_rw [hsumMean] at h1
            exact tendsto_nhds_unique h1 ((hdem t).comp hφ.tendsto_atTop)
          have htype : IsTypeProfile (fun t a => y ⟨t, a⟩ / d t) := by
            refine ⟨fun t a => div_nonneg (hy_nn _) (hd t).le, fun t => ?_⟩
            rw [← Finset.sum_div, hysum t, div_self (hd t).ne']
          -- Poisson facts
          have pmf_nn : ∀ x k, 0 ≤ poissonPmf x k := fun x k => by
            unfold poissonPmf; exact MeasureTheory.measureReal_nonneg
          have pmf_sum : ∀ x, 0 ≤ x → HasSum (poissonPmf x) 1 := by
            intro x hx
            have := ProbabilityTheory.poissonPMFRealSum x.toNNReal
            simp only [Real.coe_toNNReal x hx] at this
            convert this using 1
            funext k; exact poissonPmf_eq hx k
          have pmf_succ : ∀ x, 0 ≤ x → ∀ k : ℕ,
              ((k : ℝ) + 1) * poissonPmf x (k + 1) = x * poissonPmf x k := by
            intro x hx k
            rw [poissonPmf_eq hx, poissonPmf_eq hx, Nat.factorial_succ]
            push_cast
            field_simp
            ring
          have pmf_mean : ∀ x, 0 ≤ x → HasSum (fun k : ℕ => (k : ℝ) * poissonPmf x k) x := by
            intro x hx
            rw [← hasSum_nat_add_iff' 1]
            simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
            push_cast
            simp_rw [pmf_succ x hx]
            have h := (pmf_sum x hx).mul_left x
            rw [mul_one] at h
            exact h
          -- products of summable nonnegative families over pi types
          have prodHasSumT : ∀ (f : T → ℕ → ℝ) (s : T → ℝ), (∀ i k, 0 ≤ f i k) →
              (∀ i, HasSum (f i) (s i)) → HasSum (fun k : T → ℕ => ∏ i, f i (k i)) (∏ i, s i) := by
            intro f s hf hs
            apply hasSum_of_isLUB_of_nonneg _ (fun k => Finset.prod_nonneg fun i _ => hf i (k i))
            constructor
            · rintro _ ⟨F, rfl⟩
              set M := F.sup (fun k => Finset.univ.sup k) + 1 with hM
              have hsub : F ⊆ Fintype.piFinset (fun _ => Finset.range M) := by
                intro k hk; rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_range]
                have h1 : k i ≤ Finset.univ.sup k := Finset.le_sup (f := k) (Finset.mem_univ i)
                have h2 : Finset.univ.sup k ≤ F.sup (fun k => Finset.univ.sup k) :=
                  Finset.le_sup (f := fun k => Finset.univ.sup k) hk
                omega
              calc ∑ k ∈ F, ∏ i, f i (k i)
                  ≤ ∑ k ∈ Fintype.piFinset (fun _ => Finset.range M), ∏ i, f i (k i) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub
                      (fun k _ _ => Finset.prod_nonneg fun i _ => hf i (k i))
                _ = ∏ i, ∑ j ∈ Finset.range M, f i j := (Finset.prod_univ_sum _ _).symm
                _ ≤ ∏ i, s i := Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun j _ => hf i j)
                    (fun i _ => sum_le_hasSum _ (fun j _ => hf i j) (hs i))
            · intro b hb
              have hlim : Tendsto (fun M => ∏ i, ∑ j ∈ Finset.range M, f i j) atTop (𝓝 (∏ i, s i)) :=
                tendsto_finsetProd _ (fun i _ => (hs i).tendsto_sum_nat)
              apply le_of_tendsto' hlim
              intro M
              rw [Finset.prod_univ_sum]
              exact hb ⟨_, rfl⟩
          have prodHasSumK : ∀ (f : Sigma A → ℕ → ℝ) (s : Sigma A → ℝ), (∀ i k, 0 ≤ f i k) →
              (∀ i, HasSum (f i) (s i)) → HasSum (fun k : Sigma A → ℕ => ∏ i, f i (k i)) (∏ i, s i) := by
            intro f s hf hs
            apply hasSum_of_isLUB_of_nonneg _ (fun k => Finset.prod_nonneg fun i _ => hf i (k i))
            constructor
            · rintro _ ⟨F, rfl⟩
              set M := F.sup (fun k => Finset.univ.sup k) + 1 with hM
              have hsub : F ⊆ Fintype.piFinset (fun _ => Finset.range M) := by
                intro k hk; rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_range]
                have h1 : k i ≤ Finset.univ.sup k := Finset.le_sup (f := k) (Finset.mem_univ i)
                have h2 : Finset.univ.sup k ≤ F.sup (fun k => Finset.univ.sup k) :=
                  Finset.le_sup (f := fun k => Finset.univ.sup k) hk
                omega
              calc ∑ k ∈ F, ∏ i, f i (k i)
                  ≤ ∑ k ∈ Fintype.piFinset (fun _ => Finset.range M), ∏ i, f i (k i) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub
                      (fun k _ _ => Finset.prod_nonneg fun i _ => hf i (k i))
                _ = ∏ i, ∑ j ∈ Finset.range M, f i j := (Finset.prod_univ_sum _ _).symm
                _ ≤ ∏ i, s i := Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun j _ => hf i j)
                    (fun i _ => sum_le_hasSum _ (fun j _ => hf i j) (hs i))
            · intro b hb
              have hlim : Tendsto (fun M => ∏ i, ∑ j ∈ Finset.range M, f i j) atTop (𝓝 (∏ i, s i)) :=
                tendsto_finsetProd _ (fun i _ => (hs i).tendsto_sum_nat)
              apply le_of_tendsto' hlim
              intro M
              rw [Finset.prod_univ_sum]
              exact hb ⟨_, rfl⟩
          set q : ∀ t, A t → ℝ := fun t a => y ⟨t, a⟩ / d t with hq
          have hyq : ∀ t a, y ⟨t, a⟩ = d t * q t a := by
            intro t a; simp only [hq]; field_simp [(hd t).ne']
          have hmeanPop : ∀ t, populationMean (poissonPopulation d) t = d t := by
            intro t
            unfold populationMean poissonPopulation
            have h := prodHasSumT (fun s k => (if s = t then (k:ℝ) else 1) * poissonPmf (d s) k)
              (fun s => if s = t then d s else 1)
              (fun s k => mul_nonneg (by split_ifs <;> positivity) (pmf_nn _ _)) (fun s => by
                by_cases h : s = t
                · simp only [h, if_true]; exact pmf_mean _ (hd t).le
                · simp only [h, if_false, one_mul]; exact pmf_sum _ (hd s).le)
            simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true] at h
            exact h.tsum_eq
          have hpalm : ∀ t n, palm (poissonPopulation d) t n = poissonPopulation d n := by
            intro t n
            rw [palm, hmeanPop]
            unfold poissonPopulation
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t),
              ← Finset.mul_prod_erase _ (fun s => poissonPmf (d s) (n s)) (Finset.mem_univ t)]
            have hR : ∏ s ∈ Finset.univ.erase t, poissonPmf (d s) (Function.update n t (n t + 1) s) =
                ∏ s ∈ Finset.univ.erase t, poissonPmf (d s) (n s) :=
              Finset.prod_congr rfl (fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)])
            rw [hR, Function.update_self]
            have := pmf_succ (d t) (hd t).le (n t)
            field_simp [(hd t).ne']
            rw [this]; ring
          have hflow : ∀ t (n : Sigma A → ℕ), populationFlowPmf (palm (poissonPopulation d) t) q n =
              ∏ p, poissonPmf (y p) (n p) := by
            intro t n
            have hq_nn : ∀ s a, 0 ≤ q s a := fun s a => div_nonneg (hy_nn _) (hd s).le
            unfold populationFlowPmf
            rw [hpalm]
            unfold poissonPopulation
            rw [← Finset.prod_mul_distrib, Fintype.prod_sigma]
            apply Finset.prod_congr rfl
            intro s _
            simp_rw [hyq]
            rw [poissonPmf_eq (hd s).le, Finset.prod_congr rfl
              (fun a _ => poissonPmf_eq (mul_nonneg (hd s).le (hq_nn s a)) (n ⟨s, a⟩))]
            have hterm : ∀ a : A s, Real.exp (-(d s * q s a)) * (d s * q s a) ^ (n ⟨s, a⟩) /
                ((n ⟨s, a⟩).factorial : ℝ) = Real.exp (-(d s * q s a)) * (d s ^ (n ⟨s, a⟩) *
                (q s a ^ (n ⟨s, a⟩) / ((n ⟨s, a⟩).factorial : ℝ))) := by
              intro a; rw [mul_pow]; ring
            rw [Finset.prod_congr rfl (fun a _ => hterm a), Finset.prod_mul_distrib,
              Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_pow_eq_pow_sum]
            have hsq : ∑ a : A s, -(d s * q s a) = -d s := by
              rw [Finset.sum_neg_distrib, ← Finset.mul_sum, htype.2 s, mul_one]
            rw [hsq]
            have hfac : ((typeCounts n s).factorial : ℝ) ≠ 0 := by positivity
            unfold typeCounts at hfac ⊢
            field_simp
          obtain ⟨B, hB⟩ := hC
          have hPy : HasSum (fun k : Sigma A → ℕ => ∏ p, poissonPmf (y p) (k p)) 1 := by
            have := prodHasSumK (fun p => poissonPmf (y p)) (fun _ => 1) (fun _ _ => pmf_nn _ _)
              (fun p => pmf_sum _ (hy_nn p))
            simpa using this
          have hsumm : ∀ p, Summable (fun k : Sigma A → ℕ => (∏ p, poissonPmf (y p) (k p)) * C k p) := by
            intro p
            refine Summable.of_norm_bounded (hPy.summable.mul_right B) (fun k => ?_)
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => pmf_nn _ _)]
            exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hB k p)
              (Finset.prod_nonneg fun _ _ => pmf_nn _ _)
          set m : ℕ → Sigma A → ℝ := fun n => bMean (τ (φ n)) (u (φ n)) (σ (φ n)) with hm
          have hfac_le : ∀ (x X : ℝ), 0 ≤ x → x ≤ X → ∀ j : ℕ,
              poissonPmf x j ≤ Real.exp X * poissonPmf X j := by
            intro x X hx hxX j
            have hX : 0 ≤ X := le_trans hx hxX
            rw [poissonPmf_eq hx, poissonPmf_eq hX]
            have he : Real.exp X * Real.exp (-X) = 1 := by rw [← Real.exp_add]; simp
            calc Real.exp (-x) * x ^ j / (j.factorial : ℝ) ≤ 1 * X ^ j / (j.factorial : ℝ) := by
                  gcongr
                  exact Real.exp_le_one_iff.mpr (by linarith)
              _ = Real.exp X * (Real.exp (-X) * X ^ j / (j.factorial : ℝ)) := by
                  rw [one_mul, ← mul_div_assoc, ← mul_assoc, he, one_mul]
          have hcont : ∀ p0, Tendsto (fun n => ∑' k : Sigma A → ℕ, (∏ p, poissonPmf (m n p) (k p)) * C k p0)
              atTop (𝓝 (∑' k : Sigma A → ℕ, (∏ p, poissonPmf (y p) (k p)) * C k p0)) := by
            intro p0
            have hbsum := prodHasSumK (fun p j => Real.exp (y p + 1) * poissonPmf (y p + 1) j)
              (fun p => Real.exp (y p + 1) * 1)
              (fun p j => mul_nonneg (Real.exp_pos _).le (pmf_nn _ _))
              (fun p => (pmf_sum _ (by linarith [hy_nn p])).mul_left _)
            have hbs : Summable (fun k : Sigma A → ℕ =>
                B * ∏ p, Real.exp (y p + 1) * poissonPmf (y p + 1) (k p)) :=
              hbsum.summable.mul_left B
            refine tendsto_tsum_of_dominated_convergence hbs ?_ ?_
            · intro k
              apply Tendsto.mul_const
              apply tendsto_finsetProd
              intro p _
              have hc : Continuous (fun x : ℝ => Real.exp (-x) * x ^ (k p) / ((k p).factorial : ℝ)) := by
                fun_prop
              have h1 := (hc.tendsto (y p)).comp (hyp p)
              rw [poissonPmf_eq (hy_nn p)]
              refine h1.congr (fun n => ?_)
              simp only [Function.comp_apply, hm]
              rw [poissonPmf_eq (hmean_nn _ p)]
            · have hev : ∀ᶠ n in atTop, ∀ p, m n p ≤ y p + 1 := by
                rw [Filter.eventually_all]
                intro p
                exact ((hyp p).eventually (gt_mem_nhds (by linarith : y p < y p + 1))).mono
                  (fun n hn => hn.le)
              filter_upwards [hev] with n hn
              intro k
              rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => pmf_nn _ _),
                mul_comm]
              have hBk : ‖C k p0‖ ≤ B := by simpa [Real.norm_eq_abs] using hB k p0
              apply mul_le_mul hBk _ (Finset.prod_nonneg fun _ _ => pmf_nn _ _)
                (le_trans (norm_nonneg _) hBk)
              apply Finset.prod_le_prod (fun _ _ => pmf_nn _ _)
              intro p _
              exact hfac_le _ _ (hmean_nn _ p) (hn p) _
          -- Bernoulli-to-Poisson approximation (the remaining core step)
          have happrox : ∀ (p : Sigma A) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ i : Fin (N (φ n)),
              |bExpect (τ (φ n)) (u (φ n)) (σ (φ n)) (fun ω => C (bOthers (τ (φ n)) i ω) p) -
                ∑' k : Sigma A → ℕ, (∏ p, poissonPmf (m n p) (k p)) * C k p| < ε := by
            have pmf_sumV : ∀ l : Sigma A → ℝ, (∀ p, 0 ≤ l p) →
                HasSum (fun z : Sigma A → ℕ => ∏ p, poissonPmf (l p) (z p)) 1 := fun l hl => by
              simpa using prodHasSumK (fun p => poissonPmf (l p)) (fun _ => 1) (fun _ _ => pmf_nn _ _)
                (fun p => pmf_sum _ (hl p))
            -- Poisson semigroup: Q_l ∘ Q_μ = Q_(l+μ) on bounded functions
            have hsemi : ∀ (B : ℝ) (l μ : Sigma A → ℝ), (∀ p, 0 ≤ l p) → (∀ p, 0 ≤ μ p) →
                ∀ g : (Sigma A → ℕ) → ℝ, (∀ k, |g k| ≤ B) → ∀ k,
                ∑' a, (∏ p, poissonPmf (l p) (a p)) * ∑' b, (∏ p, poissonPmf (μ p) (b p)) * g (k + a + b)
                = ∑' z, (∏ p, poissonPmf (l p + μ p) (z p)) * g (k + z) := by
              intro B
              intro l μ hl hμ g hg k
              have conv1 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ∀ n : ℕ,
                  ∑ c ∈ Finset.HasAntidiagonal.antidiagonal n, poissonPmf x c.1 * poissonPmf y c.2 = poissonPmf (x + y) n := by
                intro x y hx hy n
                rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => poissonPmf x i * poissonPmf y j),
                  poissonPmf_eq (add_nonneg hx hy), add_pow, Finset.mul_sum, Finset.sum_div]
                apply Finset.sum_congr rfl
                intro m hm
                have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
                rw [poissonPmf_eq hx, poissonPmf_eq hy, Nat.cast_choose ℝ hmn]
                rw [neg_add, Real.exp_add]
                have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
                have h2 : ((n - m).factorial : ℝ) ≠ 0 := by positivity
                have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
                field_simp
              have Pnn : ∀ (l : Sigma A → ℝ) (z : Sigma A → ℕ), 0 ≤ ∏ p, poissonPmf (l p) (z p) := fun l z =>
                Finset.prod_nonneg fun _ _ => pmf_nn _ _
              obtain ⟨F, hF⟩ : ∃ F : (Sigma A → ℕ) × (Sigma A → ℕ) → ℝ, F = fun c =>
                (∏ p, poissonPmf (l p) (c.1 p)) * (∏ p, poissonPmf (μ p) (c.2 p)) * g (k + (c.1 + c.2)) :=
                ⟨_, rfl⟩
              have hPP : Summable (fun c : (Sigma A → ℕ) × (Sigma A → ℕ) =>
                  (∏ p, poissonPmf (l p) (c.1 p)) * (∏ p, poissonPmf (μ p) (c.2 p))) :=
                Summable.mul_of_nonneg (f := fun z : Sigma A → ℕ => ∏ p, poissonPmf (l p) (z p))
                  (g := fun z : Sigma A → ℕ => ∏ p, poissonPmf (μ p) (z p)) (pmf_sumV l hl).summable
                  (pmf_sumV μ hμ).summable (fun z => Pnn l z) (fun z => Pnn μ z)
              have hFs : Summable F := by
                refine Summable.of_norm_bounded (hPP.mul_right B) (fun c => ?_)
                simp only [hF, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Pnn _ _)]
                exact mul_le_mul_of_nonneg_left (hg _) (mul_nonneg (Pnn _ _) (Pnn _ _))
              have hgs : ∀ (lam : Sigma A → ℝ), (∀ p, 0 ≤ lam p) → ∀ k', Summable (fun b : Sigma A → ℕ =>
                  (∏ p, poissonPmf (lam p) (b p)) * g (k' + b)) := by
                intro lam hlam k'
                refine Summable.of_norm_bounded ((pmf_sumV lam hlam).summable.mul_right B) (fun c => ?_)
                simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Pnn _ _)]
                exact mul_le_mul_of_nonneg_left (hg _) (Pnn _ _)
              have hL : ∑' a, (∏ p, poissonPmf (l p) (a p)) * ∑' b, (∏ p, poissonPmf (μ p) (b p)) * g (k + a + b)
                  = ∑' c, F c := by
                rw [hFs.tsum_prod']
                · apply tsum_congr; intro a
                  rw [← tsum_mul_left]
                  apply tsum_congr; intro b
                  simp only [hF, add_assoc]; ring
                · intro a
                  have := (hgs μ hμ (k + a)).mul_left (∏ p, poissonPmf (l p) (a p))
                  refine this.congr (fun b => ?_)
                  simp only [hF, add_assoc]; ring
              rw [hL]
              have hfib := hFs.hasSum.tsum_fiberwise (fun c => c.1 + c.2)
              rw [← hfib.tsum_eq]
              apply tsum_congr
              intro z
              let e : ↑((fun c : (Sigma A → ℕ) × (Sigma A → ℕ) => c.1 + c.2) ⁻¹' {z}) ≃
                  ∀ p, ↥(Finset.HasAntidiagonal.antidiagonal (z p)) :=
                { toFun := fun c => fun p => ⟨(c.1.1 p, c.1.2 p), Finset.HasAntidiagonal.mem_antidiagonal.mpr
                      (by have hc : c.1.1 + c.1.2 = z := c.2
                          exact congrFun hc p)⟩
                  invFun := fun x => ⟨(fun p => (x p).1.1, fun p => (x p).1.2), by
                      show (fun p => (x p).1.1) + (fun p => (x p).1.2) = z
                      funext p; exact Finset.HasAntidiagonal.mem_antidiagonal.mp (x p).2⟩
                  left_inv := fun c => by ext <;> rfl
                  right_inv := fun x => by funext p; rfl }
              have hcongr : ∀ x : (∀ p, ↥(Finset.HasAntidiagonal.antidiagonal (z p))),
                  F (e.symm x) = (∏ p, (poissonPmf (l p) (x p).1.1 * poissonPmf (μ p) (x p).1.2)) * g (k + z) := by
                intro x
                have hz : (fun p => (x p).1.1) + (fun p => (x p).1.2) = z :=
                  funext fun p => Finset.HasAntidiagonal.mem_antidiagonal.mp (x p).2
                simp only [hF, e, Equiv.coe_fn_symm_mk, Finset.prod_mul_distrib, hz]
              rw [← (e.symm).tsum_eq, tsum_congr hcongr, tsum_mul_right, tsum_fintype]
              congr 1
              rw [← Fintype.prod_sum (fun p (c : ↥(Finset.HasAntidiagonal.antidiagonal (z p))) =>
                poissonPmf (l p) c.1.1 * poissonPmf (μ p) c.1.2)]
              apply Finset.prod_congr rfl
              intro p _
              rw [← conv1 _ _ (hl p) (hμ p)]
              exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal (z p)) (fun c => poissonPmf (l p) c.1 * poissonPmf (μ p) c.2)
            have onestep : ∀ (B : ℝ) (r : Sigma A → ℝ), (∀ p, 0 ≤ r p) → ∑ p, r p ≤ 1 → ∀ g : (Sigma A → ℕ) → ℝ, (∀ k, |g k| ≤ B) → ∀ k,
                |((1 - ∑ p, r p) * g k + ∑ p, r p * g (k + Pi.single p 1)) -
                ∑' z, (∏ p, poissonPmf (r p) (z p)) * g (k + z)| ≤ 2 * B * (∑ p, r p) ^ 2 := by
              intro B r hr hr1 g hg k
              have hB : 0 ≤ B := le_trans (abs_nonneg _) (hg 0)
              set U := ∑ p, r p with hU
              have hU0 : 0 ≤ U := Finset.sum_nonneg fun p _ => hr p
              have hexp1 : 1 - U ≤ Real.exp (-U) := by linarith [Real.add_one_le_exp (-U)]
              have hexp2 : Real.exp (-U) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
              set P : ((Sigma A) → ℕ) → ℝ := fun z => ∏ p, poissonPmf (r p) (z p) with hP
              have hPs : HasSum P 1 := pmf_sumV r hr
              have hP0 : P 0 = Real.exp (-U) := by
                simp only [hP, Pi.zero_apply]
                rw [Finset.prod_congr rfl (fun p _ => poissonPmf_eq (hr p) 0)]
                simp [← Real.exp_sum, hU]
              have hP1 : ∀ q, P (Pi.single q 1) = Real.exp (-U) * r q := by
                intro q
                simp only [hP]
                have : ∀ p, poissonPmf (r p) ((Pi.single q 1 : (Sigma A) → ℕ) p) =
                    Real.exp (-(r p)) * (if p = q then r q else 1) := by
                  intro p
                  rw [poissonPmf_eq (hr p)]
                  by_cases h : p = q
                  · subst h; simp
                  · simp [h]
                rw [Finset.prod_congr rfl (fun p _ => this p), Finset.prod_mul_distrib, ← Real.exp_sum]
                simp [hU]
              have hPnn : ∀ z, 0 ≤ P z := fun z => Finset.prod_nonneg fun _ _ => pmf_nn _ _
              have hE : ∀ (z : (Sigma A) → ℕ) (c : (Sigma A) → ℝ), (∑ p, c p * if z = Pi.single p 1 then (1:ℝ) else 0) =
                  ∑ p, if z = Pi.single p 1 then c p else 0 := by
                intro z c; apply Finset.sum_congr rfl; intro p _; split_ifs <;> simp
              set b : ((Sigma A) → ℕ) → ℝ := fun z => (if z = 0 then 1 - U else 0) +
                  ∑ p, if z = Pi.single p 1 then r p else 0 with hb
              have hbg : ∀ f : ((Sigma A) → ℕ) → ℝ, HasSum (fun z => b z * f z)
                  ((1 - U) * f 0 + ∑ p, r p * f (Pi.single p 1)) := by
                intro f
                have h1 : HasSum (fun z : (Sigma A) → ℕ => if z = 0 then (1 - U) * f 0 else 0) ((1 - U) * f 0) :=
                  hasSum_ite_eq 0 _
                have h2 : ∀ p ∈ (Finset.univ : Finset (Sigma A)), HasSum (fun z : (Sigma A) → ℕ =>
                    if z = Pi.single p 1 then r p * f (Pi.single p 1) else 0) (r p * f (Pi.single p 1)) :=
                  fun p _ => hasSum_ite_eq _ _
                have h3 := h1.add (hasSum_sum h2)
                refine h3.congr_fun ?_ |> fun h => h
                intro z
                simp only [hb, add_mul, Finset.sum_mul]
                congr 1
                · split_ifs with h
                  · rw [h]
                  · simp
                · apply Finset.sum_congr rfl
                  intro p _
                  split_ifs with h
                  · rw [h]
                  · simp
              have hPg : HasSum (fun z => P z * g (k + z)) (∑' z, P z * g (k + z)) := by
                apply Summable.hasSum
                refine Summable.of_norm_bounded (hPs.summable.mul_right B) (fun c => ?_)
                simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hPnn _)]
                exact mul_le_mul_of_nonneg_left (hg _) (hPnn _)
              have hD := (hbg (fun z => g (k + z))).sub hPg
              simp only [add_zero] at hD
              have hM : HasSum (fun z => ∑ p, if z = Pi.single p 1 then r p * (1 - Real.exp (-U)) else 0)
                  (∑ p, r p * (1 - Real.exp (-U))) := hasSum_sum (fun p _ => hasSum_ite_eq _ _)
              have hb1 := hbg (fun _ => 1)
              simp only [mul_one] at hb1
              have hR := (((hPs.sub hb1).add (hM.mul_left 2)).mul_left B)
              have hpt : ∀ z, |b z - P z| ≤ P z - b z + 2 * ∑ p, if z = Pi.single p 1 then r p * (1 - Real.exp (-U)) else 0 := by
                intro z
                by_cases h0 : z = 0
                · have hne : ∀ p, ¬ ((0 : (Sigma A) → ℕ) = Pi.single p 1) := by
                    intro p h; have := congrFun h p; simp at this
                  have : b z = 1 - U := by simp [hb, h0, hne]
                  rw [this, h0, hP0]; simp only [hne, if_false, Finset.sum_const_zero]
                  rw [abs_le]; constructor <;> linarith
                · by_cases h1 : ∃ q, z = Pi.single q 1
                  · obtain ⟨q, rfl⟩ := h1
                    have hinj : ∀ p, ((Pi.single q 1 : (Sigma A) → ℕ) = Pi.single p 1) ↔ q = p := by
                      intro p
                      constructor
                      · intro h; by_contra hne
                        have := congrFun h q; simp [hne] at this
                      · rintro rfl; rfl
                    have hbq : b (Pi.single q 1) = r q := by
                      simp only [hb, if_neg h0, hinj]; simp
                    rw [hbq, hP1]; simp only [hinj]; simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
                    have : 0 ≤ r q * (1 - Real.exp (-U)) := mul_nonneg (hr q) (by linarith)
                    rw [abs_le]; constructor <;> nlinarith
                  · push Not at h1
                    have : b z = 0 := by simp [hb, h0, h1]
                    rw [this]; simp only [h1, if_false, Finset.sum_const_zero]
                    rw [abs_le]; have := hPnn z; constructor <;> linarith
              have hbound := tsum_of_norm_bounded hR (f := fun z => b z * g (k + z) - P z * g (k + z)) (by
                intro z
                rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
                exact mul_le_mul (hg _) (hpt z) (abs_nonneg _) hB)
              rw [hD.tsum_eq, Real.norm_eq_abs] at hbound
              refine hbound.trans ?_
              rw [← Finset.sum_mul, ← hU]
              have : U * (1 - Real.exp (-U)) ≤ U * U := mul_le_mul_of_nonneg_left (by linarith) hU0
              nlinarith
            have indep : ∀ {n : ℕ} (τ : Fin n → T)
                (w : ∀ i, Bool × A (τ i) → ℝ) (j : Fin n) (_ : ∑ c, w j c = 1) (H : (BOutcome τ A) → (Bool × A (τ j)) → ℝ)
                (_ : ∀ ω c x, H (Function.update ω j c) x = H ω x),
                ∑ ω : BOutcome τ A, (∏ i, w i (ω i)) * H ω (ω j) = ∑ ω : BOutcome τ A, (∏ i, w i (ω i)) * ∑ c, w j c * H ω c := by
              intro n τ w j hw H hH
              have hinv : Function.Involutive (fun z : (BOutcome τ A) × (Bool × A (τ j)) => (Function.update z.1 j z.2, z.1 j)) := by
                intro z; ext <;> simp
              have hW : ∀ ω c, (∏ i, w i (Function.update ω j c i)) * w j (ω j) = (∏ i, w i (ω i)) * w j c := by
                intro ω c
                rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
                  ← Finset.mul_prod_erase _ (fun i => w i (ω i)) (Finset.mem_univ j)]
                rw [Finset.prod_congr rfl (fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)] :
                  ∀ s ∈ Finset.univ.erase j, w s (Function.update ω j c s) = w s (ω s)), Function.update_self]
                ring
              symm
              calc _ = ∑ z : (BOutcome τ A) × (Bool × A (τ j)), (∏ i, w i (z.1 i)) * (w j z.2 * H z.1 z.2) := by
                    rw [Fintype.sum_prod_type]; simp_rw [Finset.mul_sum]
                _ = ∑ z : (BOutcome τ A) × (Bool × A (τ j)), (∏ i, w i (z.1 i)) * (w j z.2 * H z.1 (z.1 j)) := by
                    rw [← Equiv.sum_comp hinv.toPerm]
                    apply Finset.sum_congr rfl
                    rintro ⟨ω, c⟩ _
                    simp only [Function.Involutive.coe_toPerm]
                    rw [hH, ← mul_assoc, hW, mul_assoc]
                _ = _ := by
                    rw [Fintype.sum_prod_type]
                    apply Finset.sum_congr rfl; intro ω _
                    simp only
                    rw [← Finset.mul_sum, ← Finset.sum_mul, hw, one_mul]
            have tele : ∀ (n : ℕ) (τ : Fin n → T) (u : Fin n → ℝ) (_ : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
                (σ : ∀ i, A (τ i) → ℝ) (_ : IsFiniteProfile τ σ) (i : Fin n) (B : ℝ)
                (g : (Sigma A → ℕ) → ℝ) (_ : ∀ k, |g k| ≤ B),
                |bExpect τ u σ (fun ω => g (bOthers τ i ω)) - ∑' k : Sigma A → ℕ, (∏ p, poissonPmf (bMean τ u σ p) (k p)) * g k|
                ≤ 2 * B * ∑ j, u j ^ 2 + 2 * B * u i := by
              clear hcont hfac_le hsumm hflow hpalm
              clear hm hy m
              intro n τ u hu σ hσ i B g hg
              have hB : 0 ≤ B := le_trans (abs_nonneg _) (hg 0)
              -- individual mean vectors
              set r : Fin n → Sigma A → ℝ := fun j p => ∑ a : A (τ j), if Sigma.mk (τ j) a = p then u j * σ j a else 0 with hr
              have hr_nn : ∀ j p, 0 ≤ r j p := by
                intro j p
                apply Finset.sum_nonneg; intro a _; split_ifs
                · exact mul_nonneg (hu j).1 (hσ.1 j a)
                · exact le_rfl
              have hrf : ∀ j (f : Sigma A → ℝ), ∑ p, r j p * f p = ∑ a, u j * σ j a * f ⟨τ j, a⟩ := by
                intro j f
                simp only [hr, Finset.sum_mul]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro a _
                simp [ite_mul]
              have hrs : ∀ j, ∑ p, r j p = u j := by
                intro j
                have := hrf j (fun _ => 1)
                simp only [mul_one] at this
                rw [this, ← Finset.mul_sum, hσ.2 j, mul_one]
              obtain ⟨Q, hQ⟩ : ∃ Q : (Sigma A → ℝ) → ((Sigma A → ℕ) → ℝ) → (Sigma A → ℕ) → ℝ,
                Q = fun l g k => ∑' z, (∏ p, poissonPmf (l p) (z p)) * g (k + z) := ⟨_, rfl⟩
              have Pnn : ∀ (l : Sigma A → ℝ) (z : Sigma A → ℕ), 0 ≤ ∏ p, poissonPmf (l p) (z p) := fun l z =>
                Finset.prod_nonneg fun _ _ => pmf_nn _ _
              have hQs : ∀ (l : Sigma A → ℝ), (∀ p, 0 ≤ l p) → ∀ (B' : ℝ) (g : (Sigma A → ℕ) → ℝ), (∀ k, |g k| ≤ B') → ∀ k,
                  Summable (fun z => (∏ p, poissonPmf (l p) (z p)) * g (k + z)) := by
                intro l hl B' g hg k
                refine Summable.of_norm_bounded ((pmf_sumV l hl).summable.mul_right B') (fun c => ?_)
                simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Pnn _ _)]
                exact mul_le_mul_of_nonneg_left (hg _) (Pnn _ _)
              have hQb : ∀ (l : Sigma A → ℝ), (∀ p, 0 ≤ l p) → ∀ (B' : ℝ) (g : (Sigma A → ℕ) → ℝ), (∀ k, |g k| ≤ B') → ∀ k, |Q l g k| ≤ B' := by
                intro l hl B' g hg k
                have h1 := (pmf_sumV l hl).mul_right B'
                rw [one_mul] at h1
                rw [hQ, ← Real.norm_eq_abs]
                refine tsum_of_norm_bounded h1 (fun c => ?_)
                simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Pnn _ _)]
                exact mul_le_mul_of_nonneg_left (hg _) (Pnn _ _)
              have hQadd : ∀ (l μ : Sigma A → ℝ), (∀ p, 0 ≤ l p) → (∀ p, 0 ≤ μ p) → ∀ (B' : ℝ) (g : (Sigma A → ℕ) → ℝ), (∀ k, |g k| ≤ B') → ∀ k,
                  Q l (Q μ g) k = Q (fun p => l p + μ p) g k := by
                intro l μ hl hμ B' g hg k
                rw [hQ]; exact hsemi B' l μ hl hμ g hg k
              -- weights
              set w : ∀ j : Fin n, Bool × A (τ j) → ℝ := fun j c => (if c.1 then u j else 1 - u j) * σ j c.2 with hw
              have hw_nn : ∀ j c, 0 ≤ w j c := by
                intro j c
                simp only [hw]
                refine mul_nonneg ?_ (hσ.1 _ _)
                split_ifs
                · exact (hu j).1
                · linarith [(hu j).2]
              have hwf : ∀ j (f : Bool × A (τ j) → ℝ), ∑ c, w j c * f c =
                  (∑ a, u j * σ j a * f (true, a)) + ∑ a, (1 - u j) * σ j a * f (false, a) := by
                intro j f
                rw [Fintype.sum_prod_type, Fintype.sum_bool]
                simp [hw]
              have hw1 : ∀ j, ∑ c, w j c = 1 := by
                intro j
                have := hwf j (fun _ => 1)
                simp only [mul_one] at this
                rw [this, ← Finset.mul_sum, ← Finset.mul_sum, hσ.2 j]; ring
              have hbp : ∀ ω, bProb τ u σ ω = ∏ j, w j (ω j) := fun ω => rfl
              have hbp_nn : ∀ ω, 0 ≤ bProb τ u σ ω := fun ω => by
                rw [hbp]; exact Finset.prod_nonneg fun j _ => hw_nn j _
              have hbp1 : ∑ ω, bProb τ u σ ω = 1 := by
                simp only [hbp]
                rw [← Fintype.prod_sum]
                simp [hw1]
              set cnt : Finset (Fin n) → BOutcome τ A → Sigma A → ℕ := fun S ω p => ∑ j ∈ S,
                if (ω j).1 = true ∧ Sigma.mk (τ j) (ω j).2 = p then 1 else 0 with hcnt
              have hBj : ∀ j (h : (Sigma A → ℕ) → ℝ) k, ∑ c : Bool × A (τ j), w j c *
                  h (k + fun p => if c.1 = true ∧ Sigma.mk (τ j) c.2 = p then 1 else 0) =
                  (1 - ∑ p, r j p) * h k + ∑ p, r j p * h (k + Pi.single p 1) := by
                intro j h k
                rw [hwf, hrs, hrf, add_comm]
                congr 1
                · have h0 : (k + fun p : Sigma A => if (false = true ∧ Sigma.mk (τ j) (Classical.arbitrary (A (τ j))) = p) then 1 else 0) = k := by
                    funext p; simp
                  have h0' : ∀ a : A (τ j), (k + fun p : Sigma A => if (((false, a) : Bool × A (τ j)).1 = true ∧ Sigma.mk (τ j) ((false, a) : Bool × A (τ j)).2 = p) then 1 else 0) = k := by
                    intro a; funext p; simp
                  simp only [h0']
                  rw [← Finset.sum_mul, ← Finset.mul_sum, hσ.2 j, mul_one]
                · apply Finset.sum_congr rfl; intro a _
                  congr 2
                  funext p
                  simp [Pi.single_apply, eq_comm]
              have hmain : ∀ S : Finset (Fin n), ∀ g : (Sigma A → ℕ) → ℝ, (∀ k, |g k| ≤ B) → ∀ k,
                  |∑ ω, bProb τ u σ ω * g (k + cnt S ω) - Q (fun p => ∑ j ∈ S, r j p) g k| ≤ 2 * B * ∑ j ∈ S, u j ^ 2 := by
                intro S
                induction S using Finset.induction_on with
                | empty =>
                  intro g hg k
                  have h1 : ∀ ω, k + cnt ∅ ω = k := by intro ω; funext p; simp [hcnt]
                  have h2 : Q (fun p => ∑ j ∈ (∅ : Finset (Fin n)), r j p) g k = g k := by
                    have hz : ∀ z : Sigma A → ℕ, z ≠ 0 → (∏ p, poissonPmf (∑ j ∈ (∅ : Finset (Fin n)), r j p) (z p)) * g (k + z) = 0 := by
                      intro z hz
                      obtain ⟨p, hp⟩ := Function.ne_iff.mp hz
                      rw [Finset.prod_eq_zero (Finset.mem_univ p), zero_mul]
                      rw [Finset.sum_empty, poissonPmf_eq le_rfl, zero_pow hp]; simp
                    rw [hQ]; simp only
                    rw [tsum_eq_single 0 hz]
                    simp [poissonPmf_eq]
                  rw [h2]; simp only [h1]
                  rw [← Finset.sum_mul, hbp1]; simp
                | insert j S hj ih =>
                  intro g hg k
                  have e1 : ∑ ω, bProb τ u σ ω * g (k + cnt (insert j S) ω) =
                      ∑ ω, bProb τ u σ ω * ((1 - ∑ p, r j p) * g (k + cnt S ω) + ∑ p, r j p * g (k + cnt S ω + Pi.single p 1)) := by
                    have := indep τ w j (hw1 j) (fun ω c => g (k + cnt S ω + fun p => if c.1 = true ∧ Sigma.mk (τ j) c.2 = p then 1 else 0)) (by
                      intro ω c x
                      have : cnt S (Function.update ω j c) = cnt S ω := by
                        funext p
                        simp only [hcnt]
                        apply Finset.sum_congr rfl
                        intro i hi
                        have : i ≠ j := fun h => hj (h ▸ hi)
                        rw [Function.update_of_ne this]
                      rw [this])
                    simp only [hBj] at this
                    refine Eq.trans ?_ this
                    apply Finset.sum_congr rfl
                    intro ω _
                    rw [hbp]
                    congr 2
                    funext p
                    simp only [hcnt, Pi.add_apply, Finset.sum_insert hj]
                    ring
                  have e2 : Q (fun p => ∑ i ∈ insert j S, r i p) g k = Q (fun p => ∑ i ∈ S, r i p) (Q (r j) g) k := by
                    rw [hQadd _ _ (fun p => Finset.sum_nonneg fun i _ => hr_nn i p) (hr_nn j) B g hg]
                    congr 1
                    funext p
                    rw [Finset.sum_insert hj, add_comm]
                  have e3 := ih (Q (r j) g) (hQb _ (hr_nn j) B g hg) k
                  have e4 : |∑ ω, bProb τ u σ ω * ((1 - ∑ p, r j p) * g (k + cnt S ω) + ∑ p, r j p * g (k + cnt S ω + Pi.single p 1)) -
                      ∑ ω, bProb τ u σ ω * Q (r j) g (k + cnt S ω)| ≤ 2 * B * u j ^ 2 := by
                    rw [← Finset.sum_sub_distrib]
                    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                    calc _ ≤ ∑ ω, bProb τ u σ ω * (2 * B * u j ^ 2) := by
                          apply Finset.sum_le_sum
                          intro ω _
                          rw [← mul_sub, abs_mul, abs_of_nonneg (hbp_nn ω)]
                          apply mul_le_mul_of_nonneg_left _ (hbp_nn ω)
                          have := onestep B (r j) (hr_nn j) (by rw [hrs]; exact (hu j).2) g hg (k + cnt S ω)
                          rw [hrs] at this
                          rw [hQ, hrs]; exact this
                      _ = _ := by rw [← Finset.sum_mul, hbp1, one_mul]
                  rw [e1, e2, Finset.sum_insert hj, mul_add]
                  rw [abs_le] at e3 e4 ⊢
                  constructor <;> linarith [e3.1, e3.2, e4.1, e4.2]
              have h1 := hmain (Finset.univ.erase i) g hg 0
              have hm : bMean τ u σ = fun p => r i p + ∑ j ∈ Finset.univ.erase i, r j p := by
                funext p
                rw [Finset.add_sum_erase _ (fun j => r j p) (Finset.mem_univ i)]
                rfl
              have h2 : ∑' k : Sigma A → ℕ, (∏ p, poissonPmf (bMean τ u σ p) (k p)) * g k =
                  Q (r i) (Q (fun p => ∑ j ∈ Finset.univ.erase i, r j p) g) 0 := by
                rw [hQadd _ _ (hr_nn i) (fun p => Finset.sum_nonneg fun i _ => hr_nn i p) B g hg, hQ, hm]
                simp
              set G := Q (fun p => ∑ j ∈ Finset.univ.erase i, r j p) g with hG
              have hGb : ∀ k, |G k| ≤ B := hQb _ (fun p => Finset.sum_nonneg fun i _ => hr_nn i p) B g hg
              have h3 := onestep B (r i) (hr_nn i) (by rw [hrs]; exact (hu i).2) G hGb 0
              rw [hrs] at h3
              have h4 : Q (r i) G 0 = ∑' z, (∏ p, poissonPmf (r i p) (z p)) * G (0 + z) := by rw [hQ]
              have h5 : |∑ p, r i p * G (0 + Pi.single p 1)| ≤ u i * B := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                rw [← hrs i, Finset.sum_mul]
                apply Finset.sum_le_sum; intro p _
                rw [abs_mul, abs_of_nonneg (hr_nn i p)]
                exact mul_le_mul_of_nonneg_left (hGb _) (hr_nn i p)
              have h6 : |u i * G 0| ≤ u i * B := by
                rw [abs_mul, abs_of_nonneg (hu i).1]
                exact mul_le_mul_of_nonneg_left (hGb _) (hu i).1
              have h7 : ∑ j, u j ^ 2 = u i ^ 2 + ∑ j ∈ Finset.univ.erase i, u j ^ 2 :=
                (Finset.add_sum_erase _ (fun j => u j ^ 2) (Finset.mem_univ i)).symm
              have h8 : bExpect τ u σ (fun ω => g (bOthers τ i ω)) = ∑ ω, bProb τ u σ ω * g (0 + cnt (Finset.univ.erase i) ω) := by
                unfold bExpect
                apply Finset.sum_congr rfl; intro ω _
                rw [zero_add]; rfl
              rw [h8, h2, h4, h7]
              rw [abs_le] at h1 h3 h5 h6 ⊢
              constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h5.1, h5.2, h6.1, h6.2]
            intro p ε hε
            have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 p)
            have hlim : Tendsto (fun n => 2 * B * (maxU (u (φ n)) * ((∑ t, demand (τ (φ n)) (u (φ n)) t) + 1))) atTop (𝓝 0) := by
              have h1 := (hmax.comp hφ.tendsto_atTop).mul
                (((tendsto_finsetSum (Finset.univ : Finset T) (fun t _ => hdem t)).comp hφ.tendsto_atTop).add_const (1:ℝ))
              have h2 := h1.const_mul (2 * B)
              simpa using h2
            filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn i
            refine lt_of_le_of_lt (tele _ _ _ (fun j => ⟨(hu (φ n) j).1.le, (hu (φ n) j).2⟩) _ (hprof (φ n)) i B (fun k => C k p) (fun k => hB k p)) (lt_of_le_of_lt ?_ hn)
            have hmu : ∀ j, u (φ n) j ≤ maxU (u (φ n)) := fun j =>
              le_ciSup (Set.finite_range (u (φ n))).bddAbove j
            have hs : ∑ t, demand (τ (φ n)) (u (φ n)) t = ∑ j, u (φ n) j := by
              unfold demand
              rw [Finset.sum_comm]
              simp
            have hsq : ∑ j, u (φ n) j ^ 2 ≤ maxU (u (φ n)) * ∑ j, u (φ n) j := by
              rw [Finset.mul_sum]
              apply Finset.sum_le_sum; intro j _
              rw [sq]
              exact mul_le_mul_of_nonneg_right (hmu j) (hu (φ n) j).1.le
            rw [hs]
            calc _ = 2 * B * (∑ j, u (φ n) j ^ 2 + u (φ n) i) := by ring
              _ ≤ 2 * B * (maxU (u (φ n)) * ∑ j, u (φ n) j + maxU (u (φ n))) := by
                  apply mul_le_mul_of_nonneg_left _ (by linarith)
                  linarith [hmu i]
              _ = _ := by ring
          have hcore : ∀ (p : Sigma A) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ i : Fin (N (φ n)),
              |bExpect (τ (φ n)) (u (φ n)) (σ (φ n)) (fun ω => C (bOthers (τ (φ n)) i ω) p) -
                ∑' k : Sigma A → ℕ, (∏ p, poissonPmf (y p) (k p)) * C k p| < ε := by
            intro p ε hε
            have h2 := (Metric.tendsto_nhds.mp (hcont p)) (ε / 2) (by linarith)
            filter_upwards [happrox p (ε / 2) (by linarith), h2] with n hn1 hn2 i
            have h1 := hn1 i
            rw [Real.dist_eq] at hn2
            rw [abs_lt] at h1 hn2 ⊢
            constructor <;> linarith [h1.1, h1.2, hn2.1, hn2.2]
          have hpos : ∀ (n : ℕ) (p : Sigma A), 0 < bMean (τ n) (u n) (σ n) p →
              ∃ i, ∃ a' : A (τ n i), (⟨τ n i, a'⟩ : Sigma A) = p ∧ 0 < σ n i a' := by
            intro n p hp
            by_contra hcon
            push_neg at hcon
            apply (lt_irrefl (0:ℝ))
            calc (0:ℝ) < _ := hp
              _ ≤ 0 := by
                unfold bMean
                apply Finset.sum_nonpos; intro i _; apply Finset.sum_nonpos; intro a _
                split_ifs with h
                · exact mul_nonpos_of_nonneg_of_nonpos (hu n i).1.le (hcon i a h)
                · exact le_refl _
          have hcast : ∀ (s t : T), s = t → ∀ b : A t, ∃ b' : A s, (⟨s, b'⟩ : Sigma A) = ⟨t, b⟩ := by
            intro s t h b; subst h; exact ⟨b, rfl⟩
          refine ⟨htype, ?_, ?_⟩
          · intro t a
            show Summable (fun n => populationFlowPmf (palm (poissonPopulation d) t) q n * C n ⟨t, a⟩)
            simp_rw [hflow]
            exact hsumm _
          · intro t a b hqa
            show populationCost (poissonGame d C) q ⟨t, a⟩ ≤ populationCost (poissonGame d C) q ⟨t, b⟩
            unfold populationCost
            show ∑' n, populationFlowPmf (palm (poissonPopulation d) t) q n * C n ⟨t, a⟩ ≤
              ∑' n, populationFlowPmf (palm (poissonPopulation d) t) q n * C n ⟨t, b⟩
            simp_rw [hflow]
            have hya : 0 < y ⟨t, a⟩ := by
              rw [hyq]; exact mul_pos (hd t) hqa
            apply le_of_forall_pos_lt_add
            intro ε hε
            have hev := (hyp ⟨t, a⟩).eventually (lt_mem_nhds hya)
            obtain ⟨n, hn1, hn2, hn3⟩ := (hev.and ((hcore ⟨t, a⟩ (ε / 2) (by linarith)).and
              (hcore ⟨t, b⟩ (ε / 2) (by linarith)))).exists
            obtain ⟨i, a', hia, hσ⟩ := hpos _ _ hn1
            have hti : τ (φ n) i = t := (Sigma.mk.inj_iff.mp hia).1
            obtain ⟨b', hib⟩ := hcast _ _ hti b
            have hnash := (heq (φ n)).2 i a' b' hσ
            simp only at hnash
            rw [hia, hib] at hnash
            have h2 := hn2 i
            have h3 := hn3 i
            rw [abs_lt] at h2 h3
            linarith
