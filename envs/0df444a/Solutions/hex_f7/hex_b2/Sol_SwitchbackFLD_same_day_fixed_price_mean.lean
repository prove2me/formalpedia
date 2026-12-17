-- Prove2me | solution 1 for SwitchbackFLD.same_day_fixed_price_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:06:56.120481+00:00
-- url     : https://prove2.me/submissions/c4ad3cdf-d9fe-46f5-b032-4022c756ac11

import Theorems.hex_b9.hex_bc.Thm_SwitchbackFLD_lemma_2
import Theorems.hex_0b.hex_5a.Thm_SwitchbackFLD_expected_price_normalized_average
import Theorems.hex_c1.hex_64.Thm_SwitchbackFLD_geometric_horizon_limit
open SwitchbackFLD Filter Topology MeasureTheory
private theorem geosum_bound (d : ℝ) (hd : 0 < d) (hd' : d < 1) {f : ℕ → ℝ} {M : ℝ}
    (hf : ∀ k, |f k| ≤ M) : Summable (fun k => d*(1-d)^k * f k) :=
  Summable.of_norm_bounded (((summable_geometric_of_lt_one (sub_nonneg.mpr hd'.le) (sub_lt_self 1 hd)).mul_left d).mul_right M)
    (fun k => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hd.le (pow_nonneg (sub_nonneg.mpr hd'.le) _))]
                 exact mul_le_mul_of_nonneg_left (hf k) (mul_nonneg hd.le (pow_nonneg (sub_nonneg.mpr hd'.le) _)))

private theorem squeeze_param {f : ℝ → ℝ} {L : ℝ} {g h : ℝ → ℝ → ℝ} {l u : ℝ → ℝ}
    (lo : Tendsto l (𝓝[>] 0) (𝓝 L)) (hi : Tendsto u (𝓝[>] 0) (𝓝 L))
    (hl : ∀ r > 0, Tendsto (g r) (𝓝[>] 0) (𝓝 (l r)))
    (hu : ∀ r > 0, Tendsto (h r) (𝓝[>] 0) (𝓝 (u r)))
    (hb : ∀ r > 0, ∀ᶠ d in 𝓝[>] 0, g r d ≤ f d ∧ f d ≤ h r d) :
    Tendsto f (𝓝[>] 0) (𝓝 L) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and (lo.eventually_const_lt ha)).exists
    filter_upwards [(hl r hr).eventually_const_lt hr', hb r hr] with d hd hb'
    exact hd.trans_le hb'.1
  · intro a ha
    obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and (hi.eventually_lt_const ha)).exists
    filter_upwards [(hu r hr).eventually_lt_const hr', hb r hr] with d hd hb'
    exact hb'.2.trans_lt hd

private theorem sale_bounds {K : ℕ} (S q : Fin (K+1) → ℝ) (V pbar Γ γ : ℝ) (P : Population)
    (hP : IsModel V P) (hA : Assumption1 Γ P) (hγ : ∀ ω, P.pat ω = γ)
    (hS : ∀ i, 0 ≤ S i ∧ S i ≤ pbar) (hanti : StrictAnti S) (hq : ∀ i, 0 < q i)
    (hs : ∑ i, q i = 1) (i : Fin (K+1)) (d r : ℝ) (hd : 0 < d) (hd' : d < 1)
    (hsmall : Γ * max V pbar / (1-Γ)^2 * d < r) (t : ℕ) (ht : 1 ≤ t) (ι : ℕ → Fin (K+1)) (hi : ι (t-1) = i) :
      staticDemand P t ((S i + optionValue S q γ (S i))+r) ≤ sameDaySales S q d P ι t ∧
      sameDaySales S q d P ι t ≤ staticDemand P t ((S i + optionValue S q γ (S i))-r) := by
    let z := S i + optionValue S q γ (S i)
    let C := Γ * max V pbar / (1-Γ)^2
    change C*d < r at hsmall
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    change ι m = i at hi
    let buys := {ω | P.arr ω = m+1 ∧ BuysAt S q d P ι ω (m+1)}
    have dec (ω : P.Ω) := lemma_2 S q V pbar Γ hS hanti hq hs hA.1 (P.val ω) (P.pat ω)
        (hP.2.2.2.2.2.2.1 ω) ⟨(hP.2.2.2.2.2.2.2 ω).1, hA.2 ω⟩ (P.post ω K S q d) d ⟨hd,hd'⟩
        (fun j : Fin (m+1) => ι j)
    have rule (ω : P.Ω) : (z+C*d ≤ P.val ω → BuysAt S q d P ι ω (m+1)) ∧
        (P.val ω < z-C*d → ¬ BuysAt S q d P ι ω (m+1)) := by
      simpa only [BuysAt, show expHist S (fun j : Fin (m+1) => ι j) = pathHist S ι (m+1) from rfl, Fin.val_last,hi,hγ ω,z,C] using dec ω
    have mf {s : Set P.Ω} (hsub : s ⊆ {ω | P.arr ω = m+1}) : P.μ s ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hP.2.2.2.2.2.1 _ (by omega)]; exact ENNReal.one_ne_top) (measure_mono hsub)
    constructor
    · apply ENNReal.toReal_mono (mf (fun _ h => h.1)) (measure_mono ?_)
      exact fun ω h => ⟨h.1, (rule ω).1 (by linarith [h.2])⟩
    · apply ENNReal.toReal_mono (mf (fun _ h => h.1)) (measure_mono ?_)
      exact fun ω h => ⟨h.1, le_of_not_gt (fun hn => (rule ω).2 (by linarith) h.2)⟩

theorem solution {K : ℕ} (S q : Fin (K+1) → ℝ) (V pbar Γ γ : ℝ) (P : Population)
    (hP : IsModel V P) (hA : Assumption1 Γ P) (hγ : ∀ ω, P.pat ω = γ) (hD : Assumption2 P)
    (hS : ∀ i, 0 ≤ S i ∧ S i ≤ pbar) (hanti : StrictAnti S) (hq : ∀ i, 0 < q i)
    (hs : ∑ i, q i = 1) (i : Fin (K+1)) :
    Tendsto (fun d => swExp q d (fun T ι => Nagg S q d P T ι i)) (𝓝[>] 0)
      (𝓝 (avgDemand P (S i + optionValue S q γ (S i)))) := by
  let z := S i + optionValue S q γ (S i)
  let C := Γ * max V pbar / (1-Γ)^2
  let A (p : ℝ) (k : ℕ) := cesaro (fun t => staticDemand P t p) (k+1)
  let G (p d : ℝ) := ∑' k : ℕ, d*(1-d)^k*A p k
  have limit (p : ℝ) : Tendsto (G p) (𝓝[>] 0) (𝓝 (avgDemand P p)) := by
    obtain ⟨l,hl⟩ := hD.1 p
    rw [show avgDemand P p = l from hl.limUnder_eq]
    exact geometric_horizon_limit _ _ (hl.comp (tendsto_add_atTop_nat 1))
  have bound (p) : ∃ M, ∀ k, |A p k| ≤ M := by
    obtain ⟨l,hl⟩ := hD.1 p
    obtain ⟨M,hM⟩ := (Metric.isBounded_range_of_tendsto _ (hl.comp (tendsto_add_atTop_nat 1))).exists_norm_le
    exact ⟨M, fun k => hM _ ⟨k,rfl⟩⟩
  apply squeeze_param (g := fun r => G (z+r)) (h := fun r => G (z-r))
    (l := fun r => avgDemand P (z+r)) (u := fun r => avgDemand P (z-r))
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [Function.comp_def, z] using (hD.2.1.continuous.comp (continuous_const.add continuous_id)).tendsto (0:ℝ)
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [Function.comp_def, z] using (hD.2.1.continuous.comp (continuous_const.sub continuous_id)).tendsto (0:ℝ)
  · exact fun r _ => limit _
  · exact fun r _ => limit _
  intro r hr
  have small : ∀ᶠ d : ℝ in 𝓝[>] 0, C*d < r := by
    apply (tendsto_nhdsWithin_of_tendsto_nhds (continuous_const.mul continuous_id).continuousAt.tendsto).eventually_lt_const
    simpa using hr
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1)), small] with d hd hd' hsmall
  change 0 < d at hd
  change d < 1 at hd'
  let path (k : ℕ) := ∑ j : Fin (k+1) → Fin (K+1), (∏ l, q (j l)) * Nagg S q d P (k+1) (extendPath j) i
  have sandwich (k : ℕ) : A (z+r) k ≤ path k ∧ path k ≤ A (z-r) k := by
    have ord {a b : ℕ → (ℕ → Fin (K+1)) → ℝ} (hab : ∀ t ∈ Finset.Icc 1 (k+1), ∀ j, j (t-1) = i → a t j ≤ b t j) :
        (∑ j : Fin (k+1) → Fin (K+1), (∏ l, q (j l)) * agg q (fun t => a t (extendPath j)) (extendPath j) (k+1) i) ≤
        ∑ j : Fin (k+1) → Fin (K+1), (∏ l, q (j l)) * agg q (fun t => b t (extendPath j)) (extendPath j) (k+1) i := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => (hq _).le)
      unfold agg
      apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (mul_nonneg (hq i).le (Nat.cast_nonneg _)))
      apply Finset.sum_le_sum
      intro t ht
      split_ifs with hh
      · simpa using hab t ht _ hh
      · simp
    dsimp only [A,path,Nagg]
    rw [← expected_price_normalized_average q hs i (hq i).ne' (fun t => staticDemand P t (z+r)),
        ← expected_price_normalized_average q hs i (hq i).ne' (fun t => staticDemand P t (z-r))]
    constructor
    · apply ord (a:=fun t _ => staticDemand P t (z+r)) (b:=fun t j => sameDaySales S q d P j t)
      exact fun t ht j hj => (sale_bounds S q V pbar Γ γ P hP hA hγ hS hanti hq hs i d r hd hd' hsmall t (Finset.mem_Icc.mp ht).1 j hj).1
    · apply ord (b:=fun t _ => staticDemand P t (z-r)) (a:=fun t j => sameDaySales S q d P j t)
      exact fun t ht j hj => (sale_bounds S q V pbar Γ γ P hP hA hγ hS hanti hq hs i d r hd hd' hsmall t (Finset.mem_Icc.mp ht).1 j hj).2
  obtain ⟨M,hM⟩ := bound (z+r)
  obtain ⟨N,hN⟩ := bound (z-r)
  have hpath (k) : |path k| ≤ max M N := abs_le.mpr ⟨by have := (abs_le.mp (hM k)).1; grind, by have := (abs_le.mp (hN k)).2; grind⟩
  have sc := geosum_bound d hd hd' hpath
  exact ⟨(geosum_bound d hd hd' hM).tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (sandwich k).1 (by positivity)) sc,
    sc.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (sandwich k).2 (by positivity)) (geosum_bound d hd hd' hN)⟩
