-- Prove2me | solution 1 for PhyloCSP.deFinetti_contractable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:18:31.086124+00:00
-- url     : https://prove2.me/submissions/11cd4ee8-1c64-4aee-a779-ea2a8c66682a

import Mathlib

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PhyloCSP.DFAux

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma integrable_of_bdd {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ ω, |f ω| ≤ C) :
    Integrable f P :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ (fun ω => by simpa [Real.norm_eq_abs] using h ω))

lemma integral_wsum_sq (Y : ℕ → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) (hb : ∀ i ω, |Y i ω| ≤ 1)
    (c d : ℝ) (hc : ∀ i j, i ≠ j → ∫ ω, Y i ω * Y j ω ∂P = c)
    (hd : ∀ i, ∫ ω, Y i ω * Y i ω ∂P = d)
    (T : Finset ℕ) (a : ℕ → ℝ) (ha : ∑ i ∈ T, a i = 0) :
    ∫ ω, (∑ i ∈ T, a i * Y i ω) ^ 2 ∂P = (d - c) * ∑ i ∈ T, a i ^ 2 := by
  have hint : ∀ i j, Integrable (fun ω => Y i ω * Y j ω) P := fun i j =>
    integrable_of_bdd ((hY i).mul (hY j)) 1 (fun ω => by
      rw [abs_mul]; nlinarith [hb i ω, hb j ω, abs_nonneg (Y i ω), abs_nonneg (Y j ω)])
  have h1 : ∀ ω, (∑ i ∈ T, a i * Y i ω) ^ 2 =
      ∑ i ∈ T, ∑ j ∈ T, (a i * a j) * (Y i ω * Y j ω) := by
    intro ω; rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  simp_rw [h1]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hint i j).const_mul _))]
  have key : ∀ i j, ∫ ω, (a i * a j) * (Y i ω * Y j ω) ∂P =
      (a i * a j) * c + (if i = j then (d - c) * a i ^ 2 else 0) := by
    intro i j
    rw [integral_const_mul]
    by_cases hij : i = j
    · subst hij; rw [hd, if_pos rfl]; ring
    · rw [hc i j hij, if_neg hij]; ring
  have h2 : ∀ i ∈ T, ∫ ω, ∑ j ∈ T, (a i * a j) * (Y i ω * Y j ω) ∂P =
      ∑ j ∈ T, ((a i * a j) * c + (if i = j then (d - c) * a i ^ 2 else 0)) := by
    intro i _
    rw [integral_finsetSum _ (fun j _ => (hint i j).const_mul _)]
    exact Finset.sum_congr rfl (fun j _ => key i j)
  rw [Finset.sum_congr rfl h2]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [ha]
  simp only [zero_mul, zero_add]
  rw [Finset.sum_congr rfl (fun i hi => if_pos hi), Finset.mul_sum]

/-- average of `Y` over a finite index set -/
noncomputable def avg (I : Finset ℕ) (Y : ℕ → Ω → ℝ) (ω : Ω) : ℝ := (∑ i ∈ I, Y i ω) / I.card

lemma measurable_avg (I : Finset ℕ) (Y : ℕ → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) :
    Measurable (avg I Y) := by
  unfold avg; exact (Finset.measurable_sum _ (fun i _ => hY i)).div_const _

lemma abs_avg_le (I : Finset ℕ) (Y : ℕ → Ω → ℝ) (hb : ∀ i ω, |Y i ω| ≤ 1) (ω : Ω) :
    |avg I Y ω| ≤ 1 := by
  unfold avg
  rcases Nat.eq_zero_or_pos I.card with h | h
  · simp [h]
  · rw [abs_div, Nat.abs_cast, div_le_one (by exact_mod_cast h)]
    calc |∑ i ∈ I, Y i ω| ≤ ∑ i ∈ I, |Y i ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ I, (1:ℝ) := Finset.sum_le_sum (fun i _ => hb i ω)
      _ = I.card := by simp

lemma avg_sub_eq (I J : Finset ℕ) (Y : ℕ → Ω → ℝ) (ω : Ω) :
    avg I Y ω - avg J Y ω = ∑ i ∈ I ∪ J,
      ((if i ∈ I then (1 / (I.card : ℝ)) else 0) - (if i ∈ J then (1 / (J.card : ℝ)) else 0)) * Y i ω := by
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
    Finset.union_inter_cancel_right]
  unfold avg
  rw [div_eq_mul_one_div, div_eq_mul_one_div (∑ i ∈ J, Y i ω), Finset.sum_mul, Finset.sum_mul]
  congr 1 <;> exact Finset.sum_congr rfl (fun i _ => by ring)

lemma avg_diff_sq_le (Y : ℕ → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) (hb : ∀ i ω, |Y i ω| ≤ 1)
    (c d : ℝ) (hc : ∀ i j, i ≠ j → ∫ ω, Y i ω * Y j ω ∂P = c)
    (hd : ∀ i, ∫ ω, Y i ω * Y i ω ∂P = d) (hc0 : 0 ≤ c) (hd1 : d ≤ 1)
    (I J : Finset ℕ) (hI : I.Nonempty) (hJ : J.Nonempty) :
    ∫ ω, (avg I Y ω - avg J Y ω) ^ 2 ∂P ≤ 2 / I.card + 2 / J.card := by
  set a : ℕ → ℝ := fun i =>
    (if i ∈ I then (1 / (I.card : ℝ)) else 0) - (if i ∈ J then (1 / (J.card : ℝ)) else 0) with ha_def
  have hIc : (0:ℝ) < I.card := by exact_mod_cast hI.card_pos
  have hJc : (0:ℝ) < J.card := by exact_mod_cast hJ.card_pos
  simp_rw [avg_sub_eq I J Y]
  have hsum : ∑ i ∈ I ∪ J, a i = 0 := by
    simp only [ha_def, Finset.sum_sub_distrib]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
      Finset.union_inter_cancel_right]
    simp [Finset.sum_const, nsmul_eq_mul, hIc.ne', hJc.ne']
  rw [integral_wsum_sq Y hY hb c d hc hd (I ∪ J) a hsum]
  have hsq : ∑ i ∈ I ∪ J, a i ^ 2 ≤ 2 / I.card + 2 / J.card := by
    have hle : ∀ i ∈ I ∪ J, a i ^ 2 ≤ 2 * (if i ∈ I then (1 / (I.card : ℝ)) ^ 2 else 0) +
        2 * (if i ∈ J then (1 / (J.card : ℝ)) ^ 2 else 0) := by
      intro i _
      simp only [ha_def]
      split_ifs <;> nlinarith [sq_nonneg (1 / (I.card : ℝ) + 1 / (J.card : ℝ)),
        sq_nonneg (1 / (I.card : ℝ) - 1 / (J.card : ℝ))]
    refine (Finset.sum_le_sum hle).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem,
      Finset.sum_ite_mem, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hS : 0 ≤ ∑ i ∈ I ∪ J, a i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  calc (d - c) * ∑ i ∈ I ∪ J, a i ^ 2 ≤ 1 * ∑ i ∈ I ∪ J, a i ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) hS
    _ ≤ _ := by rw [one_mul]; exact hsq

lemma abs_le_geom (x : ℝ) (n : ℕ) : |x| ≤ (1/2 : ℝ) ^ n + 2 ^ n * x ^ 2 := by
  have he : (0:ℝ) < (1/2) ^ n := by positivity
  have h2 : (2:ℝ) ^ n * (1/2) ^ n = 1 := by rw [← mul_pow]; norm_num
  have h2p : (0:ℝ) < 2 ^ n := by positivity
  set e := (1/2 : ℝ) ^ n
  have hx : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [hx]
  have key : 2 ^ n * |x| ^ 2 + e - |x| = 2 ^ n * (|x| - e) ^ 2 + |x| := by
    linear_combination (2 * |x| - e) * h2
  nlinarith [mul_nonneg h2p.le (sq_nonneg (|x| - e)), abs_nonneg x]

/-- a.s. summability from geometrically decaying second moments -/
lemma ae_summable_of_sq (D : ℕ → Ω → ℝ) (hD : ∀ n, Measurable (D n))
    (hb : ∀ n ω, |D n ω| ≤ 2) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ n, ∫ ω, D n ω ^ 2 ∂P ≤ C / 4 ^ n) :
    ∀ᵐ ω ∂P, Summable (fun n => |D n ω|) := by
  set g : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (2 ^ n * D n ω ^ 2) with hg
  have hgm : ∀ n, Measurable (g n) := fun n =>
    ENNReal.measurable_ofReal.comp (measurable_const.mul ((hD n).pow_const 2))
  have hint : ∀ n, Integrable (fun ω => 2 ^ n * D n ω ^ 2) P := fun n =>
    integrable_of_bdd (measurable_const.mul ((hD n).pow_const 2)) (2 ^ n * 4) (fun ω => by
      rw [abs_of_nonneg (by positivity)]
      have : D n ω ^ 2 ≤ 4 := by nlinarith [hb n ω, abs_nonneg (D n ω), sq_abs (D n ω)]
      have : (0:ℝ) ≤ 2 ^ n := by positivity
      nlinarith)
  have hlint : ∀ n, ∫⁻ ω, g n ω ∂P ≤ ENNReal.ofReal (C * (1/2) ^ n) := by
    intro n
    rw [hg, ← ofReal_integral_eq_lintegral_ofReal (hint n) (ae_of_all _ (fun ω => by positivity))]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_const_mul]
    have h4 : (4:ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    have h2p : (0:ℝ) < 2 ^ n := by positivity
    have := h n
    rw [h4] at this
    have hhalf : (1/2 : ℝ) ^ n = 1 / 2 ^ n := by rw [div_pow, one_pow]
    rw [hhalf]
    calc 2 ^ n * ∫ ω, D n ω ^ 2 ∂P ≤ 2 ^ n * (C / (2 ^ n * 2 ^ n)) :=
          mul_le_mul_of_nonneg_left this h2p.le
      _ = C * (1 / 2 ^ n) := by field_simp
  have htot : ∫⁻ ω, ∑' n, g n ω ∂P ≠ ∞ := by
    rw [lintegral_tsum (fun n => (hgm n).aemeasurable)]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hlint)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)]
    · exact ENNReal.ofReal_ne_top
    · exact (summable_geometric_two).mul_left C
  filter_upwards [ae_lt_top (Measurable.tsum hgm) htot] with ω hω
  have hs : Summable (fun n => (g n ω).toReal) := ENNReal.summable_toReal hω.ne
  have hs' : Summable (fun n => 2 ^ n * D n ω ^ 2) := by
    refine hs.congr (fun n => ?_)
    rw [hg]; exact ENNReal.toReal_ofReal (by positivity)
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => abs_le_geom (D n ω) n)
    ((summable_geometric_two).add hs')

end PhyloCSP.DFAux


set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PhyloCSP.DFAux

variable {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
  [IsProbabilityMeasure P]

lemma integral_comp_strictMono (X : ℕ → Ω → β) (hX : ∀ i, Measurable (X i))
    (hcontr : ∀ (n : ℕ) (k : Fin n → ℕ), StrictMono k →
      P.map (fun ω (i : Fin n) => X (k i) ω) = P.map (fun ω (i : Fin n) => X i ω))
    (n : ℕ) (k : Fin n → ℕ) (hk : StrictMono k) (Φ : (Fin n → β) → ℝ) (hΦ : Measurable Φ) :
    ∫ ω, Φ (fun i => X (k i) ω) ∂P = ∫ ω, Φ (fun i => X i ω) ∂P := by
  have h1 : Measurable (fun ω (i : Fin n) => X (k i) ω) := measurable_pi_lambda _ (fun i => hX _)
  have h0 : Measurable (fun ω (i : Fin n) => X i ω) := measurable_pi_lambda _ (fun i => hX _)
  rw [← integral_map h1.aemeasurable hΦ.aestronglyMeasurable,
    ← integral_map h0.aemeasurable hΦ.aestronglyMeasurable, hcontr n k hk]

lemma law_comp_strictMono (X : ℕ → Ω → β) (hX : ∀ i, Measurable (X i))
    (hcontr : ∀ (n : ℕ) (k : Fin n → ℕ), StrictMono k →
      P.map (fun ω (i : Fin n) => X (k i) ω) = P.map (fun ω (i : Fin n) => X i ω))
    (κ : ℕ → ℕ) (hκ : StrictMono κ) :
    P.map (fun ω t => X (κ t) ω) = P.map (fun ω t => X t ω) := by
  have hm1 : Measurable (fun ω t => X (κ t) ω) := measurable_pi_lambda _ (fun t => hX (κ t))
  have hm0 : Measurable (fun ω t => X t ω) := measurable_pi_lambda _ (fun t => hX t)
  refine ext_of_generate_finite (measurableCylinders fun _ : ℕ => β)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
  · intro t ht
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders t).1 ht
    set N := s.sup id + 1
    have hsN : ∀ i ∈ s, i < N := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    let π : (Fin N → β) → (∀ i : s, β) := fun z i => z ⟨i.1, hsN i.1 i.2⟩
    have hπ : Measurable π := measurable_pi_lambda _ (fun i => measurable_pi_apply _)
    have hcylm : MeasurableSet (cylinder s S) :=
      (measurable_pi_lambda _ (fun i => measurable_pi_apply _) : Measurable (s.restrict
        (π := fun _ : ℕ => β))) hS
    have g1 : Measurable (fun ω (i : Fin N) => X (κ i) ω) := measurable_pi_lambda _ (fun i => hX _)
    have g0 : Measurable (fun ω (i : Fin N) => X i ω) := measurable_pi_lambda _ (fun i => hX _)
    rw [Measure.map_apply hm1 hcylm, Measure.map_apply hm0 hcylm]
    have e1 : (fun ω t => X (κ t) ω) ⁻¹' cylinder s S =
        (fun ω (i : Fin N) => X (κ i) ω) ⁻¹' (π ⁻¹' S) := rfl
    have e0 : (fun ω t => X t ω) ⁻¹' cylinder s S =
        (fun ω (i : Fin N) => X i ω) ⁻¹' (π ⁻¹' S) := rfl
    rw [e1, e0, ← Measure.map_apply g1 (hπ hS), ← Measure.map_apply g0 (hπ hS),
      hcontr N (fun i => κ i) (hκ.comp Fin.val_strictMono)]
  · rw [Measure.map_apply hm1 MeasurableSet.univ, Measure.map_apply hm0 MeasurableSet.univ]
    simp

lemma integral_comp_strictMono_seq (X : ℕ → Ω → β) (hX : ∀ i, Measurable (X i))
    (hcontr : ∀ (n : ℕ) (k : Fin n → ℕ), StrictMono k →
      P.map (fun ω (i : Fin n) => X (k i) ω) = P.map (fun ω (i : Fin n) => X i ω))
    (κ : ℕ → ℕ) (hκ : StrictMono κ) (Φ : (ℕ → β) → ℝ) (hΦ : Measurable Φ) :
    ∫ ω, Φ (fun t => X (κ t) ω) ∂P = ∫ ω, Φ (fun t => X t ω) ∂P := by
  have hm1 : Measurable (fun ω t => X (κ t) ω) := measurable_pi_lambda _ (fun t => hX (κ t))
  have hm0 : Measurable (fun ω t => X t ω) := measurable_pi_lambda _ (fun t => hX t)
  rw [← integral_map hm1.aemeasurable hΦ.aestronglyMeasurable,
    ← integral_map hm0.aemeasurable hΦ.aestronglyMeasurable,
    law_comp_strictMono X hX hcontr κ hκ]

lemma strictMono_pair {i j : ℕ} (h : i < j) : StrictMono (![i, j] : Fin 2 → ℕ) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

lemma moments (X : ℕ → Ω → β) (hX : ∀ i, Measurable (X i))
    (hcontr : ∀ (n : ℕ) (k : Fin n → ℕ), StrictMono k →
      P.map (fun ω (i : Fin n) => X (k i) ω) = P.map (fun ω (i : Fin n) => X i ω))
    (g : β → ℝ) (hg : Measurable g) :
    (∀ i, ∫ ω, g (X i ω) ∂P = ∫ ω, g (X 0 ω) ∂P) ∧
    (∀ i j, i ≠ j → ∫ ω, g (X i ω) * g (X j ω) ∂P = ∫ ω, g (X 0 ω) * g (X 1 ω) ∂P) := by
  have hsub : ∀ i : ℕ, StrictMono (fun _ : Fin 1 => i) := fun i a b hab => by
    exact absurd hab (by simp [Subsingleton.elim a b])
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have := integral_comp_strictMono X hX hcontr 1 (fun _ => i) (hsub i) (fun z => g (z 0))
      (hg.comp (measurable_pi_apply 0))
    simpa using this
  · have key : ∀ i j, i < j → ∫ ω, g (X i ω) * g (X j ω) ∂P = ∫ ω, g (X 0 ω) * g (X 1 ω) ∂P := by
      intro i j h
      have := integral_comp_strictMono X hX hcontr 2 ![i, j] (strictMono_pair h)
        (fun z => g (z 0) * g (z 1))
        ((hg.comp (measurable_pi_apply 0)).mul (hg.comp (measurable_pi_apply 1)))
      simpa using this
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · rw [← key j i h]; congr 1; ext ω; ring

end PhyloCSP.DFAux


set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PhyloCSP.DFAux

noncomputable def ind (q : ℚ) (y : ℝ) : ℝ := if y ≤ (q : ℝ) then 1 else 0

lemma measurable_ind (q : ℚ) : Measurable (ind q) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

lemma ind_nonneg (q : ℚ) (y : ℝ) : 0 ≤ ind q y := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (q : ℚ) (y : ℝ) : ind q y ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma abs_ind_le (q : ℚ) (y : ℝ) : |ind q y| ≤ 1 := by
  rw [abs_of_nonneg (ind_nonneg q y)]; exact ind_le_one q y
lemma ind_mul_self (q : ℚ) (y : ℝ) : ind q y * ind q y = ind q y := by
  unfold ind; split_ifs <;> norm_num
lemma ind_mono {q r : ℚ} (h : q ≤ r) (y : ℝ) : ind q y ≤ ind r y := by
  unfold ind
  have : (q : ℝ) ≤ r := by exact_mod_cast h
  by_cases h1 : y ≤ (q:ℝ)
  · rw [if_pos h1, if_pos (h1.trans this)]
  · rw [if_neg h1]; split_ifs <;> norm_num

/-- empirical CDF along the first `4^n` terms -/
noncomputable def Sseq (x : ℕ → ℝ) (q : ℚ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (4 ^ n), ind q (x i)) / ((Finset.range (4 ^ n)).card : ℝ)

lemma measurable_Sseq (q : ℚ) (n : ℕ) : Measurable (fun x : ℕ → ℝ => Sseq x q n) := by
  unfold Sseq
  exact (Finset.measurable_sum _ (fun i _ => (measurable_ind q).comp (measurable_pi_apply i))).div_const _

lemma Sseq_nonneg (x : ℕ → ℝ) (q : ℚ) (n : ℕ) : 0 ≤ Sseq x q n :=
  div_nonneg (Finset.sum_nonneg (fun i _ => ind_nonneg q _)) (Nat.cast_nonneg _)

lemma Sseq_le_one (x : ℕ → ℝ) (q : ℚ) (n : ℕ) : Sseq x q n ≤ 1 := by
  have h := abs_avg_le (Ω := Unit) (Finset.range (4 ^ n)) (fun i _ => ind q (x i))
    (fun i _ => abs_ind_le q _) ()
  exact (le_abs_self _).trans h

lemma Sseq_mono (x : ℕ → ℝ) {q r : ℚ} (h : q ≤ r) (n : ℕ) : Sseq x q n ≤ Sseq x r n :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => ind_mono h _)) (Nat.cast_nonneg _)

/-- the limiting rational CDF -/
noncomputable def Fcdf (x : ℕ → ℝ) (q : ℚ) : ℝ := limsup (fun n => Sseq x q n) atTop

lemma measurable_Fcdf : Measurable Fcdf :=
  measurable_pi_lambda _ (fun q => Measurable.limsup (fun n => measurable_Sseq q n))

noncomputable def Gm (g : ℚ → ℝ) : Measure ℝ :=
  (ProbabilityTheory.stieltjesOfMeasurableRat (fun g : ℚ → ℝ => g) measurable_id g).measure

lemma measurable_Gm : Measurable Gm :=
  ProbabilityTheory.measurable_measure_stieltjesOfMeasurableRat measurable_id

instance (g : ℚ → ℝ) : IsProbabilityMeasure (Gm g) := by unfold Gm; infer_instance

noncomputable def Lam (x : ℕ → ℝ) : Measure ℝ := Gm (Fcdf x)

lemma measurable_Lam : Measurable Lam := measurable_Gm.comp measurable_Fcdf

instance (x : ℕ → ℝ) : IsProbabilityMeasure (Lam x) := by unfold Lam; infer_instance

/-- a.s. zero infimum from vanishing integrals -/
lemma ae_inf_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (g : ℕ → Ω → ℝ) (hg : ∀ m, Measurable (g m)) (hint : ∀ m, Integrable (g m) P)
    (hnn : ∀ᵐ ω ∂P, ∀ m, 0 ≤ g m ω) (hlim : Tendsto (fun m => ∫ ω, g m ω ∂P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∃ m, g m ω < ε := by
  set h : Ω → ℝ≥0∞ := fun ω => ⨅ m, ENNReal.ofReal (g m ω)
  have hm : Measurable h := Measurable.iInf (fun m => ENNReal.measurable_ofReal.comp (hg m))
  have hle : ∀ m, ∫⁻ ω, h ω ∂P ≤ ENNReal.ofReal (∫ ω, g m ω ∂P) := by
    intro m
    rw [ofReal_integral_eq_lintegral_ofReal (hint m) (by filter_upwards [hnn] with ω hω using hω m)]
    exact lintegral_mono (fun ω => iInf_le _ m)
  have h0 : ∫⁻ ω, h ω ∂P = 0 := by
    refine le_antisymm ?_ bot_le
    have ht : Tendsto (fun m => ENNReal.ofReal (∫ ω, g m ω ∂P)) atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp hlim
    rw [ENNReal.ofReal_zero] at ht
    exact ge_of_tendsto' ht hle
  have hae := (lintegral_eq_zero_iff hm).1 h0
  filter_upwards [hae] with ω hω ε hε
  have : h ω < ENNReal.ofReal ε := by
    rw [show h ω = 0 from hω]; exact ENNReal.ofReal_pos.2 hε
  obtain ⟨m, hm⟩ := iInf_lt_iff.1 this
  exact ⟨m, (ENNReal.ofReal_lt_ofReal_iff hε).1 hm⟩

lemma Sseq_eq_avg {Ω : Type} (X : ℕ → Ω → ℝ) (q : ℚ) (n : ℕ) (ω : Ω) :
    Sseq (fun i => X i ω) q n = avg (Finset.range (4 ^ n)) (fun i ω => ind q (X i ω)) ω := rfl

lemma card_range_pow (n : ℕ) : ((Finset.range (4 ^ n)).card : ℝ) = 4 ^ n := by simp

section Contractable

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
  (hcontr : ∀ (n : ℕ) (k : Fin n → ℕ), StrictMono k →
      P.map (fun ω (i : Fin n) => X (k i) ω) = P.map (fun ω (i : Fin n) => X i ω))
include hX hcontr

lemma l2_ind (q : ℚ) (I J : Finset ℕ) (hI : I.Nonempty) (hJ : J.Nonempty) :
    ∫ ω, (avg I (fun i ω => ind q (X i ω)) ω - avg J (fun i ω => ind q (X i ω)) ω) ^ 2 ∂P
      ≤ 2 / I.card + 2 / J.card := by
  obtain ⟨h1, h2⟩ := moments X hX hcontr (ind q) (measurable_ind q)
  refine avg_diff_sq_le (fun i ω => ind q (X i ω)) (fun i => (measurable_ind q).comp (hX i))
    (fun i ω => abs_ind_le q _) (∫ ω, ind q (X 0 ω) * ind q (X 1 ω) ∂P) (∫ ω, ind q (X 0 ω) ∂P)
    h2 (fun i => by simp_rw [ind_mul_self]; exact h1 i) ?_ ?_ I J hI hJ
  · exact integral_nonneg (fun ω => mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _))
  · calc ∫ ω, ind q (X 0 ω) ∂P ≤ ∫ ω, (1:ℝ) ∂P :=
          integral_mono (integrable_of_bdd ((measurable_ind q).comp (hX 0)) 1
            (fun ω => abs_ind_le q _)) (integrable_const _) (fun ω => ind_le_one q _)
      _ = 1 := by simp


lemma Sseq_tendsto (q : ℚ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Sseq (fun i => X i ω) q n) atTop
      (𝓝 (Fcdf (fun i => X i ω) q)) := by
  set D : ℕ → Ω → ℝ := fun n ω => Sseq (fun i => X i ω) q n - Sseq (fun i => X i ω) q (n + 1)
  have hY : ∀ i, Measurable (fun ω => ind q (X i ω)) := fun i => (measurable_ind q).comp (hX i)
  have hDm : ∀ n, Measurable (D n) := fun n =>
    (measurable_avg _ _ hY).sub (measurable_avg _ _ hY)
  have hDb : ∀ n ω, |D n ω| ≤ 2 := fun n ω => by
    refine (abs_sub _ _).trans ?_
    have := abs_avg_le (Finset.range (4 ^ n)) (fun i ω => ind q (X i ω)) (fun i ω => abs_ind_le q _) ω
    have := abs_avg_le (Finset.range (4 ^ (n+1))) (fun i ω => ind q (X i ω)) (fun i ω => abs_ind_le q _) ω
    rw [Sseq_eq_avg X, Sseq_eq_avg X]; linarith
  have hD2 : ∀ n, ∫ ω, D n ω ^ 2 ∂P ≤ 4 / 4 ^ n := by
    intro n
    have h := l2_ind X hX hcontr q (Finset.range (4 ^ n)) (Finset.range (4 ^ (n + 1)))
      (by simp) (by simp)
    simp only [card_range_pow] at h
    refine (le_of_eq_of_le (by rfl) h).trans ?_
    rw [pow_succ]
    have : (0:ℝ) < 4 ^ n := by positivity
    rw [div_add_div _ _ this.ne' (by positivity), div_le_div_iff₀ (by positivity) this]
    nlinarith
  filter_upwards [ae_summable_of_sq D hDm hDb 4 (by norm_num) hD2] with ω hω
  have hc : CauchySeq (fun n => Sseq (fun i => X i ω) q n) := by
    refine cauchySeq_of_summable_dist ?_
    simpa [Real.dist_eq, D] using hω
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  have : Fcdf (fun i => X i ω) q = L := hL.limsup_eq
  rw [this]; exact hL

lemma Fcdf_comp (k : ℕ → ℕ) (hk : Function.Injective k) :
    ∀ᵐ ω ∂P, Fcdf (fun i => X (k i) ω) = Fcdf (fun i => X i ω) := by
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂P, Fcdf (fun i => X (k i) ω) q = Fcdf (fun i => X i ω) q := by
    intro q
    have hY : ∀ i, Measurable (fun ω => ind q (X i ω)) := fun i => (measurable_ind q).comp (hX i)
    set D : ℕ → Ω → ℝ := fun n ω => Sseq (fun i => X (k i) ω) q n - Sseq (fun i => X i ω) q n
    have hDe : ∀ n ω, D n ω = avg ((Finset.range (4 ^ n)).image k) (fun i ω => ind q (X i ω)) ω
        - avg (Finset.range (4 ^ n)) (fun i ω => ind q (X i ω)) ω := by
      intro n ω
      simp only [D, avg, Sseq]
      rw [Finset.sum_image (fun a _ b _ h => hk h), Finset.card_image_of_injective _ hk]
    have hDm : ∀ n, Measurable (D n) := fun n => by
      have : D n = fun ω => avg ((Finset.range (4 ^ n)).image k) (fun i ω => ind q (X i ω)) ω
        - avg (Finset.range (4 ^ n)) (fun i ω => ind q (X i ω)) ω := funext (hDe n)
      rw [this]; exact (measurable_avg _ _ hY).sub (measurable_avg _ _ hY)
    have hDb : ∀ n ω, |D n ω| ≤ 2 := fun n ω => by
      rw [hDe]; refine (abs_sub _ _).trans ?_
      have := abs_avg_le ((Finset.range (4 ^ n)).image k) (fun i ω => ind q (X i ω)) (fun i ω => abs_ind_le q _) ω
      have := abs_avg_le (Finset.range (4 ^ n)) (fun i ω => ind q (X i ω)) (fun i ω => abs_ind_le q _) ω
      linarith
    have hD2 : ∀ n, ∫ ω, D n ω ^ 2 ∂P ≤ 4 / 4 ^ n := by
      intro n
      simp_rw [hDe]
      have h := l2_ind X hX hcontr q ((Finset.range (4 ^ n)).image k) (Finset.range (4 ^ n))
        (by simp) (by simp)
      rw [Finset.card_image_of_injective _ hk, card_range_pow] at h
      refine h.trans (le_of_eq ?_); ring
    filter_upwards [ae_summable_of_sq D hDm hDb 4 (by norm_num) hD2, Sseq_tendsto X hX hcontr q]
      with ω hω hS
    have h0 : Tendsto (fun n => D n ω) atTop (𝓝 0) := by
      have := hω.tendsto_atTop_zero
      exact (tendsto_zero_iff_abs_tendsto_zero _).2 this
    have : Tendsto (fun n => Sseq (fun i => X (k i) ω) q n) atTop
        (𝓝 (0 + Fcdf (fun i => X i ω) q)) := by
      refine (h0.add hS).congr (fun n => ?_)
      simp [D]
    rw [zero_add] at this
    exact this.limsup_eq
  rw [← ae_all_iff] at hq
  filter_upwards [hq] with ω hω using funext hω

lemma integral_ind (q : ℚ) (i : ℕ) :
    ∫ ω, ind q (X i ω) ∂P = (P {ω | X 0 ω ≤ q}).toReal := by
  obtain ⟨h1, -⟩ := moments X hX hcontr (ind q) (measurable_ind q)
  rw [h1 i]
  have : (fun ω => ind q (X 0 ω)) = {ω | X 0 ω ≤ q}.indicator 1 := by
    ext ω; simp [ind, Set.indicator]
  rw [this, integral_indicator_one (measurableSet_le (hX 0) measurable_const)]
  rfl

lemma integral_Fcdf (q : ℚ) :
    ∫ ω, Fcdf (fun i => X i ω) q ∂P = (P {ω | X 0 ω ≤ q}).toReal := by
  have hlim := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n ω => Sseq (fun i => X i ω) q n) (fun _ => (1:ℝ))
    (fun n => ((measurable_Sseq q n).comp (measurable_pi_lambda _ hX)).aestronglyMeasurable)
    (integrable_const 1)
    (fun n => ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Sseq_nonneg _ _ _)]; exact Sseq_le_one _ _ _))
    (Sseq_tendsto X hX hcontr q)
  have hconst : ∀ n, ∫ ω, Sseq (fun i => X i ω) q n ∂P = (P {ω | X 0 ω ≤ q}).toReal := by
    intro n
    simp only [Sseq]
    rw [integral_div, integral_finsetSum _ (fun i _ =>
      integrable_of_bdd (f := fun ω => ind q (X i ω)) ((measurable_ind q).comp (hX i)) 1
        (fun ω => abs_ind_le q _))]
    simp_rw [integral_ind X hX hcontr q]
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
  simp_rw [hconst] at hlim
  exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm

lemma Fcdf_props :
    ∀ᵐ ω ∂P, (∀ q, 0 ≤ Fcdf (fun i => X i ω) q ∧ Fcdf (fun i => X i ω) q ≤ 1) ∧
      Monotone (Fcdf (fun i => X i ω)) := by
  have h := ae_all_iff.2 (Sseq_tendsto X hX hcontr)
  filter_upwards [h] with ω hω
  refine ⟨fun q => ⟨ge_of_tendsto' (hω q) (fun n => Sseq_nonneg _ _ _),
    le_of_tendsto' (hω q) (fun n => Sseq_le_one _ _ _)⟩, fun q r hqr => ?_⟩
  exact le_of_tendsto_of_tendsto' (hω q) (hω r) (fun n => Sseq_mono _ hqr n)

lemma integrable_Fcdf (q : ℚ) : Integrable (fun ω => Fcdf (fun i => X i ω) q) P := by
  refine (integrable_const (1:ℝ)).mono' ((measurable_pi_apply q).comp
    (measurable_Fcdf.comp (measurable_pi_lambda _ hX))).aestronglyMeasurable ?_
  filter_upwards [Fcdf_props X hX hcontr] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (hω.1 q).1]; exact (hω.1 q).2

lemma measurable_Fcdf_q (q : ℚ) : Measurable (fun ω => Fcdf (fun i => X i ω) q) :=
  (measurable_pi_apply q).comp (measurable_Fcdf.comp (measurable_pi_lambda _ hX))

lemma isRatStieltjes :
    ∀ᵐ ω ∂P, ProbabilityTheory.IsRatStieltjesPoint (fun g : ℚ → ℝ => g) (Fcdf (fun i => X i ω)) := by
  have hX0 := hX 0
  have hmeas : ∀ q : ℚ, MeasurableSet {ω | X 0 ω ≤ (q:ℝ)} := fun q =>
    measurableSet_le hX0 measurable_const
  -- limit at +∞
  have htop : ∀ᵐ ω ∂P, ∀ ε > 0, ∃ m : ℕ, 1 - Fcdf (fun i => X i ω) (m : ℚ) < ε := by
    refine ae_inf_zero (fun m ω => 1 - Fcdf (fun i => X i ω) (m : ℚ))
      (fun m => measurable_const.sub (measurable_Fcdf_q X hX hcontr _))
      (fun m => (integrable_const 1).sub (integrable_Fcdf X hX hcontr _)) ?_ ?_
    · filter_upwards [Fcdf_props X hX hcontr] with ω hω m using by linarith [(hω.1 (m:ℚ)).2]
    · simp_rw [integral_sub (integrable_const 1) (integrable_Fcdf X hX hcontr _),
        integral_Fcdf X hX hcontr]
      simp only [integral_const, smul_eq_mul, mul_one, probReal_univ]
      have hmono : Monotone (fun m : ℕ => {ω | X 0 ω ≤ ((m : ℚ) : ℝ)}) := fun a b hab ω hω => by
        simp only [Set.mem_ofPred_eq] at *
        exact hω.trans (by exact_mod_cast hab)
      have hU : (⋃ m : ℕ, {ω | X 0 ω ≤ ((m : ℚ) : ℝ)}) = Set.univ := by
        ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        obtain ⟨m, hm⟩ := exists_nat_ge (X 0 ω); exact ⟨m, by exact_mod_cast hm⟩
      have := tendsto_measure_iUnion_atTop (μ := P) hmono
      rw [hU, measure_univ] at this
      have h2 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp this
      have h3 := (tendsto_const_nhds (x := (1:ℝ))).sub h2
      simpa [Function.comp_def] using h3
  have hbot : ∀ᵐ ω ∂P, ∀ ε > 0, ∃ m : ℕ, Fcdf (fun i => X i ω) (-(m : ℚ)) < ε := by
    refine ae_inf_zero (fun m ω => Fcdf (fun i => X i ω) (-(m : ℚ)))
      (fun m => measurable_Fcdf_q X hX hcontr _)
      (fun m => integrable_Fcdf X hX hcontr _) ?_ ?_
    · filter_upwards [Fcdf_props X hX hcontr] with ω hω m using (hω.1 _).1
    · simp_rw [integral_Fcdf X hX hcontr]
      have hanti : Antitone (fun m : ℕ => {ω | X 0 ω ≤ ((-(m : ℚ) : ℚ) : ℝ)}) := fun a b hab ω hω => by
        simp only [Set.mem_ofPred_eq] at *
        refine hω.trans ?_
        push_cast; linarith [(Nat.cast_le (α := ℝ)).2 hab]
      have hI : (⋂ m : ℕ, {ω | X 0 ω ≤ ((-(m : ℚ) : ℚ) : ℝ)}) = ∅ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_forall, not_le]
        obtain ⟨m, hm⟩ := exists_nat_gt (-X 0 ω); exact ⟨m, by push_cast; linarith⟩
      have := tendsto_measure_iInter_atTop (μ := P) (fun m => (hmeas _).nullMeasurableSet) hanti
        ⟨0, measure_ne_top _ _⟩
      rw [hI, measure_empty] at this
      have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
      simpa [Function.comp_def] using h2
  have hright : ∀ t : ℚ, ∀ᵐ ω ∂P, ∀ ε > 0, ∃ m : ℕ,
      Fcdf (fun i => X i ω) (t + 1 / ((m : ℚ) + 1)) - Fcdf (fun i => X i ω) t < ε := by
    intro t
    refine ae_inf_zero (fun m ω => Fcdf (fun i => X i ω) (t + 1 / ((m : ℚ) + 1)) -
        Fcdf (fun i => X i ω) t)
      (fun m => (measurable_Fcdf_q X hX hcontr _).sub (measurable_Fcdf_q X hX hcontr _))
      (fun m => (integrable_Fcdf X hX hcontr _).sub (integrable_Fcdf X hX hcontr _)) ?_ ?_
    · filter_upwards [Fcdf_props X hX hcontr] with ω hω m
      have : t ≤ t + 1 / ((m : ℚ) + 1) := by
        have : (0:ℚ) < 1 / ((m:ℚ) + 1) := by positivity
        linarith
      linarith [hω.2 this]
    · simp_rw [integral_sub (integrable_Fcdf X hX hcontr _) (integrable_Fcdf X hX hcontr _),
        integral_Fcdf X hX hcontr]
      have hanti : Antitone (fun m : ℕ => {ω | X 0 ω ≤ ((t + 1 / ((m : ℚ) + 1) : ℚ) : ℝ)}) :=
        fun a b hab ω hω => by
          simp only [Set.mem_ofPred_eq] at *
          refine hω.trans ?_
          have : (1:ℚ) / ((b:ℚ) + 1) ≤ 1 / ((a:ℚ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
          exact_mod_cast (by linarith : t + 1 / ((b:ℚ) + 1) ≤ t + 1 / ((a:ℚ) + 1))
      have hI : (⋂ m : ℕ, {ω | X 0 ω ≤ ((t + 1 / ((m : ℚ) + 1) : ℚ) : ℝ)}) = {ω | X 0 ω ≤ t} := by
        ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        constructor
        · intro h
          refine le_of_forall_pos_lt_add (fun ε hε => ?_)
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
          have := h m
          push_cast at this
          linarith
        · intro h m
          have : (0:ℝ) < 1 / ((m:ℝ) + 1) := by positivity
          push_cast; linarith
      have := tendsto_measure_iInter_atTop (μ := P) (fun m => (hmeas _).nullMeasurableSet) hanti
        ⟨0, measure_ne_top _ _⟩
      rw [hI] at this
      have h2 := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp this
      have h3 := h2.sub (tendsto_const_nhds (x := (P {ω | X 0 ω ≤ (t:ℝ)}).toReal))
      simpa [Function.comp_def] using h3
  filter_upwards [htop, hbot, ae_all_iff.2 hright, Fcdf_props X hX hcontr] with ω h1 h2 h3 h4
  set f := Fcdf (fun i => X i ω)
  refine ⟨h4.2, ?_, ?_, ?_⟩
  · rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun a ha => Eventually.of_forall (fun q => lt_of_le_of_lt (h4.1 q).2 ha)⟩
    obtain ⟨m, hm⟩ := h1 (1 - a) (by linarith)
    exact eventually_atTop.2 ⟨(m:ℚ), fun q hq => by linarith [h4.2 hq]⟩
  · rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall (fun q => lt_of_lt_of_le ha (h4.1 q).1), fun a ha => ?_⟩
    obtain ⟨m, hm⟩ := h2 a ha
    exact eventually_atBot.2 ⟨-(m:ℚ), fun q hq => lt_of_le_of_lt (h4.2 hq) hm⟩
  · intro t
    haveI : Nonempty (Set.Ioi t) := ⟨⟨t + 1, by simp⟩⟩
    have hbdd : BddBelow (Set.range fun r : Set.Ioi t => f r) :=
      ⟨f t, by rintro _ ⟨r, rfl⟩; exact h4.2 (le_of_lt r.2)⟩
    refine le_antisymm ?_ (le_ciInf (fun r => h4.2 (le_of_lt r.2)))
    refine le_of_forall_pos_lt_add (fun ε hε => ?_)
    obtain ⟨m, hm⟩ := h3 t ε hε
    have hmem : t + 1 / ((m:ℚ) + 1) ∈ Set.Ioi t := by
      simp only [Set.mem_Ioi]; have : (0:ℚ) < 1 / ((m:ℚ) + 1) := by positivity
      linarith
    calc (⨅ r : Set.Ioi t, f r) ≤ f (t + 1 / ((m:ℚ) + 1)) := ciInf_le hbdd ⟨_, hmem⟩
      _ < f t + ε := by linarith

end Contractable

end PhyloCSP.DFAux


set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PhyloCSP.DFAux

/-- the generating sets `(-∞, q]` and `ℝ` -/
def Aset : Option ℚ → Set ℝ
  | some q => Set.Iic (q : ℝ)
  | none => Set.univ

noncomputable def indo : Option ℚ → ℝ → ℝ
  | some q => ind q
  | none => fun _ => 1

noncomputable def Fo (x : ℕ → ℝ) : Option ℚ → ℝ
  | some q => ProbabilityTheory.stieltjesOfMeasurableRat (fun g : ℚ → ℝ => g) measurable_id
      (Fcdf x) (q : ℝ)
  | none => 1

lemma measurableSet_Aset (o : Option ℚ) : MeasurableSet (Aset o) := by
  cases o <;> simp [Aset, measurableSet_Iic]

lemma measurable_indo (o : Option ℚ) : Measurable (indo o) := by
  cases o
  · exact measurable_const
  · exact measurable_ind _

lemma indo_eq_indicator (o : Option ℚ) (y : ℝ) : indo o y = (Aset o).indicator (fun _ => (1:ℝ)) y := by
  cases o <;> simp [indo, Aset, ind, Set.indicator]

lemma indo_nonneg (o : Option ℚ) (y : ℝ) : 0 ≤ indo o y := by
  rw [indo_eq_indicator]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma indo_le_one (o : Option ℚ) (y : ℝ) : indo o y ≤ 1 := by
  rw [indo_eq_indicator]; exact Set.indicator_le_self' (fun _ _ => zero_le_one) _ |>.trans (le_refl _)

lemma abs_indo_le (o : Option ℚ) (y : ℝ) : |indo o y| ≤ 1 := by
  rw [abs_of_nonneg (indo_nonneg o y)]; exact indo_le_one o y

lemma Fo_nonneg (x : ℕ → ℝ) (o : Option ℚ) : 0 ≤ Fo x o := by
  cases o
  · simp [Fo]
  · exact ProbabilityTheory.stieltjesOfMeasurableRat_nonneg _ _ _

lemma Fo_le_one (x : ℕ → ℝ) (o : Option ℚ) : Fo x o ≤ 1 := by
  cases o
  · simp [Fo]
  · exact ProbabilityTheory.stieltjesOfMeasurableRat_le_one _ _ _

lemma measurable_Fo (o : Option ℚ) : Measurable (fun x : ℕ → ℝ => Fo x o) := by
  cases o
  · exact measurable_const
  · exact (ProbabilityTheory.measurable_stieltjesOfMeasurableRat measurable_id _).comp measurable_Fcdf

lemma Lam_Aset (x : ℕ → ℝ) (o : Option ℚ) : Lam x (Aset o) = ENNReal.ofReal (Fo x o) := by
  cases o
  · simp [Aset, Fo]
  · simp only [Lam, Gm, Aset, Fo]
    exact ProbabilityTheory.measure_stieltjesOfMeasurableRat_Iic _ _ _

lemma Fo_some_eq {x : ℕ → ℝ}
    (h : ProbabilityTheory.IsRatStieltjesPoint (fun g : ℚ → ℝ => g) (Fcdf x)) (q : ℚ) :
    Fo x (some q) = Fcdf x q := by
  simp only [Fo]
  rw [ProbabilityTheory.stieltjesOfMeasurableRat_eq,
    ProbabilityTheory.toRatCDF_of_isRatStieltjesPoint h]

/-- block average over `[iN, iN+N)` -/
noncomputable def Bf {Ω : Type} (X : ℕ → Ω → ℝ) (o : Option ℚ) (N i : ℕ) (ω : Ω) : ℝ :=
  (∑ c : Fin N, indo o (X (i * N + c) ω)) / N

lemma Bf_eq_avg {Ω : Type} (X : ℕ → Ω → ℝ) (o : Option ℚ) (N i : ℕ) (ω : Ω) :
    Bf X o N i ω = avg ((Finset.range N).image (fun c => i * N + c)) (fun t ω => indo o (X t ω)) ω := by
  simp only [Bf, avg]
  rw [Finset.sum_image (fun a _ b _ h => by simpa using h),
    Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range,
    Fin.sum_univ_eq_sum_range (fun c => indo o (X (i * N + c) ω)) N]

section Contractable

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
  (hcontr : ∀ (n : ℕ) (k : Fin n → ℕ), StrictMono k →
      P.map (fun ω (i : Fin n) => X (k i) ω) = P.map (fun ω (i : Fin n) => X i ω))
include hX hcontr

lemma Bf_tendsto (o : Option ℚ) (i : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun m => Bf X o (4 ^ m) i ω) atTop (𝓝 (Fo (fun t => X t ω) o)) := by
  cases o with
  | none =>
    refine ae_of_all _ (fun ω => ?_)
    have : ∀ m, Bf X none (4 ^ m) i ω = 1 := fun m => by
      simp only [Bf, indo, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      have : ((4 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    simp only [this, Fo]; exact tendsto_const_nhds
  | some q =>
    have hY : ∀ t, Measurable (fun ω => ind q (X t ω)) := fun t => (measurable_ind q).comp (hX t)
    set D : ℕ → Ω → ℝ := fun m ω => Bf X (some q) (4 ^ m) i ω - Sseq (fun t => X t ω) q m
    have hDe : ∀ m ω, D m ω =
        avg ((Finset.range (4 ^ m)).image (fun c => i * 4 ^ m + c)) (fun t ω => ind q (X t ω)) ω
        - avg (Finset.range (4 ^ m)) (fun t ω => ind q (X t ω)) ω := fun m ω => by
      simp only [D, Bf_eq_avg, Sseq_eq_avg X]; rfl
    have hDm : ∀ m, Measurable (D m) := fun m => by
      rw [show D m = _ from funext (hDe m)]
      exact (measurable_avg _ _ hY).sub (measurable_avg _ _ hY)
    have hDb : ∀ m ω, |D m ω| ≤ 2 := fun m ω => by
      rw [hDe]; refine (abs_sub _ _).trans ?_
      have := abs_avg_le ((Finset.range (4 ^ m)).image (fun c => i * 4 ^ m + c))
        (fun t ω => ind q (X t ω)) (fun t ω => abs_ind_le q _) ω
      have := abs_avg_le (Finset.range (4 ^ m)) (fun t ω => ind q (X t ω)) (fun t ω => abs_ind_le q _) ω
      linarith
    have hD2 : ∀ m, ∫ ω, D m ω ^ 2 ∂P ≤ 4 / 4 ^ m := by
      intro m
      simp_rw [hDe]
      have h := l2_ind X hX hcontr q ((Finset.range (4 ^ m)).image (fun c => i * 4 ^ m + c))
        (Finset.range (4 ^ m)) (by simp) (by simp)
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), card_range_pow] at h
      refine h.trans (le_of_eq ?_); ring
    filter_upwards [ae_summable_of_sq D hDm hDb 4 (by norm_num) hD2, Sseq_tendsto X hX hcontr q,
      isRatStieltjes X hX hcontr] with ω hω hS hR
    have h0 : Tendsto (fun m => D m ω) atTop (𝓝 0) :=
      (tendsto_zero_iff_abs_tendsto_zero _).2 hω.tendsto_atTop_zero
    rw [Fo_some_eq hR]
    have := h0.add hS
    rw [zero_add] at this
    refine this.congr (fun m => ?_)
    simp [D]

omit hcontr in
lemma Bf_bounds (o : Option ℚ) (N i : ℕ) (ω : Ω) : 0 ≤ Bf X o N i ω ∧ Bf X o N i ω ≤ 1 := by
  rw [Bf_eq_avg]
  refine ⟨?_, (le_abs_self _).trans (abs_avg_le _ _ (fun t ω => abs_indo_le o _) ω)⟩
  exact div_nonneg (Finset.sum_nonneg (fun t _ => indo_nonneg o _)) (Nat.cast_nonneg _)

omit hcontr in
lemma measurable_Bf (o : Option ℚ) (N i : ℕ) : Measurable (Bf X o N i) := by
  unfold Bf
  exact (Finset.measurable_sum _ (fun c _ => (measurable_indo o).comp (hX _))).div_const _

/-- Step A: the shift identity -/
lemma shift_identity (n : ℕ) (o : Fin n → Option ℚ) (W : Set (Measure ℝ)) (hW : MeasurableSet W)
    (j k : Fin n → ℕ) (hj : StrictMono j) (hk : StrictMono k) :
    ∫ ω, W.indicator (fun _ => (1:ℝ)) (Lam (fun t => X t ω)) * ∏ i, indo (o i) (X (j i) ω) ∂P =
    ∫ ω, W.indicator (fun _ => (1:ℝ)) (Lam (fun t => X t ω)) * ∏ i, indo (o i) (X (k i) ω) ∂P := by
  set Φ : (ℕ → ℝ) → ℝ := fun y => W.indicator (fun _ => (1:ℝ)) (Lam (fun t => y (n + t))) *
    ∏ i : Fin n, indo (o i) (y i) with hΦ
  have hΦm : Measurable Φ := by
    refine Measurable.mul ?_ (Finset.measurable_prod _ (fun i _ =>
      (measurable_indo (o i)).comp (measurable_pi_apply _)))
    exact (measurable_const.indicator hW).comp
      (measurable_Lam.comp (measurable_pi_lambda _ (fun t => measurable_pi_apply _)))
  have key : ∀ j : Fin n → ℕ, StrictMono j →
      ∫ ω, W.indicator (fun _ => (1:ℝ)) (Lam (fun t => X t ω)) * ∏ i, indo (o i) (X (j i) ω) ∂P =
      ∫ ω, Φ (fun t => X t ω) ∂P := by
    intro j hj
    set M := ∑ i, j i + 1
    have hjM : ∀ i, j i < M := fun i => Nat.lt_succ_of_le
      (Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    let κ : ℕ → ℕ := fun t => if h : t < n then j ⟨t, h⟩ else M + t
    have hκ : StrictMono κ := by
      intro a b hab
      simp only [κ]
      by_cases ha : a < n
      · by_cases hb : b < n
        · rw [dif_pos ha, dif_pos hb]; exact hj (by simpa using hab)
        · rw [dif_pos ha, dif_neg hb]; exact (hjM _).trans_le (Nat.le_add_right _ _)
      · have hb : ¬ b < n := fun hb => ha (hab.trans hb)
        rw [dif_neg ha, dif_neg hb]; omega
    rw [← integral_comp_strictMono_seq X hX hcontr κ hκ Φ hΦm]
    have hinj : Function.Injective (fun t => M + (n + t)) := fun a b h => by simpa using h
    refine integral_congr_ae ?_
    filter_upwards [Fcdf_comp X hX hcontr (fun t => M + (n + t)) hinj] with ω hω
    simp only [hΦ, κ]
    have e1 : (fun t => X (if h : n + t < n then j ⟨n + t, h⟩ else M + (n + t)) ω) =
        fun t => X (M + (n + t)) ω := by
      funext t; rw [dif_neg (by omega)]
    have e2 : ∀ i : Fin n, X (if h : (i : ℕ) < n then j ⟨i, h⟩ else M + i) ω = X (j i) ω := by
      intro i; rw [dif_pos i.2]
    rw [e1]
    simp only [e2]
    congr 2
    simp only [Lam]; rw [hω]
  rw [key j hj, key k hk]

end Contractable

end PhyloCSP.DFAux


set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PhyloCSP.DFAux

open Classical in
lemma ind1_apply {α : Type} (s : Set α) (a : α) :
    s.indicator (fun _ => (1:ℝ)) a = if a ∈ s then 1 else 0 := Set.indicator_apply _ _ _

open Classical in
lemma ind1_apply' {α : Type} (s : Set α) (a : α) :
    s.indicator (1 : α → ℝ) a = if a ∈ s then 1 else 0 := Set.indicator_apply _ _ _

lemma abs_ind1_le {α : Type} (s : Set α) (a : α) : |s.indicator (fun _ => (1:ℝ)) a| ≤ 1 := by
  rw [ind1_apply]; split_ifs <;> norm_num

open Classical in
lemma prod_indo {n : ℕ} (o : Fin n → Option ℚ) (y : Fin n → ℝ) :
    ∏ i, indo (o i) (y i) = if ∀ i, y i ∈ Aset (o i) then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one (fun i _ => by rw [indo_eq_indicator, Set.indicator_of_mem (h i)])
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [indo_eq_indicator, Set.indicator_of_notMem hi])

section Contractable

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
  (hcontr : ∀ (n : ℕ) (k : Fin n → ℕ), StrictMono k →
      P.map (fun ω (i : Fin n) => X (k i) ω) = P.map (fun ω (i : Fin n) => X i ω))
include hX hcontr

omit hcontr in
lemma block_identity (n : ℕ) (o : Fin n → Option ℚ) (Hf : Ω → ℝ) (hHf : Measurable Hf)
    (hHb : ∀ ω, |Hf ω| ≤ 1) (C : ℝ)
    (hA : ∀ j : Fin n → ℕ, StrictMono j → ∫ ω, Hf ω * ∏ i, indo (o i) (X (j i) ω) ∂P = C)
    (N : ℕ) (hN : 0 < N) :
    ∫ ω, Hf ω * ∏ i : Fin n, Bf X (o i) N i ω ∂P = C := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have e : ∀ ω, Hf ω * ∏ i : Fin n, Bf X (o i) N i ω = (1 / (N:ℝ)) ^ n *
      ∑ cc : Fin n → Fin N, Hf ω * ∏ i, indo (o i) (X (i * N + cc i) ω) := by
    intro ω
    have : ∀ i : Fin n, Bf X (o i) N i ω = (1 / (N:ℝ)) * ∑ c : Fin N, indo (o i) (X (i * N + c) ω) := by
      intro i; simp only [Bf]; ring
    simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun cc _ => by ring)
  simp_rw [e]
  rw [integral_const_mul, integral_finsetSum _ (fun cc _ => ?_)]
  · have hterm : ∀ cc : Fin n → Fin N,
        ∫ ω, Hf ω * ∏ i, indo (o i) (X (i * N + cc i) ω) ∂P = C := by
      intro cc
      refine hA (fun i => i * N + cc i) ?_
      intro a b hab
      have h1 : (a:ℕ) + 1 ≤ b := hab
      have h2 : ((a:ℕ) + 1) * N ≤ (b:ℕ) * N := Nat.mul_le_mul_right N h1
      have h3 : (cc a : ℕ) < N := (cc a).2
      simp only
      nlinarith
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rw [← mul_assoc, ← mul_pow, one_div_mul_cancel hNr.ne', one_pow, one_mul]
  · refine integrable_of_bdd (hHf.mul (Finset.measurable_prod _ (fun i _ =>
      (measurable_indo _).comp (hX _)))) 1 (fun ω => ?_)
    rw [abs_mul, Finset.abs_prod]
    have : ∏ i, |indo (o i) (X (i * N + cc i) ω)| ≤ 1 :=
      Finset.prod_le_one (fun i _ => abs_nonneg _) (fun i _ => abs_indo_le _ _)
    nlinarith [hHb ω, abs_nonneg (Hf ω), Finset.prod_nonneg (fun i (_ : i ∈ Finset.univ) =>
      abs_nonneg (indo (o i) (X (i * N + cc i) ω)))]

lemma joint_real (n : ℕ) (k : Fin n → ℕ) (hk : StrictMono k) (o : Fin n → Option ℚ)
    (W : Set (Measure ℝ)) (hW : MeasurableSet W) :
    ∫ ω, W.indicator (fun _ => (1:ℝ)) (Lam (fun t => X t ω)) * ∏ i, indo (o i) (X (k i) ω) ∂P =
    ∫ ω, W.indicator (fun _ => (1:ℝ)) (Lam (fun t => X t ω)) * ∏ i, Fo (fun t => X t ω) (o i) ∂P := by
  set Hf : Ω → ℝ := fun ω => W.indicator (fun _ => (1:ℝ)) (Lam (fun t => X t ω)) with hHfdef
  have hHf : Measurable Hf := (measurable_const.indicator hW).comp
    (measurable_Lam.comp (measurable_pi_lambda _ hX))
  have hHb : ∀ ω, |Hf ω| ≤ 1 := fun ω => abs_ind1_le _ _
  set C := ∫ ω, Hf ω * ∏ i, indo (o i) (X (k i) ω) ∂P
  have hm : ∀ m : ℕ, ∫ ω, Hf ω * ∏ i : Fin n, Bf X (o i) (4 ^ m) i ω ∂P = C := fun m =>
    block_identity X hX n o Hf hHf hHb C
      (fun j hj => shift_identity X hX hcontr n o W hW j k hj hk) (4 ^ m) (by positivity)
  have hlim := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun m ω => Hf ω * ∏ i : Fin n, Bf X (o i) (4 ^ m) i ω)
    (f := fun ω => Hf ω * ∏ i, Fo (fun t => X t ω) (o i)) (fun _ => (1:ℝ))
    (fun m => (hHf.mul (Finset.measurable_prod _ (fun i _ =>
      measurable_Bf X hX _ _ _))).aestronglyMeasurable)
    (integrable_const 1)
    (fun m => ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
      have : ∏ i, |Bf X (o i) (4 ^ m) i ω| ≤ 1 :=
        Finset.prod_le_one (fun i _ => abs_nonneg _) (fun i _ => by
          rw [abs_of_nonneg (Bf_bounds X hX _ _ _ ω).1]; exact (Bf_bounds X hX _ _ _ ω).2)
      nlinarith [hHb ω, abs_nonneg (Hf ω), Finset.prod_nonneg (fun i (_ : i ∈ Finset.univ) =>
        abs_nonneg (Bf X (o i) (4 ^ m) i ω))]))
    (by
      have h := ae_all_iff.2 (fun i : Fin n => Bf_tendsto X hX hcontr (o i) i)
      filter_upwards [h] with ω hω
      exact (tendsto_finsetProd _ (fun i _ => hω i)).const_mul _)
  simp_rw [hm] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

lemma joint_meas_pi (n : ℕ) (k : Fin n → ℕ) (hk : StrictMono k) (o : Fin n → Option ℚ)
    (W : Set (Measure ℝ)) (hW : MeasurableSet W) :
    P {ω | Lam (fun t => X t ω) ∈ W ∧ ∀ i, X (k i) ω ∈ Aset (o i)} =
      ∫⁻ ω in {ω | Lam (fun t => X t ω) ∈ W}, ∏ i, Lam (fun t => X t ω) (Aset (o i)) ∂P := by
  have hLm : Measurable (fun ω => Lam (fun t => X t ω)) :=
    measurable_Lam.comp (measurable_pi_lambda _ hX)
  have hS : MeasurableSet {ω | Lam (fun t => X t ω) ∈ W} := hLm hW
  have hE : MeasurableSet {ω | Lam (fun t => X t ω) ∈ W ∧ ∀ i, X (k i) ω ∈ Aset (o i)} := by
    have : {ω | Lam (fun t => X t ω) ∈ W ∧ ∀ i, X (k i) ω ∈ Aset (o i)} =
        {ω | Lam (fun t => X t ω) ∈ W} ∩ ⋂ i, (X (k i)) ⁻¹' Aset (o i) := by
      ext ω; simp
    rw [this]; exact hS.inter (MeasurableSet.iInter (fun i => (hX _) (measurableSet_Aset _)))
  have hj := joint_real X hX hcontr n k hk o W hW
  -- left side
  have hL : (fun ω => W.indicator (fun _ => (1:ℝ)) (Lam (fun t => X t ω)) *
      ∏ i, indo (o i) (X (k i) ω)) =
      {ω | Lam (fun t => X t ω) ∈ W ∧ ∀ i, X (k i) ω ∈ Aset (o i)}.indicator 1 := by
    funext ω
    rw [prod_indo o (fun i => X (k i) ω), ind1_apply, ind1_apply']
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> simp_all
  rw [hL, integral_indicator_one hE] at hj
  have hR : (fun ω => ∏ i, Lam (fun t => X t ω) (Aset (o i))) =
      fun ω => ENNReal.ofReal (∏ i, Fo (fun t => X t ω) (o i)) := by
    funext ω
    simp_rw [Lam_Aset]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Fo_nonneg _ _)]
  rw [hR, ← lintegral_indicator hS]
  have hR2 : {ω | Lam (fun t => X t ω) ∈ W}.indicator
      (fun ω => ENNReal.ofReal (∏ i, Fo (fun t => X t ω) (o i))) =
      fun ω => ENNReal.ofReal (W.indicator (fun _ => (1:ℝ)) (Lam (fun t => X t ω)) *
        ∏ i, Fo (fun t => X t ω) (o i)) := by
    funext ω
    classical
    rw [Set.indicator_apply, ind1_apply]
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> simp
  rw [hR2, ← ofReal_integral_eq_lintegral_ofReal, ← hj, measureReal_def, ENNReal.ofReal_toReal
    (measure_ne_top _ _)]
  · refine integrable_of_bdd ((((measurable_const.indicator hW).comp hLm)).mul
      (Finset.measurable_prod _ (fun i _ => (measurable_Fo _).comp (measurable_pi_lambda _ hX))))
      1 (fun ω => ?_)
    rw [abs_mul, Finset.abs_prod]
    have h1 : |W.indicator (fun _ => (1:ℝ)) (Lam (fun t => X t ω))| ≤ 1 := abs_ind1_le _ _
    have : ∏ i, |Fo (fun t => X t ω) (o i)| ≤ 1 :=
      Finset.prod_le_one (fun i _ => abs_nonneg _) (fun i _ => by
        rw [abs_of_nonneg (Fo_nonneg _ _)]; exact Fo_le_one _ _)
    nlinarith [abs_nonneg (W.indicator (fun _ => (1:ℝ)) (Lam (fun t => X t ω))),
      Finset.prod_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (Fo (fun t => X t ω) (o i)))]
  · refine ae_of_all _ (fun ω => mul_nonneg ?_ (Finset.prod_nonneg (fun i _ => Fo_nonneg _ _)))
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

end Contractable

end PhyloCSP.DFAux


set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PhyloCSP.DFAux

lemma isPiSystem_Aset : IsPiSystem (Set.range Aset) := by
  rintro _ ⟨o, rfl⟩ _ ⟨o', rfl⟩ _
  cases o with
  | none => exact ⟨o', by simp [Aset]⟩
  | some q =>
    cases o' with
    | none => exact ⟨some q, by simp [Aset]⟩
    | some r => exact ⟨some (min q r), by simp [Aset, Set.Iic_inter_Iic, Rat.cast_min]⟩

lemma generate_Aset : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom (Set.range Aset) := by
  apply le_antisymm
  · rw [BorelSpace.measurable_eq (α := ℝ), Real.borel_eq_generateFrom_Iic_rat]
    refine MeasurableSpace.generateFrom_mono ?_
    intro s hs
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hs
    obtain ⟨q, rfl⟩ := hs
    exact ⟨some q, rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨o, rfl⟩; exact measurableSet_Aset o

section Contractable

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
  (hcontr : ∀ (n : ℕ) (k : Fin n → ℕ), StrictMono k →
      P.map (fun ω (i : Fin n) => X (k i) ω) = P.map (fun ω (i : Fin n) => X i ω))
include hX hcontr

lemma joint_gen_aux (n : ℕ) (k : Fin n → ℕ) (hk : StrictMono k)
    (W : Set (Measure ℝ)) (hW : MeasurableSet W) : ∀ m : ℕ, ∀ A : Fin n → Set ℝ,
      (∀ i, MeasurableSet (A i)) → (∀ i : Fin n, m ≤ i.val → ∃ o, A i = Aset o) →
      P {ω | Lam (fun t => X t ω) ∈ W ∧ ∀ i, X (k i) ω ∈ A i} =
        ∫⁻ ω in {ω | Lam (fun t => X t ω) ∈ W}, ∏ i, Lam (fun t => X t ω) (A i) ∂P := by
  have hLm : Measurable (fun ω => Lam (fun t => X t ω)) :=
    measurable_Lam.comp (measurable_pi_lambda _ hX)
  have hS : MeasurableSet {ω | Lam (fun t => X t ω) ∈ W} := hLm hW
  intro m
  induction m with
  | zero =>
    intro A _ hAr
    choose o ho using fun i : Fin n => hAr i (Nat.zero_le _)
    have : A = fun i => Aset (o i) := funext ho
    subst this
    exact joint_meas_pi X hX hcontr n k hk o W hW
  | succ m ih =>
    intro A hA hAr
    by_cases hm : m < n
    swap
    · exact ih A hA (fun i hi => absurd (lt_of_le_of_lt hi i.2) hm)
    classical
    set j : Fin n := ⟨m, hm⟩
    set E' : Set Ω := {ω | Lam (fun t => X t ω) ∈ W ∧ ∀ i ∈ Finset.univ.erase j, X (k i) ω ∈ A i}
    have hE' : MeasurableSet E' := by
      have : E' = {ω | Lam (fun t => X t ω) ∈ W} ∩ ⋂ i ∈ Finset.univ.erase j, (X (k i)) ⁻¹' A i := by
        ext ω; simp [E']
      rw [this]
      exact hS.inter (Finset.measurableSet_biInter _ (fun i _ => (hX _) (hA i)))
    set g : Ω → ℝ≥0∞ := fun ω => ∏ i ∈ Finset.univ.erase j, Lam (fun t => X t ω) (A i)
    have hg : Measurable g := Finset.measurable_prod _ (fun i _ => (Measure.measurable_coe (hA i)).comp hLm)
    set μ1 : Measure ℝ := (P.restrict E').map (X (k j))
    set μ2 : Measure ℝ := ((P.restrict {ω | Lam (fun t => X t ω) ∈ W}).withDensity g).bind
      (fun ω => Lam (fun t => X t ω))
    have hμ1 : ∀ B, MeasurableSet B → μ1 B = P {ω | Lam (fun t => X t ω) ∈ W ∧
        ∀ i, X (k i) ω ∈ Function.update A j B i} := by
      intro B hB
      rw [Measure.map_apply (hX _) hB, Measure.restrict_apply ((hX _) hB)]
      congr 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, E', Finset.mem_erase,
        Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hB', hW', hrest⟩
        refine ⟨hW', fun i => ?_⟩
        by_cases hij : i = j
        · subst hij; simpa using hB'
        · rw [Function.update_of_ne hij]; exact hrest i hij
      · rintro ⟨hW', hall⟩
        refine ⟨by simpa using hall j, hW', fun i hij => ?_⟩
        have := hall i; rwa [Function.update_of_ne hij] at this
    have hμ2 : ∀ B, MeasurableSet B → μ2 B = ∫⁻ ω in {ω | Lam (fun t => X t ω) ∈ W},
        ∏ i, Lam (fun t => X t ω) (Function.update A j B i) ∂P := by
      intro B hB
      rw [Measure.bind_apply hB hLm.aemeasurable,
        lintegral_withDensity_eq_lintegral_mul _ hg
          (show Measurable (fun ω => Lam (fun t => X t ω) B) from (Measure.measurable_coe hB).comp hLm)]
      refine lintegral_congr (fun ω => ?_)
      simp only [Pi.mul_apply, g, Function.comp_apply]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self, mul_comm]
      congr 1
      refine Finset.prod_congr rfl (fun i hi => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hfin : IsFiniteMeasure μ1 := inferInstance
    have heq : μ1 = μ2 := by
      refine ext_of_generate_finite (Set.range Aset) generate_Aset isPiSystem_Aset ?_ ?_
      · rintro _ ⟨o, rfl⟩
        rw [hμ1 _ (measurableSet_Aset o), hμ2 _ (measurableSet_Aset o)]
        refine ih _ (fun i => ?_) (fun i hi => ?_)
        · by_cases hij : i = j
          · subst hij; simpa using measurableSet_Aset o
          · rw [Function.update_of_ne hij]; exact hA i
        · by_cases hij : i = j
          · subst hij; exact ⟨o, by simp⟩
          · rw [Function.update_of_ne hij]
            refine hAr i ?_
            have : i.val ≠ m := fun h => hij (Fin.ext h)
            omega
      · have := (hμ1 _ (measurableSet_Aset none)).trans
          ((ih _ (fun i => ?_) (fun i hi => ?_)).trans (hμ2 _ (measurableSet_Aset none)).symm)
        · simpa [Aset] using this
        · by_cases hij : i = j
          · subst hij; simpa using measurableSet_Aset none
          · rw [Function.update_of_ne hij]; exact hA i
        · by_cases hij : i = j
          · subst hij; exact ⟨none, by simp⟩
          · rw [Function.update_of_ne hij]
            refine hAr i ?_
            have : i.val ≠ m := fun h => hij (Fin.ext h)
            omega
    have := (hμ1 _ (hA j)).symm.trans ((congrArg (fun μ : Measure ℝ => μ (A j)) heq).trans (hμ2 _ (hA j)))
    simpa using this

lemma joint_gen (n : ℕ) (k : Fin n → ℕ) (hk : Function.Injective k)
    (A : Fin n → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (W : Set (Measure ℝ)) (hW : MeasurableSet W) :
    P {ω | Lam (fun t => X t ω) ∈ W ∧ ∀ i, X (k i) ω ∈ A i} =
      ∫⁻ ω in {ω | Lam (fun t => X t ω) ∈ W}, ∏ i, Lam (fun t => X t ω) (A i) ∂P := by
  set σ := Tuple.sort k
  have hmono : Monotone (k ∘ σ) := Tuple.monotone_sort k
  have hsm : StrictMono (k ∘ σ) := hmono.strictMono_of_injective (hk.comp σ.injective)
  have h := joint_gen_aux X hX hcontr n (k ∘ σ) hsm W hW n (A ∘ σ) (fun i => hA _)
    (fun i hi => absurd hi (not_le.2 i.2))
  have e1 : {ω | Lam (fun t => X t ω) ∈ W ∧ ∀ i, X ((k ∘ σ) i) ω ∈ (A ∘ σ) i} =
      {ω | Lam (fun t => X t ω) ∈ W ∧ ∀ i, X (k i) ω ∈ A i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Function.comp_apply]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => by simpa using h2 (σ.symm i)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => h2 (σ i)⟩
  rw [e1] at h
  rw [h]
  refine lintegral_congr (fun ω => ?_)
  exact Equiv.prod_comp σ (fun i => Lam (fun t => X t ω) (A i))

lemma Lam_comp (k : ℕ → ℕ) (hk : Function.Injective k) :
    ∀ᵐ ω ∂P, Lam (fun i => X (k i) ω) = Lam (fun i => X i ω) := by
  filter_upwards [Fcdf_comp X hX hcontr k hk] with ω hω
  simp only [Lam]; rw [hω]

end Contractable

/-- de Finetti for real-valued contractable sequences -/
theorem deFinetti_real {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hcontr : ∀ (n : ℕ) (k : Fin n → ℕ), StrictMono k →
      P.map (fun ω (i : Fin n) => X (k i) ω) = P.map (fun ω (i : Fin n) => X i ω)) :
    ∃ Λ : (ℕ → ℝ) → Measure ℝ, Measurable Λ ∧ (∀ x, IsProbabilityMeasure (Λ x)) ∧
      (∀ k : ℕ → ℕ, Function.Injective k →
        ∀ᵐ ω ∂P, Λ (fun i => X (k i) ω) = Λ (fun i => X i ω)) ∧
      ∀ (n : ℕ) (k : Fin n → ℕ), Function.Injective k →
        ∀ A : Fin n → Set ℝ, (∀ i, MeasurableSet (A i)) →
        ∀ W : Set (Measure ℝ), MeasurableSet W →
          P {ω | Λ (fun i => X i ω) ∈ W ∧ ∀ i, X (k i) ω ∈ A i} =
            ∫⁻ ω in {ω | Λ (fun i => X i ω) ∈ W}, ∏ i, Λ (fun i => X i ω) (A i) ∂P :=
  ⟨Lam, measurable_Lam, fun x => inferInstance, fun k hk => Lam_comp X hX hcontr k hk,
    fun n k hk A hA W hW => joint_gen X hX hcontr n k hk A hA W hW⟩

end PhyloCSP.DFAux


set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

theorem solution {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β]
    [StandardBorelSpace β] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → β)
    (hX : ∀ i, Measurable (X i))
    (hcontr : ∀ (n : ℕ) (k : Fin n → ℕ), StrictMono k →
      P.map (fun ω (i : Fin n) => X (k i) ω) = P.map (fun ω (i : Fin n) => X i ω)) :
    ∃ Λ : (ℕ → β) → Measure β, Measurable Λ ∧ (∀ x, IsProbabilityMeasure (Λ x)) ∧
      (∀ k : ℕ → ℕ, Function.Injective k →
        ∀ᵐ ω ∂P, Λ (fun i => X (k i) ω) = Λ (fun i => X i ω)) ∧
      ∀ (n : ℕ) (k : Fin n → ℕ), Function.Injective k →
        ∀ A : Fin n → Set β, (∀ i, MeasurableSet (A i)) →
        ∀ W : Set (Measure β), MeasurableSet W →
          P {ω | Λ (fun i => X i ω) ∈ W ∧ ∀ i, X (k i) ω ∈ A i} =
            ∫⁻ ω in {ω | Λ (fun i => X i ω) ∈ W}, ∏ i, Λ (fun i => X i ω) (A i) ∂P := by
  classical
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real (α := β)
  have hΩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := measure_univ (μ := P)
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at this
    exact zero_ne_one this
  set b0 : β := X 0 (Classical.arbitrary Ω)
  set Y : ℕ → Ω → ℝ := fun i ω => φ (X i ω)
  have hY : ∀ i, Measurable (Y i) := fun i => hφ.measurable.comp (hX i)
  have hcY : ∀ (n : ℕ) (k : Fin n → ℕ), StrictMono k →
      P.map (fun ω (i : Fin n) => Y (k i) ω) = P.map (fun ω (i : Fin n) => Y i ω) := by
    intro n k hk
    have hφn : Measurable (fun (z : Fin n → β) (i : Fin n) => φ (z i)) :=
      measurable_pi_lambda _ (fun i => hφ.measurable.comp (measurable_pi_apply i))
    have e1 : (fun ω (i : Fin n) => Y (k i) ω) =
        (fun (z : Fin n → β) (i : Fin n) => φ (z i)) ∘ (fun ω (i : Fin n) => X (k i) ω) := rfl
    have e0 : (fun ω (i : Fin n) => Y i ω) =
        (fun (z : Fin n → β) (i : Fin n) => φ (z i)) ∘ (fun ω (i : Fin n) => X i ω) := rfl
    rw [e1, e0, ← Measure.map_map hφn (measurable_pi_lambda _ (fun i => hX _)),
      ← Measure.map_map hφn (measurable_pi_lambda _ (fun i => hX _)), hcontr n k hk]
  obtain ⟨Λr, hΛm, hΛp, hΛc, hΛj⟩ := PhyloCSP.DFAux.deFinetti_real P Y hY hcY
  set Gb : Measure ℝ → Measure β := fun μ =>
    if μ (Set.range φ) = 1 then μ.comap φ else Measure.dirac b0 with hGb
  have hcomap : Measurable (fun μ : Measure ℝ => μ.comap φ) := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    simp_rw [hφ.comap_apply]
    exact Measure.measurable_coe (hφ.measurableSet_image' hs)
  have hGbm : Measurable Gb :=
    Measurable.ite (measurableSet_eq_fun (Measure.measurable_coe hφ.measurableSet_range)
      measurable_const) hcomap measurable_const
  have hGbp : ∀ μ : Measure ℝ, IsProbabilityMeasure (Gb μ) := by
    intro μ
    simp only [hGb]
    split_ifs with h
    · exact ⟨by rw [hφ.comap_apply, Set.image_univ, h]⟩
    · infer_instance
  have hφx : Measurable (fun (x : ℕ → β) (i : ℕ) => φ (x i)) :=
    measurable_pi_lambda _ (fun i => hφ.measurable.comp (measurable_pi_apply i))
  -- full measure of the range
  have hfull : ∀ᵐ ω ∂P, Λr (fun i => Y i ω) (Set.range φ) = 1 := by
    have h1 := hΛj 1 (fun _ => 0) (fun a b _ => Subsingleton.elim a b)
      (fun _ => Set.range φ) (fun _ => hφ.measurableSet_range) Set.univ MeasurableSet.univ
    have hL : {ω | Λr (fun i => Y i ω) ∈ (Set.univ : Set (Measure ℝ)) ∧
        ∀ i : Fin 1, Y ((fun _ => 0) i) ω ∈ (fun _ => Set.range φ) i} = Set.univ := by
      ext ω; simp [Y]
    rw [hL, measure_univ] at h1
    simp only [Set.mem_univ, Set.setOf_true, Measure.restrict_univ, Finset.univ_unique,
      Finset.prod_singleton] at h1
    have hm : Measurable (fun ω => Λr (fun i => Y i ω) (Set.range φ)) :=
      (Measure.measurable_coe hφ.measurableSet_range).comp
        (hΛm.comp (measurable_pi_lambda _ hY))
    have hle : (fun ω => Λr (fun i => Y i ω) (Set.range φ)) ≤ᵐ[P] fun _ => (1 : ℝ≥0∞) :=
      ae_of_all _ (fun ω => prob_le_one)
    have := ae_eq_of_ae_le_of_lintegral_le hle (by rw [← h1]; exact ENNReal.one_ne_top)
      aemeasurable_const (by rw [← h1]; simp)
    filter_upwards [this] with ω hω using hω
  refine ⟨fun x => Gb (Λr (fun i => φ (x i))), hGbm.comp (hΛm.comp hφx), fun x => hGbp _, ?_, ?_⟩
  · intro k hk
    filter_upwards [hΛc k hk] with ω hω
    simp only [Y] at hω
    simp only [hω]
  · intro n k hk A hA W hW
    have hA' : ∀ i, MeasurableSet (φ '' A i) := fun i => hφ.measurableSet_image' (hA i)
    have h := hΛj n k hk (fun i => φ '' A i) hA' (Gb ⁻¹' W) (hGbm hW)
    have e1 : {ω | Gb (Λr (fun i => φ (X i ω))) ∈ W ∧ ∀ i, X (k i) ω ∈ A i} =
        {ω | Λr (fun i => Y i ω) ∈ Gb ⁻¹' W ∧ ∀ i, Y (k i) ω ∈ φ '' A i} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Y, hφ.injective.mem_set_image]
    rw [e1, h]
    refine setLIntegral_congr_fun_ae ((hGbm.comp (hΛm.comp (measurable_pi_lambda _ hY))) hW) ?_
    filter_upwards [hfull] with ω hω _
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [hGb, Y] at hω ⊢
    rw [if_pos hω, hφ.comap_apply]

