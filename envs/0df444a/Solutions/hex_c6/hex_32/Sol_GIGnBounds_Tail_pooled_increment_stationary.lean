-- Prove2me | solution 1 for GIGnBounds.Tail.pooled_increment_stationary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:23:08.470625+00:00
-- url     : https://prove2.me/submissions/4477de6f-72ed-4a15-9ba9-d4d994cffc75

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GIGnBounds_Tail_Setting
import Theorems.hex_03.hex_16.Thm_GIGnBounds_Tail_renewal_measure_identity

open MeasureTheory ProbabilityTheory

namespace GIGnBounds.Tail
namespace RenAux

lemma diverge (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (ε : ℝ) (hε : 0 < ε)
    (hinf : ∀ N, ∃ j ≥ N, ε ≤ a j) (T t : ℝ) :
    {k : ℕ | T + ∑ j ∈ Finset.range k, a j ≤ t}.Finite := by
  have mono : ∀ k k', k ≤ k' → ∑ j ∈ Finset.range k, a j ≤ ∑ j ∈ Finset.range k', a j :=
    fun k k' h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
      (fun i _ _ => ha i)
  have key : ∀ M : ℕ, ∃ K, ∀ k ≥ K, (M : ℝ) * ε ≤ ∑ j ∈ Finset.range k, a j := by
    intro M
    induction M with
    | zero => exact ⟨0, fun k _ => by simpa using Finset.sum_nonneg (fun i _ => ha i)⟩
    | succ M ih =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨j, hj, hεj⟩ := hinf K
      refine ⟨j + 1, fun k hk => ?_⟩
      have h1 := hK j hj
      have h2 := mono (j + 1) k hk
      rw [Finset.sum_range_succ] at h2
      push_cast; linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((t - T) / ε)
  obtain ⟨K, hK⟩ := key M
  apply (Finset.finite_toSet (Finset.range K)).subset
  intro k hk
  simp only [Set.mem_ofPred_eq] at hk
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hcon
  have := hK k (not_lt.mp hcon)
  rw [div_lt_iff₀ hε] at hM
  linarith

lemma exists_eps (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : IsTimeLaw μ) :
    ∃ ε > 0, 0 < μ (Set.Ici ε) := by
  by_contra hc
  push Not at hc
  have hnull : μ {x : ℝ | ¬ x ≤ 0} = 0 := by
    apply measure_mono_null (t := ⋃ n : ℕ, Set.Ici (1 / ((n : ℝ) + 1)))
    · intro x hx
      simp only [Set.mem_ofPred_eq, not_le] at hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact Set.mem_iUnion.mpr ⟨n, le_of_lt hn⟩
    · exact measure_iUnion_null (fun n => le_antisymm (hc _ (by positivity)) bot_le)
  have hae : (fun x : ℝ => x) ≤ᵐ[μ] 0 := by
    rw [Filter.EventuallyLE, ae_iff]; simpa using hnull
  have := integral_nonpos_of_ae hae
  linarith [h.mean_pos]



lemma rate_nonneg {μS : Measure ℝ} (hS : IsTimeLaw μS) : 0 ≤ rate μS := by
  unfold rate mean; exact inv_nonneg.mpr hS.mean_pos.le

lemma lintegral_eqLaw {μS : Measure ℝ} [IsProbabilityMeasure μS] (hS : IsTimeLaw μS)
    (f : ℝ → ENNReal) (hf : Measurable f) :
    ∫⁻ r, f r ∂(eqLaw μS) = ENNReal.ofReal (rate μS) * ∫⁻ x, (∫⁻ r in Set.Ioc 0 x, f r) ∂μS := by
  have hdm : Measurable (fun z : ℝ => μS (Set.Ioi z)) := by
    apply Antitone.measurable
    intro a b hab; exact measure_mono (Set.Ioi_subset_Ioi hab)
  have hden : (fun z => ENNReal.ofReal (rate μS * (μS (Set.Ioi z)).toReal)) =
      fun z => ENNReal.ofReal (rate μS) * μS (Set.Ioi z) := by
    funext z; rw [ENNReal.ofReal_mul (rate_nonneg hS), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  unfold eqLaw
  rw [hden, lintegral_withDensity_eq_lintegral_mul _
    (by exact measurable_const.mul hdm : Measurable (fun z => ENNReal.ofReal (rate μS) * μS (Set.Ioi z))) hf]
  simp only [Pi.mul_apply]
  simp_rw [mul_assoc]
  rw [lintegral_const_mul (ENNReal.ofReal (rate μS)) (f := fun a => μS (Set.Ioi a) * f a) (hdm.mul hf)]
  congr 1
  have h1 : ∀ z, μS (Set.Ioi z) * f z = ∫⁻ x, (Set.Ioi z).indicator (fun _ => f z) x ∂μS := by
    intro z; rw [lintegral_indicator measurableSet_Ioi, setLIntegral_const, mul_comm]
  simp_rw [h1]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr; intro x
    have h2 : ∀ z, (Set.Ioi z).indicator (fun _ => f z) x = (Set.Iio x).indicator f z := by
      intro z; by_cases h : z < x <;> simp [Set.indicator, h]
    simp_rw [h2]
    rw [setLIntegral_indicator measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio]
    exact setLIntegral_congr Ioo_ae_eq_Ioc
  · have : Function.uncurry (fun z x => (Set.Ioi z).indicator (fun _ => f z) x) =
        fun q : ℝ × ℝ => if q.1 < q.2 then f q.1 else 0 := by
      funext q; simp [Set.indicator, Function.uncurry]
    rw [this]
    exact (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (hf.comp measurable_fst) measurable_const).aemeasurable

lemma setLIntegral_Ioc_shift (f : ℝ → ENNReal) (s x : ℝ) :
    ∫⁻ r in Set.Ioc 0 x, f (r + s) = ∫⁻ u in Set.Ioc s (s + x), f u := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  conv_rhs => rw [← lintegral_add_right_eq_self _ s]
  congr 1; funext r
  by_cases h : r ∈ Set.Ioc 0 x
  · have : r + s ∈ Set.Ioc s (s + x) := ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [Set.indicator_of_mem h, Set.indicator_of_mem this]
  · have : r + s ∉ Set.Ioc s (s + x) := fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem this]

lemma measurable_G (h : ℝ → ENNReal) (hh : Measurable h) :
    Measurable (fun p : ℝ × ℝ => ∫⁻ u in Set.Ioc p.1 (p.1 + p.2), h u) := by
  have : (fun p : ℝ × ℝ => ∫⁻ u in Set.Ioc p.1 (p.1 + p.2), h u) = fun p => ∫⁻ u,
      (fun q : (ℝ × ℝ) × ℝ => if q.1.1 < q.2 ∧ q.2 ≤ q.1.1 + q.1.2 then h q.2 else 0) (p, u) := by
    funext p; rw [← lintegral_indicator measurableSet_Ioc]
    congr 1; funext u; simp [Set.indicator, Set.mem_Ioc]
  rw [this]
  refine Measurable.lintegral_prod_right'
    (f := fun q : (ℝ × ℝ) × ℝ => if q.1.1 < q.2 ∧ q.2 ≤ q.1.1 + q.1.2 then h q.2 else 0) ?_
  refine Measurable.ite ?_ (hh.comp measurable_snd) measurable_const
  exact (measurableSet_lt measurable_fst.fst measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.fst.add measurable_fst.snd))

section single
variable {μS : Measure ℝ} [IsProbabilityMeasure μS] {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

lemma step_k (hS : IsTimeLaw μS) (Y : Option ℕ → Ω → ℝ) (hY : ∀ o, Measurable (Y o))
    (hind : iIndepFun Y P) (h0 : P.map (Y none) = eqLaw μS) (h1 : ∀ j, P.map (Y (some j)) = μS)
    (h : ℝ → ENNReal) (hh : Measurable h) (k : ℕ) :
    ∫⁻ ω, h (Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω) ∂P =
      ENNReal.ofReal (rate μS) * ∫⁻ ω, (∫⁻ u in Set.Ioc (∑ j ∈ Finset.range k, Y (some j) ω)
        (∑ j ∈ Finset.range k, Y (some j) ω + Y (some k) ω), h u) ∂P := by
  set Sk : Ω → ℝ := fun ω => ∑ j ∈ Finset.range k, Y (some j) ω with hSk
  have hSkm : Measurable Sk := Finset.measurable_sum _ fun j _ => hY _
  have hSk' : Sk = ∑ o ∈ (Finset.range k).map ⟨some, Option.some_injective _⟩, Y o := by
    funext ω; simp [hSk, Finset.sum_apply]
  have hind0 : IndepFun Sk (Y none) P := by
    rw [hSk']; exact hind.indepFun_finsetSum_of_notMem hY (by simp)
  have hindk : IndepFun Sk (Y (some k)) P := by
    rw [hSk']; exact hind.indepFun_finsetSum_of_notMem hY (by simp)
  have hF : Measurable (fun p : ℝ × ℝ => h (p.2 + p.1)) := hh.comp (measurable_snd.add measurable_fst)
  have e1 : ∫⁻ ω, h (Y none ω + Sk ω) ∂P = ∫⁻ s, ∫⁻ r, h (r + s) ∂(eqLaw μS) ∂(P.map Sk) := by
    have := (indepFun_iff_map_prod_eq_prod_map_map hSkm.aemeasurable (hY none).aemeasurable).mp hind0
    rw [← h0]
    calc ∫⁻ ω, h (Y none ω + Sk ω) ∂P
        = ∫⁻ p, h (p.2 + p.1) ∂(P.map (fun ω => (Sk ω, Y none ω))) := by
          rw [lintegral_map hF (hSkm.prodMk (hY none))]
      _ = _ := by rw [this, lintegral_prod _ hF.aemeasurable]
  have e2 : ∀ s, ∫⁻ r, h (r + s) ∂(eqLaw μS) =
      ENNReal.ofReal (rate μS) * ∫⁻ x, (∫⁻ u in Set.Ioc s (s + x), h u) ∂μS := by
    intro s
    rw [lintegral_eqLaw hS (fun r => h (r + s)) (hh.comp (measurable_add_const s))]
    congr 1; apply lintegral_congr; intro x
    exact setLIntegral_Ioc_shift h s x
  rw [e1]; simp_rw [e2]
  rw [lintegral_const_mul _ (measurable_G h hh).lintegral_prod_right']
  congr 1
  have := (indepFun_iff_map_prod_eq_prod_map_map hSkm.aemeasurable (hY (some k)).aemeasurable).mp hindk
  rw [← h1 k, ← lintegral_prod _ (measurable_G h hh).aemeasurable, ← this,
    lintegral_map (measurable_G h hh) (hSkm.prodMk (hY _))]

lemma tele (h : ℝ → ENNReal) (X : ℕ → ℝ) (hX : ∀ j, 0 ≤ X j) (K : ℕ) :
    ∑ k ∈ Finset.range K, (∫⁻ u in Set.Ioc (∑ j ∈ Finset.range k, X j)
      (∑ j ∈ Finset.range k, X j + X k), h u) = ∫⁻ u in Set.Ioc 0 (∑ j ∈ Finset.range K, X j), h u := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← lintegral_union measurableSet_Ioc
      (Set.Ioc_disjoint_Ioc_of_le le_rfl)]
    rw [Set.Ioc_union_Ioc_eq_Ioc (Finset.sum_nonneg fun j _ => hX j) (by linarith [hX K])]

lemma good_single (hS : IsTimeLaw μS) (Y : Option ℕ → Ω → ℝ) (hY : ∀ o, Measurable (Y o))
    (hind : iIndepFun Y P) (h0 : P.map (Y none) = eqLaw μS) (h1 : ∀ j, P.map (Y (some j)) = μS) :
    ∀ᵐ ω ∂P, 0 < Y none ω ∧ (∀ j, 0 ≤ Y (some j) ω) ∧
      ∀ t : ℝ, ∃ K, t < ∑ j ∈ Finset.range K, Y (some j) ω := by
  have ha : ∀ᵐ ω ∂P, 0 < Y none ω := by
    rw [ae_iff]
    have : {ω | ¬ 0 < Y none ω} = Y none ⁻¹' Set.Iic 0 := by ext ω; simp
    rw [this, ← Measure.map_apply (hY none) measurableSet_Iic, h0]
    unfold eqLaw
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have : Set.Iic (0:ℝ) ∩ Set.Ioi 0 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false, not_and, not_lt]; intro h; exact h
    rw [this, Measure.restrict_empty, lintegral_zero_measure]
  have hb : ∀ᵐ ω ∂P, ∀ j, 0 ≤ Y (some j) ω := by
    rw [ae_all_iff]; intro j
    rw [ae_iff]
    have : {ω | ¬ 0 ≤ Y (some j) ω} = Y (some j) ⁻¹' Set.Iio 0 := by ext ω; simp
    rw [this, ← Measure.map_apply (hY _) measurableSet_Iio, h1 j]
    exact hS.nonneg
  obtain ⟨ε, hε, hp⟩ := exists_eps μS hS
  have hq : μS (Set.Iio ε) < 1 := by
    rw [← Set.compl_Ici, prob_compl_eq_one_sub measurableSet_Ici]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp.ne'
  have hindX : iIndepFun (fun j : ℕ => Y (some j)) P :=
    hind.precomp (g := fun j : ℕ => (some j : Option ℕ)) (Option.some_injective _)
  have hc : ∀ᵐ ω ∂P, ∀ N, ∃ j ≥ N, ε ≤ Y (some j) ω := by
    rw [ae_all_iff]; intro N
    rw [ae_iff]
    apply le_antisymm _ bot_le
    apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
    intro M
    have hsub : {ω | ¬ ∃ j ≥ N, ε ≤ Y (some j) ω} ⊆
        ⋂ j ∈ Finset.Ico N (N + M), Y (some j) ⁻¹' Set.Iio ε := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iio, Finset.mem_Ico]
      intro j hj; exact hω j hj.1
    refine (measure_mono hsub).trans (le_of_eq ?_)
    rw [hindX.meas_biInter (fun j _ => ⟨Set.Iio ε, measurableSet_Iio, rfl⟩)]
    have : ∀ j, P (Y (some j) ⁻¹' Set.Iio ε) = μS (Set.Iio ε) := by
      intro j
      rw [← Measure.map_apply (hY _) measurableSet_Iio, h1 j]
    simp only [this, Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
  filter_upwards [ha, hb, hc] with ω hω1 hω2 hω3
  refine ⟨hω1, hω2, fun t => ?_⟩
  have hfin := diverge _ hω2 ε hε hω3 0 t
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, ?_⟩
  by_contra hcon
  have : N + 1 ∈ {k : ℕ | 0 + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t} := by
    simp only [Set.mem_ofPred_eq, zero_add]; exact not_lt.mp hcon
  have := hN this; omega

end single
end RenAux
end GIGnBounds.Tail

namespace GIGnBounds.Tail
namespace FwdAux
open RenAux

lemma eqLaw_apply' {μS : Measure ℝ} [IsProbabilityMeasure μS] (hS : IsTimeLaw μS)
    (E : Set ℝ) (hE : MeasurableSet E) :
    eqLaw μS E = ENNReal.ofReal (rate μS) * ∫⁻ x, volume (Set.Ioc 0 x ∩ E) ∂μS := by
  rw [← lintegral_indicator_one hE, lintegral_eqLaw hS _ (measurable_one.indicator hE)]
  congr 1; apply lintegral_congr; intro x
  rw [setLIntegral_indicator hE]; simp [Set.inter_comm]

lemma vol_identity (a x : ℝ) (ha : 0 ≤ a) (B : Set ℝ) (hB : MeasurableSet B) :
    volume (Set.Ioc 0 x ∩ {r | a < r ∧ r - a ∈ B}) +
      volume ({u | u ≤ a ∧ a < u + x ∧ u + x - a ∈ B} ∩ Set.Ioi 0) =
      volume (Set.Ioc 0 x ∩ B) := by
  have e1 : Set.Ioc 0 x ∩ {r | a < r ∧ r - a ∈ B} =
      (fun r => r + (-a)) ⁻¹' {w | 0 < w ∧ w ≤ x - a ∧ w ∈ B} := by
    ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [← sub_eq_add_neg]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨by linarith, by linarith, h4⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, h3⟩
  have e2 : {u | u ≤ a ∧ a < u + x ∧ u + x - a ∈ B} ∩ Set.Ioi 0 =
      (fun u => u + (x - a)) ⁻¹' {w | x - a < w ∧ w ≤ x ∧ 0 < w ∧ w ∈ B} := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [show u + (x - a) = u + x - a by ring]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨by linarith, by linarith, by linarith, h3⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by linarith, by linarith, h4⟩, by linarith⟩
  rw [e1, e2, measure_preimage_add_right, measure_preimage_add_right, ← measure_union]
  · congr 1; ext w
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioc]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨⟨h1, by linarith⟩, h3⟩
      · exact ⟨⟨h3, h2⟩, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases le_or_gt w (x - a) with h | h
      · exact Or.inl ⟨h1, h, h3⟩
      · exact Or.inr ⟨h, h2, h1, h3⟩
  · rw [Set.disjoint_left]
    rintro w ⟨_, h2, _⟩ ⟨h3, _, _, _⟩; linarith
  · exact (measurableSet_lt measurable_const measurable_id).inter
      ((measurableSet_le measurable_id measurable_const).inter
        ((measurableSet_lt measurable_const measurable_id).inter hB))

lemma tsum_shift (f : ℕ → ENNReal) : ∑' k, f k = f 0 + ∑' k, f (k + 1) :=
  tsum_eq_zero_add' ENNReal.summable

section single
variable {μS : Measure ℝ} [IsProbabilityMeasure μS] {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

lemma crux (hS : IsTimeLaw μS) (Y : Option ℕ → Ω → ℝ) (hY : ∀ o, Measurable (Y o))
    (hind : iIndepFun Y P) (h0 : P.map (Y none) = eqLaw μS) (h1 : ∀ j, P.map (Y (some j)) = μS)
    (a : ℝ) (ha : 0 ≤ a) (B : Set ℝ) (hB : MeasurableSet B) :
    ∑' k, P {ω | a < Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω ∧
      (∀ m < k, Y none ω + ∑ j ∈ Finset.range m, Y (some j) ω ≤ a) ∧
      Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω - a ∈ B} = eqLaw μS B := by
  have hae := good_single hS Y hY hind h0 h1
  set D : Set (ℝ × ℝ) := {p | p.1 ≤ a ∧ a < p.1 + p.2 ∧ p.1 + p.2 - a ∈ B} with hD
  have hDm : MeasurableSet D :=
    (measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
        (((measurable_fst.add measurable_snd).sub_const a) hB))
  have hTm : ∀ k, Measurable (fun ω => Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω) :=
    fun k => (hY none).add (Finset.measurable_sum _ fun j _ => hY _)
  have hk : ∀ k, P {ω | a < Y none ω + ∑ j ∈ Finset.range (k + 1), Y (some j) ω ∧
      (∀ m < k + 1, Y none ω + ∑ j ∈ Finset.range m, Y (some j) ω ≤ a) ∧
      Y none ω + ∑ j ∈ Finset.range (k + 1), Y (some j) ω - a ∈ B} =
      ∫⁻ ω, μS (Prod.mk (Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω) ⁻¹' D) ∂P := by
    intro k
    have hind' : IndepFun (fun ω => Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω) (Y (some k)) P := by
      have : (fun ω => Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω) =
          ∑ o ∈ insert none ((Finset.range k).map ⟨some, Option.some_injective _⟩), Y o := by
        funext ω; simp [Finset.sum_apply, Finset.sum_insert]
      rw [this]; exact hind.indepFun_finsetSum_of_notMem hY (by simp)
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map (hTm k).aemeasurable
      (hY (some k)).aemeasurable).mp hind'
    calc _ = P ((fun ω => (Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω, Y (some k) ω)) ⁻¹' D) := by
          apply measure_congr
          rw [Filter.eventuallyEq_set]
          filter_upwards [hae] with ω hω
          have hT : Y none ω + ∑ j ∈ Finset.range (k + 1), Y (some j) ω =
              (Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω) + Y (some k) ω := by
            rw [Finset.sum_range_succ]; ring
          have hmono : ∀ m ≤ k, Y none ω + ∑ j ∈ Finset.range m, Y (some j) ω ≤
              Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω := by
            intro m hm
            have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hm)
              (fun i _ _ => hω.2.1 i) (f := fun j => Y (some j) ω)
            linarith
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, hD, hT]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨h2 k (by omega), h1, h3⟩
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h2, fun m hm => (hmono m (by omega)).trans h1, h3⟩
      _ = (P.map (fun ω => (Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω, Y (some k) ω))) D :=
          (Measure.map_apply ((hTm k).prodMk (hY _)) hDm).symm
      _ = ((P.map (fun ω => Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω)).prod μS) D := by
          rw [hmap, h1 k]
      _ = ∫⁻ u, μS (Prod.mk u ⁻¹' D) ∂(P.map (fun ω => Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω)) :=
          Measure.prod_apply hDm
      _ = _ := lintegral_map (measurable_measure_prodMk_left hDm) (hTm k)
  rw [tsum_shift]
  simp_rw [hk]
  rw [renewal_measure_identity μS hS Ω P Y hY hind h0 h1 _ (measurable_measure_prodMk_left hDm)]
  have hD0m : MeasurableSet {r : ℝ | a < r ∧ r - a ∈ B} :=
    (measurableSet_lt measurable_const measurable_id).inter ((measurable_id.sub_const a) hB)
  have e0 : P {ω | a < Y none ω + ∑ j ∈ Finset.range 0, Y (some j) ω ∧
      (∀ m < 0, Y none ω + ∑ j ∈ Finset.range m, Y (some j) ω ≤ a) ∧
      Y none ω + ∑ j ∈ Finset.range 0, Y (some j) ω - a ∈ B} = eqLaw μS {r | a < r ∧ r - a ∈ B} := by
    rw [← h0, Measure.map_apply (hY none) hD0m]
    congr 1; ext ω; simp
  rw [e0, eqLaw_apply' hS _ hD0m, eqLaw_apply' hS _ hB]
  have e3 : ∫⁻ u in Set.Ioi 0, μS (Prod.mk u ⁻¹' D) =
      ∫⁻ x, (volume.restrict (Set.Ioi (0:ℝ))) ((fun u => (u, x)) ⁻¹' D) ∂μS := by
    rw [← Measure.prod_apply hDm, Measure.prod_apply_symm hDm]
  rw [e3, ← mul_add, ← lintegral_add_right _ (measurable_measure_prodMk_right hDm)]
  congr 1; apply lintegral_congr; intro x
  rw [Measure.restrict_apply (measurable_prodMk_right hDm)]
  exact vol_identity a x ha B hB

end single
lemma measurable_natCard {Ω : Type} [MeasurableSpace Ω] (p : ℕ → Ω → Prop)
    (hp : ∀ k, MeasurableSet {ω | p k ω}) : Measurable (fun ω => Nat.card {k // p k ω}) := by
  classical
  apply measurable_to_countable'
  intro m
  -- infinite part
  set Inf := {ω | ∀ N : ℕ, ∃ k, N ≤ k ∧ p k ω} with hInf
  have hInfm : MeasurableSet Inf := by
    have : Inf = ⋂ N : ℕ, ⋃ k : ℕ, ⋃ (_ : N ≤ k), {ω | p k ω} := by
      ext ω; simp [hInf]
    rw [this]
    exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun k =>
      MeasurableSet.iUnion fun _ => hp k
  -- finite part: exists a finset equal to the set
  set Fin' := ⋃ F : Finset ℕ, ⋃ (_ : F.card = m), {ω | ∀ k, p k ω ↔ k ∈ F} with hFin'
  have hFinm : MeasurableSet Fin' := by
    refine MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ => ?_
    have : {ω | ∀ k, p k ω ↔ k ∈ F} = ⋂ k : ℕ, (if k ∈ F then {ω | p k ω} else {ω | p k ω}ᶜ) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun k => ?_
      split_ifs with h <;> simp [h]
    rw [this]
    exact MeasurableSet.iInter fun k => by split_ifs <;> [exact hp k; exact (hp k).compl]
  have key : (fun ω => Nat.card {k // p k ω}) ⁻¹' {m} =
      Fin' ∪ (if m = 0 then Inf else ∅) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
    by_cases hfin : {k | p k ω}.Finite
    · have hnotInf : ω ∉ Inf := by
        intro h
        obtain ⟨N, hN⟩ := hfin.bddAbove
        obtain ⟨k, hk1, hk2⟩ := h (N + 1)
        have := hN hk2; omega
      have hc : Nat.card {k // p k ω} = hfin.toFinset.card := by
        rw [← Set.ncard_eq_toFinset_card _ hfin]; rfl
      rw [hc]
      constructor
      · intro h
        left
        simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨hfin.toFinset, h, fun k => by simp⟩
      · rintro (h | h)
        · simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq] at h
          obtain ⟨F, hF, hFk⟩ := h
          have : hfin.toFinset = F := by ext k; simp [hFk k]
          rw [this, hF]
        · split_ifs at h with hm
          · exact absurd h hnotInf
          · exact absurd h (Set.notMem_empty _)
    · have hInfω : ω ∈ Inf := by
        intro N
        by_contra hcon
        push Not at hcon
        apply hfin
        exact (Set.finite_lt_nat N).subset (fun k hk => by
          show k < N
          by_contra h; exact hcon k (not_lt.mp h) hk)
      have hc : Nat.card {k // p k ω} = 0 := by
        have : Infinite {k // p k ω} := Set.infinite_coe_iff.mpr hfin
        exact Nat.card_eq_zero_of_infinite
      rw [hc]
      have hnotFin : ω ∉ Fin' := by
        simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
        intro F _ hF
        apply hfin
        exact F.finite_toSet.subset (fun k hk => (hF k).mp hk)
      constructor
      · intro h; right; rw [if_pos h.symm]; exact hInfω
      · rintro (h | h)
        · exact absurd h hnotFin
        · split_ifs at h with hm
          · exact hm.symm
          · exact absurd h (Set.notMem_empty _)
  rw [key]
  exact hFinm.union (by split_ifs <;> [exact hInfm; exact MeasurableSet.empty])

lemma measurable_eqCount {Ω : Type} [MeasurableSpace Ω] (R : Ω → ℝ) (X : ℕ → Ω → ℝ)
    (hR : Measurable R) (hX : ∀ j, Measurable (X j)) (t : ℝ) :
    Measurable (fun ω => GIGnBounds.Tail.eqCount (R ω) (fun j => X j ω) t) := by
  unfold GIGnBounds.Tail.eqCount
  apply measurable_natCard (fun k ω => R ω + ∑ j ∈ Finset.range k, X j ω ≤ t)
  intro k
  exact measurableSet_le (hR.add (Finset.measurable_sum _ fun j _ => hX j)) measurable_const



/-- `N_{e,i}(0) = 0` almost surely: the first renewal interval is positive and the later ones are
nonnegative almost surely. -/

lemma prod_option (f : Option ℕ → ENNReal) (s : Finset (Option ℕ)) :
    ∏ o ∈ s, f o = (if none ∈ s then f none else 1) * ∏ j ∈ Finset.eraseNone s, f (some j) := by
  rw [Finset.prod_eraseNone, ← Finset.prod_ite_eq' s none (fun _ => f none), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro o _
  cases o <;> simp

lemma eqCount_eq_of (R : ℝ) (X : ℕ → ℝ) (hX : ∀ j, 0 ≤ X j) (t : ℝ) (K : ℕ)
    (h1 : t < R + ∑ j ∈ Finset.range K, X j) (h2 : ∀ m < K, R + ∑ j ∈ Finset.range m, X j ≤ t) :
    eqCount R X t = K := by
  unfold eqCount
  have : {k : ℕ | R + ∑ j ∈ Finset.range k, X j ≤ t} = Set.Iio K := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    constructor
    · intro hk; by_contra hc
      have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (not_lt.mp hc))
        (fun i _ _ => hX i) (f := X)
      linarith
    · exact h2 k
  have h' : Nat.card {k : ℕ // R + ∑ j ∈ Finset.range k, X j ≤ t} = Nat.card (Set.Iio K) := by
    rw [← this]; rfl
  rw [h']; simp

/-- the renewal sequence seen from time `a`: residual time to the next renewal, then the
subsequent intervals -/
noncomputable def shiftSeq (a : ℝ) (y : Option ℕ → ℝ) : Option ℕ → ℝ := fun o =>
  Option.elim o
    (y none + ∑ j ∈ Finset.range (eqCount (y none) (fun j => y (some j)) a), y (some j) - a)
    (fun j => y (some (eqCount (y none) (fun j => y (some j)) a + j)))

lemma measurable_shiftSeq (a : ℝ) : Measurable (shiftSeq a) := by
  have hc : Measurable (fun y : Option ℕ → ℝ => eqCount (y none) (fun j => y (some j)) a) :=
    measurable_eqCount (fun y : Option ℕ → ℝ => y none) (fun j y => y (some j))
      (measurable_pi_apply _) (fun j => measurable_pi_apply _) a
  rw [measurable_pi_iff]; intro o
  cases o with
  | none =>
    have : (fun y => shiftSeq a y none) = (fun p : (Option ℕ → ℝ) × ℕ =>
        p.1 none + ∑ j ∈ Finset.range p.2, p.1 (some j) - a) ∘
          (fun y => (y, eqCount (y none) (fun j => y (some j)) a)) := rfl
    rw [this]
    refine Measurable.comp ?_ (measurable_id.prodMk hc)
    apply measurable_from_prod_countable_left
    intro k
    show Measurable fun x : Option ℕ → ℝ => x none + ∑ j ∈ Finset.range k, x (some j) - a
    have h1 : Measurable fun x : Option ℕ → ℝ => x none := measurable_pi_apply none
    have h2 : Measurable fun x : Option ℕ → ℝ => ∑ j ∈ Finset.range k, x (some j) :=
      Finset.measurable_sum _ fun j _ => measurable_pi_apply (some j)
    exact (h1.add h2).sub_const a
  | some j =>
    have : (fun y => shiftSeq a y (some j)) = (fun p : (Option ℕ → ℝ) × ℕ => p.1 (some (p.2 + j))) ∘
          (fun y => (y, eqCount (y none) (fun j => y (some j)) a)) := rfl
    rw [this]
    refine Measurable.comp ?_ (measurable_id.prodMk hc)
    apply measurable_from_prod_countable_left
    intro k
    show Measurable fun x : Option ℕ → ℝ => x (some (k + j))
    exact measurable_pi_apply _

section single2
variable {μS : Measure ℝ} [IsProbabilityMeasure μS] {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

theorem shift_law (hS : IsTimeLaw μS) (Y : Option ℕ → Ω → ℝ) (hY : ∀ o, Measurable (Y o))
    (hind : iIndepFun Y P) (h0 : P.map (Y none) = eqLaw μS) (h1 : ∀ j, P.map (Y (some j)) = μS)
    (a : ℝ) (ha : 0 ≤ a) :
    P.map (fun ω => shiftSeq a (fun o => Y o ω)) = P.map (fun ω o => Y o ω) := by
  classical
  have hYm : Measurable (fun ω o => Y o ω) := measurable_pi_iff.mpr hY
  have : ∀ i, IsProbabilityMeasure (P.map (Y i)) := fun i => Measure.isProbabilityMeasure_map (hY i).aemeasurable
  rw [hind.map_fun_eq_infinitePi_map hY]
  apply Measure.eq_infinitePi
  intro s t ht
  have hsm : MeasurableSet ((s : Set (Option ℕ)).pi t) := MeasurableSet.pi s.countable_toSet (fun i _ => ht i)
  rw [Measure.map_apply (f := fun ω => shiftSeq a fun o => Y o ω) ((measurable_shiftSeq a).comp hYm) hsm]
  set T : ℕ → Ω → ℝ := fun k ω => Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω with hT
  set Bs : Set ℝ := if none ∈ s then t none else Set.univ with hBs
  have hBsm : MeasurableSet Bs := by rw [hBs]; split_ifs <;> [exact ht none; exact MeasurableSet.univ]
  set E : ℕ → Set Ω := fun k => {ω | a < T k ω ∧ (∀ m < k, T m ω ≤ a) ∧ T k ω - a ∈ Bs} with hE
  set C : ℕ → Set Ω := fun k => {ω | ∀ j, some j ∈ s → Y (some (k + j)) ω ∈ t (some j)} with hC
  have hae := good_single hS Y hY hind h0 h1
  -- Step 1: a.e. decomposition
  have hdecomp : (fun ω => shiftSeq a (fun o => Y o ω)) ⁻¹' ((s : Set (Option ℕ)).pi t) =ᵐ[P]
      ⋃ k, (E k ∩ C k) := by
    rw [Filter.eventuallyEq_set]
    filter_upwards [hae] with ω hω
    have hex : ∃ k, a < T k ω := by
      obtain ⟨K, hK⟩ := hω.2.2 (a - Y none ω)
      exact ⟨K, by simp only [hT]; linarith⟩
    set K := Nat.find hex with hKdef
    have hK1 : a < T K ω := Nat.find_spec hex
    have hK2 : ∀ m < K, T m ω ≤ a := fun m hm => not_lt.mp (Nat.find_min hex hm)
    have hcnt : eqCount (Y none ω) (fun j => Y (some j) ω) a = K :=
      eqCount_eq_of _ _ hω.2.1 a K hK1 hK2
    have hsh : ∀ o, shiftSeq a (fun o => Y o ω) o =
        Option.elim o (T K ω - a) (fun j => Y (some (K + j)) ω) := by
      intro o; cases o <;> simp [shiftSeq, hcnt, hT]
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, hsh, Set.mem_iUnion,
      Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨K, ⟨hK1, hK2, ?_⟩, ?_⟩
      · simp only [hBs]; split_ifs with hn
        · exact h none hn
        · trivial
      · intro j hj; exact h (some j) hj
    · rintro ⟨k, ⟨hk1, hk2, hk3⟩, hk4⟩
      have hkK : k = K := by
        apply le_antisymm
        · by_contra hc; push Not at hc
          have := hk2 K hc; linarith
        · by_contra hc; push Not at hc
          have := hK2 k hc; linarith
      subst hkK
      intro o ho
      cases o with
      | none => simp only [hBs, if_pos ho] at hk3; exact hk3
      | some j => exact hk4 j ho
  have hTm : ∀ k, Measurable (T k) :=
    fun k => (hY none).add (Finset.measurable_sum _ fun j _ => hY _)
  have hEm : ∀ k, MeasurableSet (E k) := by
    intro k
    have e : E k = {ω | a < T k ω} ∩ ((⋂ m, ⋂ (_ : m < k), {ω | T m ω ≤ a}) ∩
        ((fun ω => T k ω - a) ⁻¹' Bs)) := by
      ext ω; simp [hE]
    rw [e]
    exact (measurableSet_lt measurable_const (hTm k)).inter
      ((MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
        measurableSet_le (hTm m) measurable_const).inter (((hTm k).sub_const a) hBsm))
  have hCeq : ∀ k, C k = ⋂ j, ⋂ (_ : some j ∈ s), Y (some (k + j)) ⁻¹' t (some j) := by
    intro k; ext ω; simp [hC]
  have hCm : ∀ k, MeasurableSet (C k) := by
    intro k; rw [hCeq k]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hY _) (ht _)
  -- disjointness
  have hdisj : Pairwise (fun k k' => Disjoint (E k ∩ C k) (E k' ∩ C k')) := by
    intro k k' hkk'
    rw [Set.disjoint_left]
    rintro ω ⟨⟨hk1, hk2, _⟩, _⟩ ⟨⟨hk1', hk2', _⟩, _⟩
    rcases lt_or_gt_of_ne hkk' with h | h
    · have := hk2' k h; linarith
    · have := hk2 k' h; linarith
  -- independence of blocks
  set m : Option ℕ → MeasurableSpace Ω := fun o => (inferInstance : MeasurableSpace ℝ).comap (Y o)
    with hm
  have hiInd : iIndep m P := (iIndepFun_iff_iIndep _ _ _).mp hind
  have h_le : ∀ o, m o ≤ ‹MeasurableSpace Ω› := fun o => (hY o).comap_le
  set c : ENNReal := ∏ j ∈ Finset.eraseNone s, μS (t (some j)) with hc
  have hEC : ∀ k, P (E k ∩ C k) = P (E k) * c := by
    intro k
    set Sk : Set (Option ℕ) := {o | o = none ∨ ∃ j < k, o = some j} with hSk
    set Uk : Set (Option ℕ) := {o | ∃ j, k ≤ j ∧ o = some j} with hUk
    have hdis : Disjoint Sk Uk := by
      rw [Set.disjoint_left]
      rintro o (rfl | ⟨j, hj, rfl⟩) ⟨j', hj', hj''⟩
      · cases hj''
      · cases hj''; omega
    have hI := indep_iSup_of_disjoint h_le hiInd hdis
    have hYS : ∀ o ∈ Sk, Measurable[⨆ o ∈ Sk, m o] (Y o) := fun o ho =>
      Measurable.mono (comap_measurable (Y o)) (le_iSup₂ (f := fun o (_ : o ∈ Sk) => m o) o ho) le_rfl
    have hYU : ∀ o ∈ Uk, Measurable[⨆ o ∈ Uk, m o] (Y o) := fun o ho =>
      Measurable.mono (comap_measurable (Y o)) (le_iSup₂ (f := fun o (_ : o ∈ Uk) => m o) o ho) le_rfl
    have hTS : ∀ m' ≤ k, Measurable[⨆ o ∈ Sk, m o] (T m') := by
      intro m' hm'
      exact (hYS none (Or.inl rfl)).add (Finset.measurable_sum _ fun j hj =>
        hYS (some j) (Or.inr ⟨j, by simp at hj; omega, rfl⟩))
    have hE' : MeasurableSet[⨆ o ∈ Sk, m o] (E k) := by
      have e : E k = {ω | a < T k ω} ∩ ((⋂ m, ⋂ (_ : m < k), {ω | T m ω ≤ a}) ∩
          ((fun ω => T k ω - a) ⁻¹' Bs)) := by
        ext ω; simp [hE]
      rw [e]
      exact (measurableSet_lt measurable_const (hTS k le_rfl)).inter
        ((MeasurableSet.iInter fun m' => MeasurableSet.iInter fun hm' =>
          measurableSet_le (hTS m' hm'.le) measurable_const).inter (((hTS k le_rfl).sub_const a) hBsm))
    have hC' : MeasurableSet[⨆ o ∈ Uk, m o] (C k) := by
      rw [hCeq k]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (hYU (some (k + j)) ⟨k + j, by omega, rfl⟩) (ht _)
    rw [(Indep_iff _ _ P).mp hI (E k) (C k) hE' hC']
    congr 1
    have hindk : iIndepFun (fun j : ℕ => Y (some (k + j))) P :=
      hind.precomp (g := fun j : ℕ => (some (k + j) : Option ℕ))
        (fun x y hxy => by simpa using hxy)
    have e2 : C k = ⋂ j ∈ Finset.eraseNone s, Y (some (k + j)) ⁻¹' t (some j) := by
      rw [hCeq k]; ext ω; simp
    rw [e2, hindk.meas_biInter (fun j _ => ⟨t (some j), ht _, rfl⟩)]
    apply Finset.prod_congr rfl; intro j _
    rw [← Measure.map_apply (hY _) (ht _), h1]
  have hcr := crux hS Y hY hind h0 h1 a ha Bs hBsm
  rw [measure_congr hdecomp, measure_iUnion hdisj (fun k => (hEm k).inter (hCm k))]
  simp_rw [hEC]
  rw [ENNReal.tsum_mul_right]
  have hEeq : (fun k => P (E k)) = fun k => P {ω | a < Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω ∧
      (∀ m < k, Y none ω + ∑ j ∈ Finset.range m, Y (some j) ω ≤ a) ∧
      Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω - a ∈ Bs} := rfl
  rw [show (∑' k, P (E k)) = eqLaw μS Bs from hcr]
  rw [prod_option, hc]
  congr 1
  · rw [hBs]
    split_ifs with hn
    · rw [h0]
    · rw [← h0, measure_univ]
  · apply Finset.prod_congr rfl; intro j _; rw [h1]

lemma count_shift (y : Option ℕ → ℝ) (hX : ∀ j, 0 ≤ y (some j))
    (hdiv : ∀ t : ℝ, ∃ K, t < ∑ j ∈ Finset.range K, y (some j)) (a τ : ℝ) (hτ : 0 ≤ τ) :
    (eqCount (y none) (fun j => y (some j)) (a + τ) : ℝ) - eqCount (y none) (fun j => y (some j)) a =
      eqCount (shiftSeq a y none) (fun j => shiftSeq a y (some j)) τ := by
  set T : ℕ → ℝ := fun k => y none + ∑ j ∈ Finset.range k, y (some j) with hT
  have hex : ∃ k, a < T k := by
    obtain ⟨K, hK⟩ := hdiv (a - y none); exact ⟨K, by simp only [hT]; linarith⟩
  set K := Nat.find hex with hKdef
  have hK1 : a < T K := Nat.find_spec hex
  have hK2 : ∀ m < K, T m ≤ a := fun m hm => not_lt.mp (Nat.find_min hex hm)
  have hcnt : eqCount (y none) (fun j => y (some j)) a = K := eqCount_eq_of _ _ hX a K hK1 hK2
  have hsplit : ∀ m, T (K + m) = T K + ∑ j ∈ Finset.range m, y (some (K + j)) := by
    intro m; simp only [hT]; rw [Finset.sum_range_add]; ring
  have hex2 : ∃ m, a + τ < T (K + m) := by
    obtain ⟨M, hM⟩ := hdiv (a + τ - y none)
    refine ⟨M, ?_⟩
    have : ∑ j ∈ Finset.range M, y (some j) ≤ ∑ j ∈ Finset.range (K + M), y (some j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        (fun i _ _ => hX i)
    simp only [hT]; linarith
  set M := Nat.find hex2 with hMdef
  have hM1 : a + τ < T (K + M) := Nat.find_spec hex2
  have hM2 : ∀ m < M, T (K + m) ≤ a + τ := fun m hm => not_lt.mp (Nat.find_min hex2 hm)
  have hsh0 : shiftSeq a y none = T K - a := by simp [shiftSeq, hcnt, hT]
  have hshj : ∀ j, shiftSeq a y (some j) = y (some (K + j)) := by intro j; simp [shiftSeq, hcnt]
  have hc2 : eqCount (shiftSeq a y none) (fun j => shiftSeq a y (some j)) τ = M := by
    apply eqCount_eq_of
    · intro j; rw [hshj]; exact hX _
    · simp only [hsh0, hshj]; have := hsplit M; linarith
    · intro m hm; simp only [hsh0, hshj]; have := hsplit m; have := hM2 m hm; linarith
  have hc1 : eqCount (y none) (fun j => y (some j)) (a + τ) = K + M := by
    apply eqCount_eq_of _ _ hX
    · exact hM1
    · intro m hm
      by_cases hmK : m < K
      · have := hK2 m hmK; show T m ≤ a + τ; linarith
      · obtain ⟨m', rfl⟩ : ∃ m', m = K + m' := ⟨m - K, by omega⟩
        exact hM2 m' (by omega)
  rw [hc1, hcnt, hc2]; push_cast; ring

end single2

theorem stat (n : ℕ) (μS : Measure ℝ) [IsProbabilityMeasure μS]
    (hS : IsTimeLaw μS)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ServiceFamily Ω P n μS) (a τ : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ)
    (g : ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ ω, g (∑ i, ((F.Ne i ω (a + τ) : ℝ) - (F.Ne i ω a : ℝ))) ∂P =
      ∫⁻ ω, g (∑ i, (F.Ne i ω τ : ℝ)) ∂P := by
  classical
  have hind : ∀ i, iIndepFun (fun o => F.srv i o) P := fun i =>
    F.indep_srv.precomp (g := fun o : Option ℕ => (i, o)) (fun x y hxy => by simpa using hxy)
  have hgood : ∀ᵐ ω ∂P, ∀ i, 0 < F.srv i none ω ∧ (∀ j, 0 ≤ F.srv i (some j) ω) ∧
      ∀ t : ℝ, ∃ K, t < ∑ j ∈ Finset.range K, F.srv i (some j) ω := by
    rw [ae_all_iff]; intro i
    exact good_single hS (fun o => F.srv i o) (F.measurable_srv i) (hind i) (F.law_srv_none i)
      (F.law_srv_some i)
  set W : Ω → (Fin n → Option ℕ → ℝ) := fun ω i o => F.srv i o ω with hW
  have hWm : Measurable W := by
    rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro o; exact F.measurable_srv i o
  set shAll : (Fin n → Option ℕ → ℝ) → (Fin n → Option ℕ → ℝ) := fun z i => shiftSeq a (z i)
    with hshAll
  have hshm : Measurable shAll := by
    rw [measurable_pi_iff]; intro i; exact (measurable_shiftSeq a).comp (measurable_pi_apply i)
  set G : (Fin n → Option ℕ → ℝ) → ENNReal :=
    fun z => g (∑ i, (eqCount (z i none) (fun j => z i (some j)) τ : ℝ)) with hG
  have hGm : Measurable G := by
    refine hg.comp (Finset.measurable_sum _ fun i _ => ?_)
    have := measurable_eqCount (fun z : Fin n → Option ℕ → ℝ => z i none)
      (fun j z => z i (some j)) ((measurable_pi_apply none).comp (measurable_pi_apply i))
      (fun j => (measurable_pi_apply (some j)).comp (measurable_pi_apply i)) τ
    exact (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp this
  -- law of W
  have hprob : ∀ i o, IsProbabilityMeasure (P.map (F.srv i o)) :=
    fun i o => Measure.isProbabilityMeasure_map (F.measurable_srv i o).aemeasurable
  have hlawW : P.map W = Measure.infinitePi (fun i => Measure.infinitePi (fun o => P.map (F.srv i o))) := by
    have h1 := F.indep_srv.map_fun_eq_infinitePi_map (fun p : Fin n × Option ℕ => F.measurable_srv p.1 p.2)
    have hW' : W = (MeasurableEquiv.curry (Fin n) (Option ℕ) ℝ) ∘
        (fun ω (p : Fin n × Option ℕ) => F.srv p.1 p.2 ω) := by
      funext ω; rfl
    rw [hW', ← Measure.map_map (MeasurableEquiv.measurable _)
      (measurable_pi_iff.mpr fun p : Fin n × Option ℕ => F.measurable_srv p.1 p.2), h1]
    exact Measure.infinitePi_map_curry (fun i o => P.map (F.srv i o))
  have hinv : (P.map W).map shAll = P.map W := by
    rw [hlawW, hshAll, Measure.infinitePi_map_pi _ (fun i => measurable_shiftSeq a)]
    congr 1; funext i
    rw [← (hind i).map_fun_eq_infinitePi_map (F.measurable_srv i),
      Measure.map_map (measurable_shiftSeq a) (measurable_pi_iff.mpr (F.measurable_srv i))]
    exact shift_law hS (fun o => F.srv i o) (F.measurable_srv i) (hind i) (F.law_srv_none i)
      (F.law_srv_some i) a ha
  calc ∫⁻ ω, g (∑ i, ((F.Ne i ω (a + τ) : ℝ) - (F.Ne i ω a : ℝ))) ∂P
      = ∫⁻ ω, G (shAll (W ω)) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hgood] with ω hω
        simp only [hG, hshAll, hW]
        congr 1
        apply Finset.sum_congr rfl; intro i _
        exact count_shift (fun o => F.srv i o ω) (hω i).2.1 (hω i).2.2 a τ hτ
    _ = ∫⁻ z, G z ∂((P.map W).map shAll) := by
        rw [lintegral_map hGm hshm]; exact (lintegral_map (hGm.comp hshm) hWm).symm
    _ = ∫⁻ z, G z ∂(P.map W) := by rw [hinv]
    _ = ∫⁻ ω, g (∑ i, (F.Ne i ω τ : ℝ)) ∂P := by
        rw [lintegral_map hGm hWm]; rfl
end FwdAux
end GIGnBounds.Tail

open GIGnBounds.Tail

theorem solution (n : ℕ) (μS : Measure ℝ) [IsProbabilityMeasure μS]
    (hS : IsTimeLaw μS)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ServiceFamily Ω P n μS) (a τ : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ)
    (g : ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ ω, g (∑ i, ((F.Ne i ω (a + τ) : ℝ) - (F.Ne i ω a : ℝ))) ∂P =
      ∫⁻ ω, g (∑ i, (F.Ne i ω τ : ℝ)) ∂P :=
  GIGnBounds.Tail.FwdAux.stat n μS hS Ω P F a τ ha hτ g hg
