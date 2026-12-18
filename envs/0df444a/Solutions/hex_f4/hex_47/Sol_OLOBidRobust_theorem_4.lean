-- Prove2me | solution 1 for OLOBidRobust.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:13:36.014583+00:00
-- url     : https://prove2.me/submissions/61a9352a-7d2c-4f0a-a165-72d5ad822dc6

import Mathlib
import Definitions.hex_d0.hex_dc.Def_OLOBidRobust_Model
import Definitions.hex_b9.hex_bd.Def_OLOBidRobust_Known

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
namespace OLOBidRobust

lemma genInv_mem (F : ℝ → ℝ) (y : ℝ) : genInv F y ∈ Icc (0 : ℝ) 1 := by
  unfold genInv
  by_cases h : {v : ℝ | v ∈ Icc (0 : ℝ) 1 ∧ y ≤ F v}.Nonempty
  · obtain ⟨w, hw⟩ := h
    constructor
    · exact le_csInf ⟨w, hw⟩ (fun v hv => hv.1.1)
    · exact (csInf_le ⟨0, fun v hv => hv.1.1⟩ hw).trans hw.1.2
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]
    exact ⟨le_rfl, zero_le_one⟩

lemma myer_bdd (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    BddAbove ((fun r => r * (1 - cdf μ r)) '' Icc (0 : ℝ) 1) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have h1 := cdf_nonneg μ r
  have h2 := cdf_le_one μ r
  nlinarith [hr.1, hr.2]

lemma myer_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] : 0 ≤ Myer (cdf μ) := by
  unfold Myer
  have : (0 : ℝ) * (1 - cdf μ 0) ∈ (fun r => r * (1 - cdf μ r)) '' Icc (0 : ℝ) 1 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have := le_csSup (myer_bdd μ) this
  simpa using this

/-- `y · F⁻(1 − y) ≤ Myer(F)` for `y ∈ [0, 1]`. -/
lemma mul_genInv_le_myer (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ)
    (hy0 : 0 ≤ y) :
    y * genInv (cdf μ) (1 - y) ≤ Myer (cdf μ) := by
  set r := genInv (cdf μ) (1 - y) with hr
  have hrmem := genInv_mem (cdf μ) (1 - y)
  rcases eq_or_lt_of_le hy0 with hy | hy
  · rw [← hy, zero_mul]; exact myer_nonneg μ
  rcases eq_or_lt_of_le hrmem.1 with hr0 | hr0
  · have : r = 0 := hr0.symm
    rw [this, mul_zero]; exact myer_nonneg μ
  refine le_of_forall_lt_imp_le_of_dense (fun c hc => ?_)
  -- pick r' = max (c / y) 0 < r
  set r' := max (c / y) 0 with hr'
  have hcy : c / y < r := by rw [div_lt_iff₀ hy]; linarith
  have hr'r : r' < r := max_lt hcy hr0
  have hr'0 : 0 ≤ r' := le_max_right _ _
  have hr'1 : r' ≤ 1 := hr'r.le.trans hrmem.2
  -- F r' < 1 - y
  have hF : cdf μ r' < 1 - y := by
    by_contra hcon
    push Not at hcon
    have : r ≤ r' := csInf_le ⟨0, fun v hv => hv.1.1⟩ ⟨⟨hr'0, hr'1⟩, hcon⟩
    linarith
  have hmem : r' * (1 - cdf μ r') ∈ (fun r => r * (1 - cdf μ r)) '' Icc (0 : ℝ) 1 :=
    ⟨r', ⟨hr'0, hr'1⟩, rfl⟩
  have h1 := le_csSup (myer_bdd μ) hmem
  have h2 : c ≤ r' * y := by
    have : c / y ≤ r' := le_max_left _ _
    rwa [div_le_iff₀ hy] at this
  have h3 : r' * y ≤ r' * (1 - cdf μ r') := mul_le_mul_of_nonneg_left (by linarith) hr'0
  unfold Myer
  linarith

lemma bid_le_iff {ε : ℝ} (hε : 0 < ε) {K : ℕ} (i j : Fin (K + 1)) :
    bid ε i ≤ bid ε j ↔ i ≤ j := by
  unfold bid
  rw [mul_le_mul_iff_left₀ hε, Nat.cast_le]
  exact Iff.rfl

/-- The pointwise Abel identity `1(i ≤ n) b_n = b_i 1(i ≤ n) + ε ∑_{k ≥ i} 1(k + 1 ≤ n)`. -/
lemma rev_pointwise {ε : ℝ} (hε : 0 < ε) {K : ℕ} (i n : Fin (K + 1)) :
    (if bid ε i ≤ bid ε n then bid ε n else 0) =
      bid ε i * (if i ≤ n then 1 else 0) +
        ε * ∑ k : Fin K, (if i.val ≤ k.val then (if k.val + 1 ≤ n.val then (1 : ℝ) else 0) else 0) := by
  simp only [bid_le_iff hε]
  have hcount : ∑ k : Fin K, (if i.val ≤ k.val then (if k.val + 1 ≤ n.val then (1 : ℝ) else 0) else 0)
      = ((Finset.univ.filter (fun k : Fin K => i.val ≤ k.val ∧ k.val + 1 ≤ n.val)).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases h1 : i.val ≤ k.val <;> by_cases h2 : k.val + 1 ≤ n.val <;> simp [h1, h2]
  rw [hcount]
  have hcard : (Finset.univ.filter (fun k : Fin K => i.val ≤ k.val ∧ k.val + 1 ≤ n.val)).card =
      n.val - i.val := by
    have : (Finset.univ.filter (fun k : Fin K => i.val ≤ k.val ∧ k.val + 1 ≤ n.val)).map
        Fin.valEmbedding = Finset.Ico i.val n.val := by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
        Finset.mem_Ico]
      constructor
      · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; omega
      · intro h; exact ⟨⟨m, by omega⟩, ⟨h.1, by simp; omega⟩, rfl⟩
    rw [← Finset.card_map, this, Nat.card_Ico]
  rw [hcard]
  unfold bid
  by_cases h : i ≤ n
  · have h' : i.val ≤ n.val := h
    rw [if_pos h, if_pos h, Nat.cast_sub h']
    ring
  · have h' : n.val < i.val := by
      rw [Fin.le_iff_val_le_val] at h; omega
    rw [if_neg h, if_neg h, Nat.sub_eq_zero_of_le h'.le]
    simp

lemma ite_one_eq_indicator (P : ℝ → Prop) [DecidablePred P] :
    (fun v => if P v then (1 : ℝ) else 0) = {v | P v}.indicator 1 := by
  ext v; simp [Set.indicator]

lemma integral_ite_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℝ → Prop) [DecidablePred P]
    (hP : MeasurableSet {v | P v}) :
    ∫ v, (if P v then (1 : ℝ) else 0) ∂μ = (μ {v | P v}).toReal := by
  rw [ite_one_eq_indicator, integral_indicator_one hP, measureReal_def]

lemma integrable_ite_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℝ → Prop) [DecidablePred P]
    (hP : MeasurableSet {v | P v}) :
    Integrable (fun v => if P v then (1 : ℝ) else 0) μ := by
  rw [ite_one_eq_indicator]
  exact (integrable_const (1 : ℝ)).indicator hP

/-- Revenue of a measurable strategy against `h = b_i`, in quantile form. -/
lemma revSb_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (s : Strategy K) (hs : Measurable s) (i : Fin (K + 1)) :
    RevSb μ ε s i = bid ε i * (μ {v | i ≤ s v}).toReal +
      ε * ∑ k : Fin K, (if i.val ≤ k.val then pS μ s k else 0) := by
  unfold RevSb
  simp_rw [rev_pointwise hε i]
  have hmS : ∀ (P : Fin (K + 1) → Prop), MeasurableSet {v | P (s v)} := fun P =>
    hs (MeasurableSet.of_discrete (s := {n | P n}))
  have hint1 : Integrable (fun v => bid ε i * (if i ≤ s v then (1 : ℝ) else 0)) μ :=
    (integrable_ite_one μ (fun v => i ≤ s v) (hmS (fun n => i ≤ n))).const_mul _
  have hintk : ∀ k : Fin K, Integrable (fun v =>
      (if i.val ≤ k.val then (if k.val + 1 ≤ (s v).val then (1 : ℝ) else 0) else 0)) μ := by
    intro k
    by_cases h1 : i.val ≤ k.val
    · simp only [h1, if_true]
      exact integrable_ite_one μ (fun v => k.val + 1 ≤ (s v).val) (hmS (fun n => k.val + 1 ≤ n.val))
    · simp only [h1, if_false]; exact integrable_const _
  rw [integral_add hint1 ((integrable_finset_sum _ (fun k _ => hintk k)).const_mul ε),
    integral_const_mul, integral_const_mul, integral_finset_sum _ (fun k _ => hintk k)]
  congr 1
  · congr 1
    exact integral_ite_one μ (fun v => i ≤ s v) (hmS (fun n => i ≤ n))
  · congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases h1 : i.val ≤ k.val
    · simp only [if_pos h1]
      exact integral_ite_one μ (fun v => k.val + 1 ≤ (s v).val) (hmS (fun n => k.val + 1 ≤ n.val))
    · simp [h1]

lemma pS_mem (μ : Measure ℝ) [IsProbabilityMeasure μ] {K : ℕ} (s : Strategy K) (k : Fin K) :
    pS μ s k ∈ Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, by
    unfold pS
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)⟩

/-- One round of Theorem 2: `Rev(s, b_i) ≤ Myer(F) + ⟨∇u(p | F, b_i), 0 − p⟩`. -/
lemma round_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (s : Strategy K) (hs : Measurable s) (i : Fin (K + 1)) :
    RevSb μ ε s i ≤ Myer (cdf μ) +
      ∑ k, gradP (cdf μ) ε (pS μ s) i k * (0 - pS μ s k) := by
  rw [revSb_eq μ hε s hs i]
  by_cases hi : i.val = 0
  · have hb : bid ε i = 0 := by simp [bid, hi]
    rw [hb, zero_mul, zero_add]
    have hg : ∀ k : Fin K, gradP (cdf μ) ε (pS μ s) i k = -ε := by
      intro k; unfold gradP; rw [if_neg (by omega), if_neg (by omega)]
    simp_rw [hg, hi, zero_le, if_true]
    have := myer_nonneg μ
    rw [Finset.mul_sum]
    have : ∑ k : Fin K, -ε * (0 - pS μ s k) = ∑ k : Fin K, ε * pS μ s k :=
      Finset.sum_congr rfl (fun k _ => by ring)
    linarith
  · set i' : Fin K := ⟨i.val - 1, by omega⟩ with hi'
    have hpi : pExt (pS μ s) i.val = pS μ s i' := by
      unfold pExt; rw [dif_neg hi, dif_pos (by omega)]
    have hmeas : (μ {v | i ≤ s v}).toReal = pS μ s i' := by
      unfold pS
      congr 2
      ext v
      simp only [Set.mem_setOf_eq, Fin.le_iff_val_le_val, hi']
      omega
    rw [hmeas]
    have hsplit : ∑ k, gradP (cdf μ) ε (pS μ s) i k * (0 - pS μ s k) =
        -(genInv (cdf μ) (1 - pS μ s i') - bid ε i) * pS μ s i' +
          ε * ∑ k : Fin K, (if i.val ≤ k.val then pS μ s k else 0) := by
      have hterm : ∀ k : Fin K, gradP (cdf μ) ε (pS μ s) i k * (0 - pS μ s k) =
          (if k = i' then -(genInv (cdf μ) (1 - pS μ s i') - bid ε i) * pS μ s i' else 0) +
            ε * (if i.val ≤ k.val then pS μ s k else 0) := by
        intro k
        unfold gradP
        rw [hpi]
        by_cases h1 : k.val + 1 < i.val
        · have : k ≠ i' := by intro h; rw [h] at h1; simp [hi'] at h1; omega
          rw [if_pos h1, if_neg this, if_neg (by omega)]; ring
        · by_cases h2 : k.val + 1 = i.val
          · have : k = i' := by ext; simp [hi']; omega
            rw [if_neg h1, if_pos h2, if_pos this, if_neg (by omega), this]; ring
          · have : k ≠ i' := by intro h; rw [h] at h2; simp [hi'] at h2; omega
            rw [if_neg h1, if_neg h2, if_neg this, if_pos (by omega)]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i', if_pos (Finset.mem_univ _),
        Finset.mul_sum]
    rw [hsplit]
    have hy := (pS_mem μ s i').1
    have := mul_genInv_le_myer μ (pS μ s i') hy
    nlinarith

lemma gradP_abs_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hεK : ε ≤ 1 / K) (F : ℝ → ℝ) (p : Fin K → ℝ)
    (i : Fin (K + 1)) (k : Fin K) : |gradP F ε p i k| ≤ 1 := by
  have hK : (K : ℝ) * ε ≤ 1 := by
    rcases Nat.eq_zero_or_pos K with h | h
    · simp [h]
    · have : (0 : ℝ) < K := by exact_mod_cast h
      rw [le_div_iff₀ this] at hεK; linarith
  have hb0 : 0 ≤ bid ε i := by unfold bid; positivity
  have hb1 : bid ε i ≤ 1 := by
    unfold bid
    have : ((i : ℕ) : ℝ) ≤ K := by exact_mod_cast (Nat.lt_succ_iff.mp i.isLt)
    nlinarith
  have hε1 : ε ≤ 1 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by
      intro h; subst h; exact Fin.elim0 k))
    nlinarith
  have hg := genInv_mem F (1 - pExt p i.val)
  unfold gradP
  split_ifs
  · simp
  · rw [abs_le]; constructor <;> linarith [hg.1, hg.2]
  · rw [abs_le]; constructor <;> linarith

end OLOBidRobust



set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
namespace OLOBidRobust

/-- A CDF-like function on `[0, 1]`: monotone, right-continuous on `[0, 1)`, `F 0 ≥ 0`, `F 1 = 1`. -/
structure GoodCDF (F : ℝ → ℝ) : Prop where
  mono : MonotoneOn F (Icc 0 1)
  rc : ∀ x ∈ Ico (0 : ℝ) 1, ContinuousWithinAt F (Ici x) x
  zero_le : 0 ≤ F 0
  one : F 1 = 1

lemma genInv_set_bdd (F : ℝ → ℝ) (u : ℝ) :
    BddBelow {v : ℝ | v ∈ Icc (0 : ℝ) 1 ∧ u ≤ F v} := ⟨0, fun _ hv => hv.1.1⟩

lemma genInv_le_of {F : ℝ → ℝ} {u x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (h : u ≤ F x) :
    genInv F u ≤ x := csInf_le (genInv_set_bdd F u) ⟨hx, h⟩

lemma le_F_genInv {F : ℝ → ℝ} (hF : GoodCDF F) {u : ℝ} (hu : u ≤ 1) :
    u ≤ F (genInv F u) := by
  set S := {v : ℝ | v ∈ Icc (0 : ℝ) 1 ∧ u ≤ F v}
  have hne : S.Nonempty := ⟨1, ⟨le_rfl.trans' zero_le_one, le_rfl⟩, by rw [hF.one]; exact hu⟩
  have ha : sInf S ∈ Icc (0 : ℝ) 1 := genInv_mem F u
  change u ≤ F (sInf S)
  set a := sInf S
  rcases eq_or_lt_of_le ha.2 with h1 | h1
  · rw [h1, hF.one]; exact hu
  -- F ≥ u on (a, 1]
  have hev : ∀ v ∈ Ioc a 1, u ≤ F v := by
    intro v hv
    obtain ⟨w, hwS, hwv⟩ := exists_lt_of_csInf_lt hne hv.1
    exact hwS.2.trans (hF.mono hwS.1 ⟨by linarith [ha.1, hwS.1.1], hv.2⟩ hwv.le)
  have hc : ContinuousWithinAt F (Ioi a) a := (hF.rc a ⟨ha.1, h1⟩).mono Ioi_subset_Ici_self
  refine ge_of_tendsto hc ?_
  have : Ioc a 1 ∈ nhdsWithin a (Ioi a) := Ioc_mem_nhdsGT h1
  filter_upwards [this] with v hv using hev v hv

lemma genInv_le_iff {F : ℝ → ℝ} (hF : GoodCDF F) {u x : ℝ} (hu : u ≤ 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : genInv F u ≤ x ↔ u ≤ F x := by
  constructor
  · intro h
    exact (le_F_genInv hF hu).trans (hF.mono (genInv_mem F u) hx h)
  · exact genInv_le_of hx

lemma lt_genInv_iff {F : ℝ → ℝ} (hF : GoodCDF F) {u x : ℝ} (hu : u ≤ 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : x < genInv F u ↔ F x < u := by
  rw [← not_le, genInv_le_iff hF hu hx, not_le]

lemma genInv_mono {F : ℝ → ℝ} (hF : GoodCDF F) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    genInv F a ≤ genInv F b :=
  genInv_le_of (genInv_mem F b) (hab.trans (le_F_genInv hF hb))

lemma genInv_monotoneOn {F : ℝ → ℝ} (hF : GoodCDF F) : MonotoneOn (genInv F) (Iic 1) :=
  fun _ _ _ hb hab => genInv_mono hF hab hb

lemma genInv_zero {F : ℝ → ℝ} (hF : GoodCDF F) : genInv F 0 = 0 :=
  le_antisymm (genInv_le_of ⟨le_rfl, zero_le_one⟩ hF.zero_le) (genInv_mem F 0).1

lemma goodCDF_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) :
    GoodCDF (cdf μ) where
  mono := (monotone_cdf μ).monotoneOn _
  rc := fun x _ => (cdf μ).right_continuous x
  zero_le := cdf_nonneg μ 0
  one := by
    have h1 : μ (Iic 1) = 1 := le_antisymm prob_le_one (hμ ▸ measure_mono Icc_subset_Iic_self)
    have := ofReal_cdf μ 1
    rw [h1] at this
    have h2 := cdf_nonneg μ 1
    rw [← ENNReal.ofReal_one] at this
    exact (ENNReal.ofReal_eq_ofReal_iff h2 zero_le_one).mp this

lemma measure_compl_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) :
    μ (Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [prob_compl_eq_one_sub measurableSet_Icc, hμ, tsub_self]

lemma ae_mem_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) :
    ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1 :=
  measure_eq_zero_iff_ae_notMem.mp (measure_compl_Icc μ hμ) |>.mono (fun v hv => by simpa using hv)

/-- The Lebesgue measure on `(0, 1)`. -/
noncomputable abbrev leb01 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance : IsProbabilityMeasure leb01 := ⟨by simp [leb01]⟩

lemma aemeasurable_genInv (F : ℝ → ℝ) (hF : GoodCDF F) : AEMeasurable (genInv F) leb01 :=
  aemeasurable_restrict_of_monotoneOn measurableSet_Ioo
    ((genInv_monotoneOn hF).mono (fun u hu => hu.2.le))

/-- Quantile transform: `F⁻` pushes the Lebesgue measure on `(0, 1)` forward to `μ`. -/
lemma map_genInv (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) :
    leb01.map (genInv (cdf μ)) = μ := by
  have hF := goodCDF_cdf μ hμ
  refine (Measure.ext_of_Iic _ _ (fun x => ?_))
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_genInv _ hF) measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Ioo]
  rcases lt_or_ge x 0 with hx | hx
  · have h1 : genInv (cdf μ) ⁻¹' Iic x ∩ Ioo 0 1 = ∅ := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      intro h; linarith [(genInv_mem (cdf μ) u).1, h.1]
    have h2 : μ (Iic x) = 0 := measure_mono_null (fun v hv => by
      intro hv'; simp only [mem_Iic] at hv; linarith [hv'.1]) (measure_compl_Icc μ hμ)
    rw [h1, h2, measure_empty]
  rcases lt_or_ge x 1 with hx1 | hx1
  · have h1 : genInv (cdf μ) ⁻¹' Iic x ∩ Ioo 0 1 = Ioc 0 (cdf μ x) ∩ Ioo 0 1 := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨h, hu⟩
        exact ⟨⟨hu.1, (genInv_le_iff hF hu.2.le ⟨hx, hx1.le⟩).mp h⟩, hu⟩
      · rintro ⟨h, hu⟩
        exact ⟨(genInv_le_iff hF hu.2.le ⟨hx, hx1.le⟩).mpr h.2, hu⟩
    rw [h1, ← ofReal_cdf μ x]
    have hc1 := cdf_le_one μ x
    have hc0 := cdf_nonneg μ x
    rcases eq_or_lt_of_le hc1 with he | hlt
    · rw [he]
      have : Ioc (0 : ℝ) 1 ∩ Ioo 0 1 = Ioo 0 1 := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ioo]; constructor
        · exact fun h => h.2
        · exact fun h => ⟨⟨h.1, h.2.le⟩, h⟩
      rw [this, Real.volume_Ioo]; simp
    · have : Ioc (0 : ℝ) (cdf μ x) ∩ Ioo 0 1 = Ioc 0 (cdf μ x) := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ioo]; constructor
        · exact fun h => h.1
        · exact fun h => ⟨h, h.1, lt_of_le_of_lt h.2 hlt⟩
      rw [this, Real.volume_Ioc, sub_zero]
  · have h1 : genInv (cdf μ) ⁻¹' Iic x ∩ Ioo 0 1 = Ioo 0 1 := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, and_iff_right_iff_imp]
      intro _; exact (genInv_mem _ u).2.trans hx1
    have h2 : μ (Iic x) = 1 :=
      le_antisymm prob_le_one (hμ ▸ measure_mono (fun v hv => by
        simp only [mem_Iic]; exact hv.2.trans hx1))
    rw [h1, h2, Real.volume_Ioo]; simp

lemma integral_eq_genInv (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (g : ℝ → ℝ) (hg : AEStronglyMeasurable g μ) :
    ∫ v, g v ∂μ = ∫ u in Ioo (0 : ℝ) 1, g (genInv (cdf μ) u) := by
  have hmap := map_genInv μ hμ
  conv_lhs => rw [← hmap]
  rw [integral_map (aemeasurable_genInv _ (goodCDF_cdf μ hμ)) (by rw [hmap]; exact hg)]

lemma measure_eq_genInv (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (A : Set ℝ) (hA : MeasurableSet A) :
    μ A = volume (genInv (cdf μ) ⁻¹' A ∩ Ioo 0 1) := by
  conv_lhs => rw [← map_genInv μ hμ]
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_genInv _ (goodCDF_cdf μ hμ)) hA,
    Measure.restrict_apply' measurableSet_Ioo]

end OLOBidRobust



set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open Classical
namespace OLOBidRobust

/-! ### Measurable strategies -/

lemma measurableSet_strat {K : ℕ} (s : Strategy K) (hs : Measurable s) (P : Fin (K + 1) → Prop) :
    MeasurableSet {v | P (s v)} :=
  hs (MeasurableSet.of_discrete (s := {n | P n}))

lemma integral_comp_strat (μ : Measure ℝ) [IsProbabilityMeasure μ] {K : ℕ} (s : Strategy K)
    (hs : Measurable s) (φ : Fin (K + 1) → ℝ) :
    ∫ v, φ (s v) ∂μ = ∑ j, φ j * qS μ s j := by
  have hpt : (fun v => φ (s v)) = fun v => ∑ j, φ j * (if s v = j then (1 : ℝ) else 0) := by
    ext v
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ (s v) φ, if_pos (Finset.mem_univ _)]
  rw [hpt, integral_finsetSum _ (fun j _ => (integrable_ite_one μ (fun v => s v = j)
    (measurableSet_strat s hs (fun n => n = j))).const_mul _)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_const_mul, integral_ite_one μ (fun v => s v = j)
    (measurableSet_strat s hs (fun n => n = j))]
  rfl

lemma qS_nonneg (μ : Measure ℝ) {K : ℕ} (s : Strategy K) (j : Fin (K + 1)) : 0 ≤ qS μ s j :=
  ENNReal.toReal_nonneg

lemma sum_qS (μ : Measure ℝ) [IsProbabilityMeasure μ] {K : ℕ} (s : Strategy K)
    (hs : Measurable s) : ∑ j, qS μ s j = 1 := by
  have := integral_comp_strat μ s hs (fun _ => 1)
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at this
  exact this.symm

lemma qS_mem (μ : Measure ℝ) [IsProbabilityMeasure μ] {K : ℕ} (s : Strategy K)
    (hs : Measurable s) : qS μ s ∈ QSet K :=
  ⟨qS_nonneg μ s, sum_qS μ s hs⟩

/-! ### Partial sums -/

lemma psum_nonneg {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (n : ℕ) : 0 ≤ psum q n :=
  Finset.sum_nonneg (fun m _ => hq.1 m)

lemma psum_le_one {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (n : ℕ) : psum q n ≤ 1 :=
  calc psum q n ≤ ∑ m, q m := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun m _ _ => hq.1 m)
    _ = 1 := hq.2

lemma psum_mem {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (n : ℕ) : psum q n ∈ Icc (0 : ℝ) 1 :=
  ⟨psum_nonneg hq n, psum_le_one hq n⟩

lemma psum_mono {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) {a b : ℕ} (hab : a ≤ b) :
    psum q a ≤ psum q b :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; omega) (fun m _ _ => hq.1 m)

lemma psum_zero {K : ℕ} (q : Fin (K + 1) → ℝ) : psum q 0 = 0 := by
  unfold psum; simp

lemma psum_top {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) : psum q (K + 1) = 1 := by
  unfold psum
  rw [Finset.filter_true_of_mem (fun m _ => m.isLt)]
  exact hq.2

lemma psum_succ {K : ℕ} (q : Fin (K + 1) → ℝ) (j : Fin (K + 1)) :
    psum q (j.val + 1) = psum q j.val + q j := by
  unfold psum
  have : Finset.univ.filter (fun m : Fin (K + 1) => m.val < j.val + 1) =
      insert j (Finset.univ.filter (fun m : Fin (K + 1) => m.val < j.val)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (h | h)
      · rw [h]; omega
      · omega
  rw [this, Finset.sum_insert (by simp), add_comm]

/-- `∑_{j ≥ i} q_j = 1 − ∑_{j < i} q_j`. -/
lemma sum_ge_eq {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (i : Fin (K + 1)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), q j = 1 - psum q i.val := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (K + 1) => i ≤ j) q
  rw [hq.2] at h
  unfold psum
  have : Finset.univ.filter (fun j : Fin (K + 1) => ¬ i ≤ j) =
      Finset.univ.filter (fun m : Fin (K + 1) => m.val < i.val) :=
    Finset.filter_congr (fun m _ => by rw [Fin.le_iff_val_le_val]; omega)
  rw [this] at h; linarith

lemma one_sub_psum_qS (μ : Measure ℝ) [IsProbabilityMeasure μ] {K : ℕ} (s : Strategy K)
    (hs : Measurable s) (i : Fin (K + 1)) :
    1 - psum (qS μ s) i.val = (μ {v | i ≤ s v}).toReal := by
  rw [← sum_ge_eq (qS_mem μ s hs) i, ← integral_ite_one μ (fun v => i ≤ s v)
    (measurableSet_strat s hs (fun n => i ≤ n))]
  have := integral_comp_strat μ s hs (fun j => if i ≤ j then 1 else 0)
  rw [this, Finset.sum_filter]
  exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)

/-! ### The utility of a measurable strategy -/

lemma integrable_indicator_id (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (A : Set ℝ) (hA : MeasurableSet A) :
    Integrable (fun v => A.indicator id v) μ := by
  refine (integrable_const (1 : ℝ)).mono' ?_ ?_
  · exact (measurable_id.indicator hA).aestronglyMeasurable
  · filter_upwards [ae_mem_Icc μ hμ] with v hv
    by_cases h : v ∈ A
    · simp [Set.indicator_of_mem h, abs_of_nonneg hv.1, hv.2]
    · simp [Set.indicator_of_notMem h]

lemma uSb_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) {ε : ℝ} (hε : 0 < ε)
    {K : ℕ} (s : Strategy K) (hs : Measurable s) (i : Fin (K + 1)) :
    uSb μ ε s i = ∫ v, {v | i ≤ s v}.indicator id v ∂μ -
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), bid ε j * qS μ s j := by
  unfold uSb
  simp only [bid_le_iff hε]
  set φ : Fin (K + 1) → ℝ := fun j => if i ≤ j then bid ε j else 0 with hφ
  have hpt : (fun v => if i ≤ s v then v - bid ε (s v) else 0) =
      fun v => {v | i ≤ s v}.indicator id v - φ (s v) := by
    ext v
    by_cases h : i ≤ s v
    · simp [Set.indicator_of_mem (show v ∈ {v | i ≤ s v} from h), hφ, h]
    · simp [Set.indicator_of_notMem (show v ∉ {v | i ≤ s v} from h), hφ, h]
  have h1 := integrable_indicator_id μ hμ _ (measurableSet_strat s hs (fun n => i ≤ n))
  have h2 : Integrable (fun v => φ (s v)) μ := by
    refine (integrable_const (∑ j : Fin (K + 1), |φ j|)).mono' ?_ ?_
    · exact ((measurable_of_countable φ).comp hs).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun v => ?_)
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun j => |φ j|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ (s v))
  rw [hpt, integral_sub h1 h2, integral_comp_strat μ s hs φ, Finset.sum_filter]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by simp only [hφ]; split_ifs <;> simp)

lemma revSb_eq_qS (μ : Measure ℝ) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε)
    {K : ℕ} (s : Strategy K) (hs : Measurable s) (i : Fin (K + 1)) :
    RevSb μ ε s i = RevQb ε (qS μ s) i := by
  unfold RevSb RevQb
  simp only [bid_le_iff hε]
  rw [integral_comp_strat μ s hs (fun j => if i ≤ j then bid ε j else 0), Finset.sum_filter]
  exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)

/-! ### Top-quantile bound (rearrangement) -/

lemma genInv_eq_zero_of_one_lt {F : ℝ → ℝ} (hle : ∀ v ∈ Icc (0 : ℝ) 1, F v ≤ 1) {u : ℝ}
    (hu : 1 < u) : genInv F u = 0 := by
  unfold genInv
  have : {v : ℝ | v ∈ Icc (0 : ℝ) 1 ∧ u ≤ F v} = ∅ := by
    ext v; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    intro hv; linarith [hle v hv]
  rw [this, Real.sInf_empty]

lemma measurable_genInv {F : ℝ → ℝ} (hF : GoodCDF F) (hle : ∀ v ∈ Icc (0 : ℝ) 1, F v ≤ 1) :
    Measurable (genInv F) := by
  have hmono : Monotone (fun u => genInv F (min u 1)) := fun a b hab =>
    genInv_mono hF (min_le_min_right 1 hab) (min_le_right _ _)
  have : genInv F = fun u => if u ≤ 1 then genInv F (min u 1) else 0 := by
    ext u
    by_cases hu : u ≤ 1
    · rw [if_pos hu, min_eq_left hu]
    · rw [if_neg hu]
      exact genInv_eq_zero_of_one_lt hle (not_le.mp hu)
  rw [this]
  exact Measurable.ite (p := fun u : ℝ => u ≤ 1) measurableSet_Iic hmono.measurable measurable_const

lemma integrableOn_genInv {F : ℝ → ℝ} (hF : GoodCDF F) (hle : ∀ v ∈ Icc (0 : ℝ) 1, F v ≤ 1)
    (S : Set ℝ) (hS : S ⊆ Ioo 0 1) : IntegrableOn (genInv F) S volume := by
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hS).trans_lt measure_Ioo_lt_top⟩
  refine (integrable_const (1 : ℝ)).mono' (measurable_genInv hF hle).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun u => ?_)
  have := genInv_mem F u
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2

/-- Among sets of Lebesgue measure `m` in `(0, 1)`, the integral of the non-decreasing `F⁻` is
largest on the top interval `(1 − m, 1)`. -/
lemma setIntegral_genInv_le {F : ℝ → ℝ} (hF : GoodCDF F) (hle : ∀ v ∈ Icc (0 : ℝ) 1, F v ≤ 1)
    (B : Set ℝ) (hB : MeasurableSet B) (hB01 : B ⊆ Ioo 0 1) :
    ∫ u in B, genInv F u ≤ ∫ u in Ioo (1 - volume.real B) 1, genInv F u := by
  set f := genInv F
  set m := volume.real B
  set c := 1 - m
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hm1 : m ≤ 1 := by
    have := measureReal_mono (μ := volume) hB01 (measure_Ioo_lt_top.ne)
    rw [Real.volume_real_Ioo] at this; simpa using this
  have hc0 : 0 ≤ c := by simp only [c]; linarith
  have hc1 : c ≤ 1 := by simp only [c]; linarith
  set C := Ioo c 1
  have hC01 : C ⊆ Ioo 0 1 := fun u hu => ⟨lt_of_le_of_lt hc0 hu.1, hu.2⟩
  have hvC : volume.real C = m := by
    simp only [C, Real.volume_real_Ioo]; rw [max_eq_left (by simp only [c]; linarith)]; ring
  have hiB := integrableOn_genInv hF hle B hB01
  have hiC := integrableOn_genInv hF hle C hC01
  have h1 := integral_inter_add_sdiff (μ := volume) (f := f) (s := B) (t := C) measurableSet_Ioo hiB
  have h2 := integral_inter_add_sdiff (μ := volume) (f := f) (s := C) (t := B) hB hiC
  have hd1 := measureReal_inter_add_sdiff (μ := volume) (s := B) (t := C) measurableSet_Ioo
    ((measure_mono hB01).trans_lt measure_Ioo_lt_top).ne
  have hd2 := measureReal_inter_add_sdiff (μ := volume) (s := C) (t := B) hB
    (measure_Ioo_lt_top).ne
  have hdeq : volume.real (B \ C) = volume.real (C \ B) := by
    rw [inter_comm] at hd2; linarith
  have hfc := genInv_mem F c
  have hle1 : ∫ u in B \ C, f u ≤ ∫ u in B \ C, f c := by
    refine setIntegral_mono_on (hiB.mono_set diff_subset) (integrableOn_const ?_) (hB.diff measurableSet_Ioo) ?_
    · exact ((measure_mono (diff_subset.trans hB01)).trans_lt measure_Ioo_lt_top).ne
    · intro u hu
      have hu01 := hB01 hu.1
      have : u ≤ c := by
        by_contra h; exact hu.2 ⟨not_le.mp h, hu01.2⟩
      exact genInv_mono hF this hc1
  have hle2 : ∫ u in C \ B, f c ≤ ∫ u in C \ B, f u := by
    refine setIntegral_mono_on (integrableOn_const ?_) (hiC.mono_set diff_subset)
      (measurableSet_Ioo.diff hB) ?_
    · exact ((measure_mono (diff_subset.trans hC01)).trans_lt measure_Ioo_lt_top).ne
    · intro u hu
      exact genInv_mono hF hu.1.1.le hu.1.2.le
  rw [setIntegral_const, smul_eq_mul] at hle1 hle2
  rw [hdeq] at hle1
  rw [inter_comm] at h2
  nlinarith

/-- The top-quantile bound: `∫_A v dμ ≤ ∫_{1 − μ(A)}^1 F⁻`. -/
lemma integral_top_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (A : Set ℝ) (hA : MeasurableSet A) :
    ∫ v, A.indicator id v ∂μ ≤
      ∫ u in (1 - (μ A).toReal)..1, genInv (cdf μ) u := by
  have hF := goodCDF_cdf μ hμ
  have hle : ∀ v ∈ Icc (0 : ℝ) 1, cdf μ v ≤ 1 := fun v _ => cdf_le_one μ v
  have hmeas := measurable_genInv hF hle
  rw [integral_eq_genInv μ hμ _ (measurable_id.indicator hA).aestronglyMeasurable]
  set f := genInv (cdf μ)
  have : (fun u => A.indicator id (f u)) = (f ⁻¹' A).indicator f := by
    ext u
    by_cases h : f u ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show u ∈ f ⁻¹' A from h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show u ∉ f ⁻¹' A from h)]
  rw [this, setIntegral_indicator (hmeas hA)]
  have hB : MeasurableSet (Ioo 0 1 ∩ f ⁻¹' A) := measurableSet_Ioo.inter (hmeas hA)
  have hvol : volume.real (Ioo 0 1 ∩ f ⁻¹' A) = (μ A).toReal := by
    rw [measure_eq_genInv μ hμ A hA, inter_comm]; rfl
  have := setIntegral_genInv_le hF hle _ hB inter_subset_left
  rw [hvol] at this
  refine this.trans (le_of_eq ?_)
  have h1 : 1 - (μ A).toReal ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := μ A)]
  rw [intervalIntegral.integral_of_le h1, integral_Ioc_eq_integral_Ioo]

/-- Rearrangement: every measurable strategy is dominated by the formulation (5) at its bidding
probabilities. -/
lemma uSb_le_uQb (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) {ε : ℝ}
    (hε : 0 < ε) {K : ℕ} (s : Strategy K) (hs : Measurable s) (i : Fin (K + 1)) :
    uSb μ ε s i ≤ uQb (cdf μ) ε (qS μ s) i := by
  rw [uSb_eq μ hμ hε s hs i]
  unfold uQb
  have := integral_top_le μ hμ _ (measurableSet_strat s hs (fun n => i ≤ n))
  rw [← one_sub_psum_qS μ s hs i, sub_sub_cancel] at this
  linarith

/-! ### Supergradient of (5) -/

lemma intervalIntegrable_genInv {F : ℝ → ℝ} (hF : GoodCDF F) {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) :
    IntervalIntegrable (genInv F) volume a b :=
  ((genInv_monotoneOn hF).mono (fun u hu => by
    rcases hu with ⟨_, h2⟩; exact (h2.trans (max_le ha hb)))).intervalIntegrable

lemma integral_genInv_diff_le {F : ℝ → ℝ} (hF : GoodCDF F) {S S' : ℝ} (hS : S ∈ Icc (0 : ℝ) 1)
    (hS' : S' ∈ Icc (0 : ℝ) 1) :
    (∫ u in S'..1, genInv F u) - (∫ u in S..1, genInv F u) ≤ genInv F S * (S - S') := by
  have hsub := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_genInv hF (a := S') (b := 1) hS'.2 le_rfl)
    (intervalIntegrable_genInv hF hS'.2 hS.2)
  -- ∫_{S'}^1 - ∫_{S'}^S = ∫_S^1
  have h3 : (∫ u in S'..1, genInv F u) - (∫ u in S..1, genInv F u) = ∫ u in S'..S, genInv F u := by
    linarith
  rw [h3]
  rcases le_total S' S with h | h
  · have := intervalIntegral.integral_mono_on h (intervalIntegrable_genInv hF hS'.2 hS.2)
      intervalIntegrable_const (fun u hu => genInv_mono hF hu.2 hS.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · have := intervalIntegral.integral_mono_on h intervalIntegrable_const
      (intervalIntegrable_genInv hF hS.2 hS'.2) (fun u hu => genInv_mono hF hu.1 (hu.2.trans hS'.2))
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    rw [intervalIntegral.integral_symm]
    linarith

lemma sum_gradQ_mul {F : ℝ → ℝ} {ε : ℝ} {K : ℕ} (q : Fin (K + 1) → ℝ) (i : Fin (K + 1))
    (x : Fin (K + 1) → ℝ) :
    ∑ j, gradQ F ε q i j * x j = genInv F (psum q i.val) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), x j -
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), bid ε j * x j := by
  unfold gradQ
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : i ≤ j
  · rw [if_neg (by rw [Fin.le_iff_val_le_val] at h; omega), if_pos h]; ring
  · rw [if_pos (by rw [Fin.le_iff_val_le_val] at h; omega), if_neg h]; ring

lemma supergrad {F : ℝ → ℝ} (hF : GoodCDF F) (ε : ℝ) {K : ℕ} {q q' : Fin (K + 1) → ℝ}
    (hq : q ∈ QSet K) (hq' : q' ∈ QSet K) (i : Fin (K + 1)) :
    uQb F ε q' i ≤ uQb F ε q i + ∑ j, gradQ F ε q i j * (q' j - q j) := by
  rw [sum_gradQ_mul]
  unfold uQb
  have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), (q' j - q j) =
      psum q i.val - psum q' i.val := by
    rw [Finset.sum_sub_distrib, sum_ge_eq hq', sum_ge_eq hq]; ring
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), bid ε j * (q' j - q j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), bid ε j * q' j -
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), bid ε j * q j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [h1, h2]
  have := integral_genInv_diff_le hF (psum_mem hq i.val) (psum_mem hq' i.val)
  linarith

/-! ### Revenue identity -/

lemma gradQ_zero {F : ℝ → ℝ} (hF : GoodCDF F) (ε : ℝ) {K : ℕ} (q : Fin (K + 1) → ℝ)
    (i : Fin (K + 1)) : gradQ F ε q i 0 = 0 := by
  unfold gradQ
  split_ifs with h
  · rfl
  · have : i.val = 0 := by simp only [Fin.val_zero] at h; omega
    rw [this, psum_zero, genInv_zero hF]; simp [bid]

lemma sum_gradQ_single {F : ℝ → ℝ} (hF : GoodCDF F) (ε : ℝ) {K : ℕ} (q : Fin (K + 1) → ℝ)
    (i : Fin (K + 1)) (x : Fin (K + 1) → ℝ) :
    ∑ j, gradQ F ε q i j * ((Pi.single 0 1 : Fin (K + 1) → ℝ) j - x j) =
      -∑ j, gradQ F ε q i j * x j := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  have : ∑ j, gradQ F ε q i j * (Pi.single 0 1 : Fin (K + 1) → ℝ) j = 0 := by
    rw [Finset.sum_eq_single (0 : Fin (K + 1))]
    · simp [gradQ_zero hF]
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp
  rw [this]; ring

/-- `Rev(q | b_i) + ⟨∇u(q | F, b_i), q⟩ = F⁻(S_i)(1 − S_i) ≤ Myer(F)`. -/
lemma revQb_add_grad_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (ε : ℝ) {K : ℕ}
    {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (i : Fin (K + 1)) :
    RevQb ε q i + ∑ j, gradQ (cdf μ) ε q i j * q j ≤ Myer (cdf μ) := by
  rw [sum_gradQ_mul, sum_ge_eq hq]
  unfold RevQb
  have h := mul_genInv_le_myer μ (1 - psum q i.val) (by linarith [psum_le_one hq i.val])
  rw [sub_sub_cancel] at h
  linarith

end OLOBidRobust



set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open Classical
namespace OLOBidRobust

/-! ### Continuous CDFs -/

lemma cdf_of_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) {x : ℝ}
    (hx : x < 0) : cdf μ x = 0 := by
  rw [cdf_eq_real]
  have : μ (Iic x) = 0 := measure_mono_null (fun v hv => by
      intro hv'; simp only [mem_Iic] at hv; linarith [hv'.1]) (measure_compl_Icc μ hμ)
  simp [Measure.real, this]

lemma F_genInv_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (hac : μ ≪ volume) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    cdf μ (genInv (cdf μ) y) = y := by
  have hF := goodCDF_cdf μ hμ
  refine le_antisymm ?_ (le_F_genInv hF hy.2)
  set c := genInv (cdf μ) y
  have hc := genInv_mem (cdf μ) y
  have hsing : (cdf μ).measure {c} = 0 := by
    rw [measure_cdf]; exact hac (Real.volume_singleton)
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at hsing
  have hll : Function.leftLim (cdf μ) c ≤ y := by
    rw [Monotone.leftLim_eq_sSup (monotone_cdf μ)]
    refine csSup_le (nonempty_Iio.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases lt_or_ge x 0 with h0 | h0
    · rw [cdf_of_neg μ hμ h0]; exact hy.1
    · exact ((lt_genInv_iff hF hy.2 ⟨h0, (le_of_lt hx).trans hc.2⟩).mp hx).le
  linarith

lemma genInv_lt_genInv_iff {F : ℝ → ℝ} (hF : GoodCDF F)
    (hcont : ∀ y ∈ Icc (0 : ℝ) 1, F (genInv F y) = y) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ≤ 1) : genInv F a < genInv F b ↔ a < b := by
  constructor
  · intro h; by_contra h'; exact absurd h (not_lt.mpr (genInv_mono hF (not_lt.mp h') ha.2))
  · intro h
    rw [lt_genInv_iff hF hb (genInv_mem F a), hcont a ha]; exact h

/-! ### The strategy `s_q` -/

lemma sQ_mono (F : ℝ → ℝ) {K : ℕ} (q : Fin (K + 1) → ℝ) : Monotone (sQ F q) := by
  intro v w hvw
  unfold sQ
  exact Finset.sup_mono (fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact lt_of_lt_of_le hi hvw)

lemma measurable_of_monotone_fin {K : ℕ} (f : ℝ → Fin (K + 1)) (hf : Monotone f) :
    Measurable f := by
  refine measurable_to_countable' (fun x => ?_)
  refine Set.OrdConnected.measurableSet ⟨fun a ha b hb c hc => ?_⟩
  simp only [mem_preimage, mem_singleton_iff] at ha hb ⊢
  exact le_antisymm (hb ▸ hf hc.2) (ha ▸ hf hc.1)

lemma measurable_sQ (F : ℝ → ℝ) {K : ℕ} (q : Fin (K + 1) → ℝ) : Measurable (sQ F q) :=
  measurable_of_monotone_fin _ (sQ_mono F q)

lemma sQ_ge_iff {F : ℝ → ℝ} (hF : GoodCDF F) (hcont : ∀ y ∈ Icc (0 : ℝ) 1, F (genInv F y) = y)
    {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (i : Fin (K + 1)) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : i ≤ sQ F q (genInv F u) ↔ psum q i.val < u := by
  by_cases hi : i = 0
  · subst hi; simp only [Fin.val_zero, psum_zero]; exact ⟨fun _ => hu.1, fun _ => Fin.zero_le _⟩
  have hbot : (⊥ : Fin (K + 1)) < i := by
    rw [Fin.bot_eq_zero]; exact Fin.pos_iff_ne_zero.mpr hi
  unfold sQ
  rw [Finset.le_sup_iff hbot]
  constructor
  · rintro ⟨b, hb, hib⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [genInv_lt_genInv_iff hF hcont (psum_mem hq b.val) hu.2.le] at hb
    exact lt_of_le_of_lt (psum_mono hq hib) hb
  · intro h
    refine ⟨i, ?_, le_rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [genInv_lt_genInv_iff hF hcont (psum_mem hq i.val) hu.2.le]

lemma sQ_eq_iff {F : ℝ → ℝ} (hF : GoodCDF F) (hcont : ∀ y ∈ Icc (0 : ℝ) 1, F (genInv F y) = y)
    {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (j : Fin (K + 1)) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    sQ F q (genInv F u) = j ↔ psum q j.val < u ∧ u ≤ psum q (j.val + 1) := by
  constructor
  · intro h
    refine ⟨(sQ_ge_iff hF hcont hq j hu).mp h.ge, ?_⟩
    by_contra h2
    push Not at h2
    by_cases hj : j.val + 1 ≤ K
    · have := (sQ_ge_iff hF hcont hq ⟨j.val + 1, by omega⟩ hu).mpr h2
      rw [h, Fin.le_iff_val_le_val] at this; simp at this
    · have : j.val = K := by omega
      rw [this, psum_top hq] at h2; linarith [hu.2]
  · rintro ⟨h1, h2⟩
    refine le_antisymm ?_ ((sQ_ge_iff hF hcont hq j hu).mpr h1)
    by_contra h3
    push Not at h3
    have := (sQ_ge_iff hF hcont hq _ hu).mp (le_refl (sQ F q (genInv F u)))
    have h4 : psum q (j.val + 1) ≤ psum q (sQ F q (genInv F u)).val :=
      psum_mono hq (by rw [Fin.lt_iff_val_lt_val] at h3; omega)
    linarith

lemma volume_Ioc_inter_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    volume (Ioc a b ∩ Ioo 0 1) = ENNReal.ofReal (b - a) := by
  refine le_antisymm ?_ ?_
  · rw [← Real.volume_Ioc]; exact measure_mono inter_subset_left
  · rw [← Real.volume_Ioo]
    exact measure_mono (fun u hu => ⟨⟨hu.1, hu.2.le⟩, lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩)

lemma qS_sQ (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) (hac : μ ≪ volume)
    {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) : qS μ (sQ (cdf μ) q) = q := by
  have hF := goodCDF_cdf μ hμ
  have hcont : ∀ y ∈ Icc (0 : ℝ) 1, cdf μ (genInv (cdf μ) y) = y := fun y hy =>
    F_genInv_eq μ hμ hac hy
  funext j
  unfold qS
  rw [measure_eq_genInv μ hμ _ (measurableSet_strat _ (measurable_sQ _ q) (fun n => n = j))]
  have : genInv (cdf μ) ⁻¹' {v | sQ (cdf μ) q v = j} ∩ Ioo 0 1 =
      Ioc (psum q j.val) (psum q (j.val + 1)) ∩ Ioo 0 1 := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, mem_Ioc]
    constructor
    · rintro ⟨h, hu⟩; exact ⟨(sQ_eq_iff hF hcont hq j hu).mp h, hu⟩
    · rintro ⟨h, hu⟩; exact ⟨(sQ_eq_iff hF hcont hq j hu).mpr h, hu⟩
  rw [this, volume_Ioc_inter_Ioo (psum_nonneg hq _) (psum_mono hq (Nat.le_succ _))
    (psum_le_one hq _), psum_succ, add_sub_cancel_left, ENNReal.toReal_ofReal (hq.1 j)]

/-- Lemma 2 item 4 at a deterministic competing bid. -/
lemma uSb_sQ (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) (hac : μ ≪ volume)
    {ε : ℝ} (hε : 0 < ε) {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (i : Fin (K + 1)) :
    uSb μ ε (sQ (cdf μ) q) i = uQb (cdf μ) ε q i := by
  have hF := goodCDF_cdf μ hμ
  have hcont : ∀ y ∈ Icc (0 : ℝ) 1, cdf μ (genInv (cdf μ) y) = y := fun y hy =>
    F_genInv_eq μ hμ hac hy
  rw [uSb_eq μ hμ hε _ (measurable_sQ _ q) i, qS_sQ μ hμ hac hq]
  unfold uQb
  congr 1
  have hA : MeasurableSet {v | i ≤ sQ (cdf μ) q v} :=
    measurableSet_strat _ (measurable_sQ _ q) (fun n => i ≤ n)
  rw [integral_eq_genInv μ hμ _ (measurable_id.indicator hA).aestronglyMeasurable]
  have hS := psum_mem hq i.val
  rw [setIntegral_congr_fun measurableSet_Ioo (g := (Ioi (psum q i.val)).indicator (genInv (cdf μ)))
    (fun u hu => ?_)]
  · rw [setIntegral_indicator measurableSet_Ioi]
    have : Ioo (0 : ℝ) 1 ∩ Ioi (psum q i.val) = Ioo (psum q i.val) 1 := by
      ext u; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_le_of_lt hS.1 h1, h2⟩, h1⟩
    rw [this, intervalIntegral.integral_of_le hS.2, integral_Ioc_eq_integral_Ioo]
  · by_cases h : psum q i.val < u
    · rw [Set.indicator_of_mem (show genInv (cdf μ) u ∈ {v | i ≤ sQ (cdf μ) q v} from
        (sQ_ge_iff hF hcont hq i hu).mpr h), Set.indicator_of_mem (show u ∈ Ioi (psum q i.val) from h)]
      rfl
    · rw [Set.indicator_of_notMem (show genInv (cdf μ) u ∉ {v | i ≤ sQ (cdf μ) q v} from
        fun h' => h ((sQ_ge_iff hF hcont hq i hu).mp h')),
        Set.indicator_of_notMem (show u ∉ Ioi (psum q i.val) from h)]

lemma revSb_sQ (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) (hac : μ ≪ volume)
    {ε : ℝ} (hε : 0 < ε) {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (i : Fin (K + 1)) :
    RevSb μ ε (sQ (cdf μ) q) i = RevQb ε q i := by
  rw [revSb_eq_qS μ hε _ (measurable_sQ _ q) i, qS_sQ μ hμ hac hq]

lemma gradQ_abs_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hεK : ε ≤ 1 / K) (F : ℝ → ℝ)
    (q : Fin (K + 1) → ℝ) (i j : Fin (K + 1)) : |gradQ F ε q i j| ≤ 1 := by
  have hK : (K : ℝ) * ε ≤ 1 := by
    rcases Nat.eq_zero_or_pos K with h | h
    · simp [h]
    · have : (0 : ℝ) < K := by exact_mod_cast h
      rw [le_div_iff₀ this] at hεK; linarith
  have hb0 : 0 ≤ bid ε j := by unfold bid; positivity
  have hb1 : bid ε j ≤ 1 := by
    unfold bid
    have : ((j : ℕ) : ℝ) ≤ K := by exact_mod_cast (Nat.lt_succ_iff.mp j.isLt)
    nlinarith
  have hg := genInv_mem F (psum q i.val)
  unfold gradQ
  split_ifs
  · simp
  · rw [abs_le]; constructor <;> linarith [hg.1, hg.2]

/-! ### Averages over the bid sequence -/

lemma eseq_add {K T : ℕ} (mu : (Fin T → Fin (K + 1)) → ℝ) (a b : (Fin T → Fin (K + 1)) → ℝ) :
    Eseq mu (fun hs => a hs + b hs) = Eseq mu a + Eseq mu b := by
  unfold Eseq; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma eseq_mono {K T : ℕ} {mu : (Fin T → Fin (K + 1)) → ℝ}
    (hmu : mu ∈ stdSimplex ℝ (Fin T → Fin (K + 1))) {a b : (Fin T → Fin (K + 1)) → ℝ}
    (h : ∀ hs, a hs ≤ b hs) : Eseq mu a ≤ Eseq mu b :=
  Finset.sum_le_sum (fun hs _ => mul_le_mul_of_nonneg_left (h hs) (hmu.1 hs))

lemma eseq_const {K T : ℕ} {mu : (Fin T → Fin (K + 1)) → ℝ}
    (hmu : mu ∈ stdSimplex ℝ (Fin T → Fin (K + 1))) (c : ℝ) : Eseq mu (fun _ => c) = c := by
  unfold Eseq; rw [← Finset.sum_mul, hmu.2, one_mul]

lemma sum_eseq {K T : ℕ} (mu : (Fin T → Fin (K + 1)) → ℝ)
    (a : Fin T → (Fin T → Fin (K + 1)) → ℝ) :
    ∑ t, Eseq mu (a t) = Eseq mu (fun hs => ∑ t, a t hs) := by
  unfold Eseq; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]

end OLOBidRobust



set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
namespace OLOBidRobust

lemma oloHist_eq {K : ℕ} (ALG : OLOAlg K) (fb : ℕ → (Fin (K + 1) → ℝ) → Fin (K + 1) → ℝ)
    (n : ℕ) : oloHist ALG fb n = List.ofFn (fun i : Fin n => fb i (oloPlay ALG fb i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [oloHist, List.ofFn_succ_last]
    simp only [Fin.coe_castSucc, Fin.val_last]
    congr 1

/-- The OLO regret bound applied to the feedback the algorithm itself generates. -/
lemma olo_regret {K T : ℕ} (ALG : OLOAlg K) {B : ℝ} (hB : HasRegretBound ALG T B)
    (fb : ℕ → (Fin (K + 1) → ℝ) → Fin (K + 1) → ℝ)
    (hfb : ∀ t : Fin T, ∀ j, |fb t (oloPlay ALG fb t) j| ≤ 1)
    (q : Fin (K + 1) → ℝ) (hq : q ∈ stdSimplex ℝ (Fin (K + 1))) :
    ∑ t : Fin T, ∑ j, fb t (oloPlay ALG fb t) j * (q j - oloPlay ALG fb t j) ≤ B := by
  have := hB (fun t => fb t (oloPlay ALG fb t)) hfb q hq
  convert this using 4 with t _ j
  rw [oloPlay, oloHist_eq]

end OLOBidRobust



set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open OLOBidRobust

theorem solution (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε : 0 < ε) (hεK : ε ≤ 1 / K)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) (hac : μ ≪ volume)
    (T : ℕ) (ALG : OLOAlg K) (g : ℕ → ℕ → ℝ) (hg : HasRegretBound ALG T (g T K))
    (mu : (Fin T → Fin (K + 1)) → ℝ) (hmu : mu ∈ stdSimplex ℝ (Fin T → Fin (K + 1))) :
    Regret μ ε mu (alg1Strat (cdf μ) ε ALG) ≤ g T K ∧
      totalRev μ ε mu (alg1Strat (cdf μ) ε ALG) ≤ Myer (cdf μ) * T + g T K := by
  have hF := goodCDF_cdf μ hμ
  set F := cdf μ
  -- the plays and the gradients
  set qt : Fin T → (Fin T → Fin (K + 1)) → Fin (K + 1) → ℝ := fun t hs => alg1Q F ε ALG hs t
  have hqt : ∀ t hs, qt t hs ∈ QSet K := fun t hs => ALG.next_mem _
  have hstrat : ∀ t hs, alg1Strat F ε ALG t hs = sQ F (qt t hs) := fun _ _ => rfl
  -- the OLO regret bound along every bid sequence
  have hreg : ∀ hs : Fin T → Fin (K + 1), ∀ q ∈ QSet K,
      ∑ t, ∑ j, gradQ F ε (qt t hs) (hs t) j * (q j - qt t hs j) ≤ g T K := by
    intro hs q hq
    have hfb : ∀ t : Fin T, ∀ j, |alg1Feedback F ε hs t (oloPlay ALG (alg1Feedback F ε hs) t) j| ≤ 1 :=
      fun t j => gradQ_abs_le hε hεK F _ _ j
    have := olo_regret ALG hg (alg1Feedback F ε hs) hfb q hq
    convert this using 4 with t _ j
    · simp only [alg1Feedback, hsExt, dif_pos t.isLt]
      rfl
    · rfl
  constructor
  · -- regret
    unfold Regret
    have hne : Nonempty {s : Strategy K // Measurable s} := ⟨⟨fun _ => 0, measurable_const⟩⟩
    rw [sub_le_iff_le_add]
    refine ciSup_le (fun s => ?_)
    set q' := qS μ s.1
    have hq' : q' ∈ QSet K := qS_mem μ s.1 s.2
    have hpt : ∀ t hs, uSb μ ε s.1 (hs t) ≤ uSb μ ε (alg1Strat F ε ALG t hs) (hs t) +
        ∑ j, gradQ F ε (qt t hs) (hs t) j * (q' j - qt t hs j) := by
      intro t hs
      rw [hstrat, uSb_sQ μ hμ hac hε (hqt t hs)]
      exact (uSb_le_uQb μ hμ hε s.1 s.2 (hs t)).trans (supergrad hF ε (hqt t hs) hq' (hs t))
    calc ∑ t, Eseq mu (fun hs => uSb μ ε s.1 (hs t))
        ≤ ∑ t, Eseq mu (fun hs => uSb μ ε (alg1Strat F ε ALG t hs) (hs t) +
            ∑ j, gradQ F ε (qt t hs) (hs t) j * (q' j - qt t hs j)) :=
          Finset.sum_le_sum (fun t _ => eseq_mono hmu (fun hs => hpt t hs))
      _ = ∑ t, Eseq mu (fun hs => uSb μ ε (alg1Strat F ε ALG t hs) (hs t)) +
          Eseq mu (fun hs => ∑ t, ∑ j, gradQ F ε (qt t hs) (hs t) j * (q' j - qt t hs j)) := by
          simp_rw [eseq_add]; rw [Finset.sum_add_distrib]; simp only [sum_eseq]
      _ ≤ ∑ t, Eseq mu (fun hs => uSb μ ε (alg1Strat F ε ALG t hs) (hs t)) + g T K := by
          gcongr
          calc _ ≤ Eseq mu (fun _ => g T K) := eseq_mono hmu (fun hs => hreg hs q' hq')
            _ = g T K := eseq_const hmu _
      _ = g T K + ∑ t, Eseq mu (fun hs => uSb μ ε (alg1Strat F ε ALG t hs) (hs t)) := add_comm _ _
  · -- revenue
    unfold totalRev
    have hq0 : (Pi.single 0 1 : Fin (K + 1) → ℝ) ∈ QSet K := by
      refine ⟨fun j => ?_, ?_⟩
      · by_cases h : j = 0 <;> simp [Pi.single_apply, h]
      · simp
    have hpt : ∀ t hs, RevSb μ ε (alg1Strat F ε ALG t hs) (hs t) ≤ Myer F +
        ∑ j, gradQ F ε (qt t hs) (hs t) j * ((Pi.single 0 1 : Fin (K + 1) → ℝ) j - qt t hs j) := by
      intro t hs
      rw [hstrat, revSb_sQ μ hμ hac hε (hqt t hs), sum_gradQ_single hF]
      have := revQb_add_grad_le μ ε (hqt t hs) (hs t)
      linarith
    calc ∑ t, Eseq mu (fun hs => RevSb μ ε (alg1Strat F ε ALG t hs) (hs t))
        ≤ ∑ t, Eseq mu (fun hs => Myer F +
            ∑ j, gradQ F ε (qt t hs) (hs t) j * ((Pi.single 0 1 : Fin (K + 1) → ℝ) j - qt t hs j)) :=
          Finset.sum_le_sum (fun t _ => eseq_mono hmu (fun hs => hpt t hs))
      _ = ∑ _t : Fin T, Myer F + Eseq mu (fun hs => ∑ t, ∑ j, gradQ F ε (qt t hs) (hs t) j *
            ((Pi.single 0 1 : Fin (K + 1) → ℝ) j - qt t hs j)) := by
          simp_rw [eseq_add, eseq_const hmu]; rw [Finset.sum_add_distrib, sum_eseq]
      _ ≤ ∑ _t : Fin T, Myer F + g T K := by
          gcongr
          calc _ ≤ Eseq mu (fun _ => g T K) := eseq_mono hmu (fun hs => hreg hs _ hq0)
            _ = g T K := eseq_const hmu _
      _ = Myer F * T + g T K := by simp [mul_comm]
