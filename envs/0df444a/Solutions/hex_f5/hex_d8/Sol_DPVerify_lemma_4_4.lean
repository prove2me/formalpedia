-- Prove2me | solution 1 for DPVerify.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T03:19:49.714225+00:00
-- url     : https://prove2.me/submissions/6739024b-f9c6-4880-a391-40275978c7e3

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Definitions.hex_61.hex_bc.Def_DPVerify_RandAlg
import Definitions.hex_cd.hex_30.Def_DPVerify_IsOWPGAt
import Definitions.hex_18.hex_6d.Def_DPVerify_IsReplicableAt

set_option maxHeartbeats 600000

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace DPCoupled

noncomputable def U01 : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure U01 := by
  constructor
  rw [U01, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico]
  norm_num

lemma uniform_interval {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    U01 (Ico a b) = ENNReal.ofReal (b - a) := by
  rw [U01, Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr
    (Ico_subset_Ico ha hb), Real.volume_Ico]

noncomputable def cut (w : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, w j

lemma cut_zero (w : ℕ → ℝ) : cut w 0 = 0 := by simp [cut]

lemma cut_succ (w : ℕ → ℝ) (i : ℕ) : cut w (i+1) = cut w i + w i :=
  Finset.sum_range_succ _ _

lemma cut_mono (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) : Monotone (cut w) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) (fun k _ _ => hw k)

lemma cut_cover {n : ℕ} (w : ℕ → ℝ) {u : ℝ} (hu : 0 ≤ u) (ht : u < cut w n) :
    ∃ i : Fin n, u ∈ Ico (cut w i) (cut w (i+1)) := by
  induction n with
  | zero => simp [cut_zero, not_lt_of_ge hu] at ht
  | succ n ih =>
    by_cases h : u < cut w n
    · obtain ⟨i, hi⟩ := ih h
      exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last n, le_of_not_gt h, ht⟩

lemma cut_unique {n : ℕ} (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) {u : ℝ}
    {i j : Fin n} (hi : u ∈ Ico (cut w i) (cut w (i+1)))
    (hj : u ∈ Ico (cut w j) (cut w (j+1))) : i = j := by
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact (not_lt_of_ge ((cut_mono w hw h).trans hj.1) hi.2).elim
  · exact h
  · exact (not_lt_of_ge ((cut_mono w hw h).trans hi.1) hj.2).elim

noncomputable def draw {n : ℕ} (default : Fin n) (w : ℕ → ℝ) (u : ℝ) : Fin n := by
  classical
  exact if h : ∃ i : Fin n, u ∈ Ico (cut w i) (cut w (i+1)) then h.choose else default

lemma draw_eq_on {n : ℕ} (default : Fin n) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    {u : ℝ} {i : Fin n} (hi : u ∈ Ico (cut w i) (cut w (i+1))) : draw default w u = i := by
  have H : ∃ j : Fin n, u ∈ Ico (cut w j) (cut w (j + 1)) := ⟨i, hi⟩
  simp only [draw, dif_pos H]
  exact cut_unique w hw H.choose_spec hi

lemma draw_fiber_inter {n : ℕ} (default : Fin n) (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : cut w n = 1) (i : Fin n) :
    (draw default w ⁻¹' {i}) ∩ Ico 0 1 = Ico (cut w i) (cut w (i+1)) := by
  ext u
  constructor
  · rintro ⟨h, hu⟩
    obtain ⟨j, hj⟩ := cut_cover (n := n) w hu.1 (by simpa only [hs] using hu.2)
    have H := draw_eq_on default w hw hj
    change draw default w u = i at h
    rw [H] at h
    simpa [h] using hj
  · intro hu
    refine ⟨draw_eq_on default w hw hu, ?_⟩
    have hlo := cut_mono w hw (Nat.zero_le i.val)
    have hhi := cut_mono w hw i.isLt
    rw [cut_zero] at hlo
    rw [hs] at hhi
    exact ⟨hlo.trans hu.1, hu.2.trans_le hhi⟩

lemma draw_measure {n : ℕ} (default : Fin n) (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : cut w n = 1) (i : Fin n)
    (hm : MeasurableSet (draw default w ⁻¹' {i})) :
    U01 (draw default w ⁻¹' {i}) = ENNReal.ofReal (w i) := by
  rw [U01, Measure.restrict_apply hm, draw_fiber_inter default w hw hs i, Real.volume_Ico, cut_succ]
  ring_nf

lemma measurable_draw {Z : Type} [MeasurableSpace Z] {n : ℕ} (default : Fin n)
    (w : Z → ℕ → ℝ) (hw : ∀ i, Measurable (fun z => w z i))
    (hpos : ∀ z i, 0 ≤ w z i) :
    Measurable (fun q : Z × ℝ => draw default (w q.1) q.2) := by
  classical
  let bin (i : Fin n) : Set (Z × ℝ) := {q | q.2 ∈ Ico (cut (w q.1) i) (cut (w q.1) (i+1))}
  have mc (j : ℕ) : Measurable (fun q : Z × ℝ => cut (w q.1) j) :=
    Finset.measurable_sum _ fun i _ => (hw i).comp measurable_fst
  have mb (i : Fin n) : MeasurableSet (bin i) :=
    (measurableSet_le (mc i) measurable_snd).inter
      (measurableSet_lt measurable_snd (mc (i+1)))
  apply measurable_to_countable'
  intro i
  have H : (fun q : Z × ℝ => draw default (w q.1) q.2) ⁻¹' {i} =
      bin i ∪ (if default = i then (⋃ j : Fin n, bin j)ᶜ else ∅) := by
    ext q
    change draw default (w q.1) q.2 = i ↔ _
    by_cases h : ∃ j : Fin n, q.2 ∈ Ico (cut (w q.1) j) (cut (w q.1) (j+1))
    · obtain ⟨j, hj⟩ := h
      have hh := draw_eq_on default _ (hpos q.1) hj
      have hu : q ∈ ⋃ j : Fin n, bin j := mem_iUnion.mpr ⟨j, hj⟩
      have hN : q ∉ (if default = i then (⋃ j : Fin n, bin j)ᶜ else ∅) := by
        split
        · exact fun hz => hz hu
        · exact notMem_empty _
      simp only [mem_union, hN, or_false, hh]
      constructor
      · intro e; subst i; exact hj
      · intro e; exact cut_unique _ (hpos q.1) hj e
    · have hnot : q ∉ ⋃ j : Fin n, bin j := by
        intro hu
        obtain ⟨j, hj⟩ := mem_iUnion.mp hu
        exact h ⟨j,hj⟩
      have hi : q ∉ bin i := fun hi => h ⟨i,hi⟩
      have he : draw default (w q.1) q.2 = default := by simp only [draw, dif_neg h]
      rw [he]
      by_cases hd : default = i
      · rw [if_pos hd, mem_union, mem_compl_iff]
        simp only [hd, hi, hnot, not_false_eq_true, or_true]
      · rw [if_neg hd, mem_union]
        simp only [hd, hi, notMem_empty, or_self]
  rw [H]
  apply (mb i).union
  split
  · exact (MeasurableSet.iUnion mb).compl
  · exact MeasurableSet.empty

end DPCoupled

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace DPCoupled

lemma exp_le_linear {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ 1 + 2*x := by
  have H := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (sub_nonneg.mpr h1) h0 (show (1-x)+x=1 by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at H
  have B := mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le h0
  linarith

lemma real_finset_mass {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (s : Finset Y) :
    μ.real (s : Set Y) = ∑ i ∈ s, μ.real {i} := by
  unfold Measure.real
  rw [← sum_measure_singleton, ENNReal.toReal_sum]
  exact fun _ _ => measure_ne_top _ _

lemma real_sum_mass {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] :
    ∑ i : Y, μ.real {i} = 1 := by
  rw [← real_finset_mass, Finset.coe_univ, probReal_univ]

noncomputable def common {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) : ℝ := min (p i) (q i)

noncomputable def residual {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) : ℝ := p i - common p q i

noncomputable def remainder {n : ℕ} (p q : Fin n → ℝ) : ℝ := ∑ i, residual p q i

noncomputable def acceptAnchor {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) : ℝ :=
  common p q i / q i

lemma common_nonneg {n : ℕ} {p q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (i : Fin n) :
    0 ≤ common p q i := le_min (hp i) (hq i)

lemma residual_nonneg {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) : 0 ≤ residual p q i :=
  sub_nonneg.mpr (min_le_left _ _)

lemma remainder_nonneg {n : ℕ} (p q : Fin n → ℝ) : 0 ≤ remainder p q :=
  Finset.sum_nonneg fun i _ => residual_nonneg p q i

lemma accept_bounds {n : ℕ} {p q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (i : Fin n) :
    0 ≤ acceptAnchor p q i ∧ acceptAnchor p q i ≤ 1 := by
  refine ⟨div_nonneg (common_nonneg hp hq i) (hq i), ?_⟩
  rcases (hq i).eq_or_lt with h | h
  · simp [acceptAnchor, ← h]
  · exact (div_le_iff₀ h).mpr (by rw [one_mul]; exact min_le_right _ _)

lemma weighted_accept {n : ℕ} {p q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (i : Fin n) :
    q i * acceptAnchor p q i = common p q i := by
  rcases (hq i).eq_or_lt with h | h
  · simp [acceptAnchor, common, ← h, min_eq_right (hp i)]
  · unfold acceptAnchor
    field_simp [h.ne']
    <;> ring

lemma weighted_failure {n : ℕ} {p q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hps : ∑ i, p i = 1) (hqs : ∑ i, q i = 1) :
    (∑ i, q i * (1-acceptAnchor p q i)) = remainder p q := by
  simp only [mul_sub, mul_one, weighted_accept hp hq, Finset.sum_sub_distrib,
    remainder, residual, hps, hqs]

noncomputable def weights {n : ℕ} (d : Fin n) (p q : Fin n → ℝ) (j : ℕ) : ℝ :=
  if hj : j < n then
    if remainder p q = 0 then if (⟨j,hj⟩ : Fin n) = d then 1 else 0
    else residual p q ⟨j,hj⟩ / remainder p q
  else 0

lemma weights_nonneg {n : ℕ} (d : Fin n) (p q : Fin n → ℝ) (j : ℕ) :
    0 ≤ weights d p q j := by
  unfold weights
  split
  · split
    · split <;> norm_num
    · exact div_nonneg (residual_nonneg _ _ _) (remainder_nonneg _ _)
  · rfl

lemma weight_sum {n : ℕ} (d : Fin n) (p q : Fin n → ℝ) :
    cut (weights d p q) n = 1 := by
  classical
  unfold cut
  rw [← Fin.sum_univ_eq_sum_range]
  by_cases h : remainder p q = 0
  · simp [weights, h]
  · simp only [weights, Fin.isLt, dif_pos, h, if_false, ← Finset.sum_div]
    exact div_self h

lemma weighted_residual {n : ℕ} (d j : Fin n) (p q : Fin n → ℝ) :
    remainder p q * weights d p q j = residual p q j := by
  by_cases h : remainder p q = 0
  · have hi : residual p q j ≤ remainder p q := Finset.single_le_sum
      (fun i _ => residual_nonneg p q i) (Finset.mem_univ _)
    rw [h] at hi ⊢
    simpa using (le_antisymm hi (residual_nonneg p q j)).symm
  · simp only [weights, Fin.isLt, dif_pos, h, if_false, Fin.eta]
    field_simp [h]
    <;> ring

lemma owpg_residual_bound {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (ε d : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h : ∀ I : Finset (Fin n), ∑ i ∈ I, p i ≤ Real.exp ε * (∑ i ∈ I, q i) + d) :
    remainder p q ≤ 2*ε + d := by
  classical
  let I := Finset.univ.filter fun i => q i ≤ p i
  have r : remainder p q = (∑ i ∈ I, p i) - ∑ i ∈ I, q i := by
    unfold remainder residual common
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : q i ≤ p i
    · simp [I, h, min_eq_right h]
    · simp [I, h, min_eq_left (le_of_not_ge h)]
  have qI : (∑ i ∈ I, q i) ≤ 1 := by
    rw [← hq1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hq i)
  have qI₀ : 0 ≤ ∑ i ∈ I, q i := Finset.sum_nonneg (fun i _ => hq i)
  have he := mul_le_mul_of_nonneg_right (exp_le_linear hε0 hε1) qI₀
  have hqII := mul_le_mul_of_nonneg_left qI (show 0 ≤ 2*ε by positivity)
  rw [r]
  nlinarith only [h I, he, hqII]

end DPCoupled

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace DPCoupled


abbrev Coins (n : ℕ) := (Fin n × ℝ) × ℝ
noncomputable def coinLaw {n : ℕ} (σ : Measure (Fin n)) : Measure (Coins n) :=
  (σ.prod U01).prod U01

instance {n : ℕ} (σ : Measure (Fin n)) [IsProbabilityMeasure σ] :
    IsProbabilityMeasure (coinLaw σ) := by unfold coinLaw; infer_instance

noncomputable def out {n : ℕ} (d : Fin n) (p q : Fin n → ℝ) (r : Coins n) : Fin n := by
  classical
  exact if r.1.2 ∈ Ico 0 (acceptAnchor p q r.1.1) then r.1.1
    else draw d (weights d p q) r.2

def failSet {n : ℕ} (p q : Fin n → ℝ) : Set (Fin n × ℝ) :=
  {z | z.2 ∉ Ico 0 (acceptAnchor p q z.1)}

lemma measurable_anchor {Z : Type} [MeasurableSpace Z] {n : ℕ} (p : Z → Fin n → ℝ)
    (q : Fin n → ℝ) (hp : ∀ i, Measurable (fun z => p z i)) :
    Measurable (fun x : Z × (Fin n × ℝ) => acceptAnchor (p x.1) q x.2.1) := by
  have H (i : Fin n) : Measurable (fun x : Z => acceptAnchor (p x) q i) := by
    exact ((hp i).min measurable_const).div_const _
  have K : Measurable (Function.uncurry (fun x : Z => fun i : Fin n => acceptAnchor (p x) q i)) :=
    measurable_from_prod_countable_left H
  exact K.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

lemma measurable_fail {Z : Type} [MeasurableSpace Z] {n : ℕ} (p : Z → Fin n → ℝ)
    (q : Fin n → ℝ) (hp : ∀ i, Measurable (fun z => p z i)) :
    MeasurableSet {z : Z × (Fin n × ℝ) | z.2 ∈ failSet (p z.1) q} :=
  ((measurableSet_le measurable_const (measurable_snd.comp measurable_snd)).inter
    (measurableSet_lt (measurable_snd.comp measurable_snd) (measurable_anchor p q hp))).compl

lemma measurable_weights {Z : Type} [MeasurableSpace Z] {n : ℕ} (d : Fin n)
    (p : Z → Fin n → ℝ) (q : Fin n → ℝ) (hp : ∀ i, Measurable (fun z => p z i)) (j : ℕ) :
    Measurable (fun z => weights d (p z) q j) := by
  classical
  have hres (i : Fin n) : Measurable (fun z => residual (p z) q i) :=
    (hp i).sub ((hp i).min measurable_const)
  have hrem : Measurable (fun z => remainder (p z) q) :=
    Finset.measurable_sum _ fun i _ => hres i
  by_cases hj : j < n
  · simp only [weights, dif_pos hj]
    exact Measurable.ite (hrem (measurableSet_singleton 0)) measurable_const
      ((hres ⟨j,hj⟩).div hrem)
  · simp only [weights, dif_neg hj]
    exact measurable_const

lemma failSet_measurable {n : ℕ} (p q : Fin n → ℝ) : MeasurableSet (failSet p q) := by
  have h := measurable_fail (fun _ : Unit => p) q (fun _ => measurable_const)
  exact ((measurable_const (a := ())).prodMk measurable_id) h

lemma fail_mass {n : ℕ} (σ : Measure (Fin n)) [IsProbabilityMeasure σ]
    (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (σ.prod U01).real (failSet p (fun i => σ.real {i})) =
      remainder p (fun i => σ.real {i}) := by
  let q : Fin n → ℝ := fun i => σ.real {i}
  have hq (i : Fin n) : 0 ≤ q i := measureReal_nonneg
  have hqs : ∑ i, q i = 1 := real_sum_mass σ
  have m := failSet_measurable p q
  change (σ.prod U01).real (failSet p q) = _
  unfold Measure.real
  rw [Measure.prod_apply m, lintegral_fintype, ENNReal.toReal_sum]
  · change (∑ i, (U01 (Prod.mk i ⁻¹' (failSet p q)) * σ {i}).toReal) = remainder p q
    rw [← weighted_failure hp hq hs hqs]
    apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.toReal_mul, mul_comm]
    have eq : Prod.mk i ⁻¹' (failSet p q) = (Ico 0 (acceptAnchor p q i))ᶜ := rfl
    rw [eq]
    change q i * U01.real (Ico 0 (acceptAnchor p q i))ᶜ = _
    rw [measureReal_compl measurableSet_Ico, probReal_univ]
    congr 2
    have I := accept_bounds hp hq i
    unfold Measure.real
    rw [uniform_interval le_rfl I.2, sub_zero, ENNReal.toReal_ofReal I.1]
  · intro i _
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

lemma coupled_law_fiber {n : ℕ} (d : Fin n) (σ : Measure (Fin n)) [IsProbabilityMeasure σ]
    (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (j : Fin n) :
    (coinLaw σ).real (out d p (fun i => σ.real {i}) ⁻¹' {j}) = p j := by
  let q : Fin n → ℝ := fun i => σ.real {i}
  have hq (i : Fin n) : 0 ≤ q i := measureReal_nonneg
  let U := Ico 0 (acceptAnchor p q j)
  let L : Set (Coins n) := ({j} ×ˢ U) ×ˢ univ
  let bin : Set ℝ := draw d (weights d p q) ⁻¹' {j}
  let R : Set (Coins n) := failSet p q ×ˢ bin
  have hb : MeasurableSet bin := by
    have H := measurable_draw d (fun _ : Unit => weights d p q) (fun _ => measurable_const)
      (fun _ i => weights_nonneg d p q i)
    exact ((H.comp ((measurable_const (a := ())).prodMk measurable_id)) (measurableSet_singleton j))
  have mr : MeasurableSet R := (failSet_measurable _ _).prod hb
  have eq : out d p q ⁻¹' {j} = L ∪ R := by
    ext z
    by_cases h : z.1.2 ∈ Ico 0 (acceptAnchor p q z.1.1)
    · have hnot : z ∉ R := fun he => he.1 h
      rw [mem_union, or_iff_left hnot]
      change out d p q z = j ↔ z ∈ L
      rw [out, if_pos h]
      constructor
      · intro he
        exact ⟨⟨he, by simpa only [U, he] using h⟩, mem_univ _⟩
      · exact fun hz => hz.1.1
    · have hnot : z ∉ L := by
        intro he
        have h1 : z.1.1 = j := he.1.1
        exact h (by simpa only [h1] using he.1.2)
      rw [mem_union, or_iff_right hnot]
      change out d p q z = j ↔ z ∈ R
      rw [out, if_neg h]
      exact ⟨fun he => ⟨h,he⟩, fun he => he.2⟩
  have dis : Disjoint L R := by
    apply Set.disjoint_left.mpr
    intro z zl zr
    have h1 : z.1.1 = j := zl.1.1
    exact zr.1 (by simpa only [h1] using zl.1.2)
  change (coinLaw σ).real (out d p q ⁻¹' {j}) = _
  rw [eq, measureReal_union₀ mr.nullMeasurableSet dis.aedisjoint]
  change ((σ.prod U01).prod U01).real L + ((σ.prod U01).prod U01).real R = _
  unfold L R
  rw [measureReal_prod_prod, probReal_univ, mul_one, measureReal_prod_prod,
    measureReal_prod_prod, fail_mass σ p hp hs]
  have hh : U01.real U = acceptAnchor p q j := by
    unfold Measure.real U
    rw [uniform_interval le_rfl (accept_bounds hp hq j).2, sub_zero,
      ENNReal.toReal_ofReal (accept_bounds hp hq j).1]
  have hi : U01.real bin = weights d p q j := by
    unfold Measure.real bin
    rw [draw_measure d _ (weights_nonneg d p q) (weight_sum d p q) j hb,
      ENNReal.toReal_ofReal (weights_nonneg d p q _)]
  rw [hh, hi, show σ.real {j} = q j from rfl, weighted_accept hp hq, weighted_residual]
  unfold residual
  ring

end DPCoupled

open MeasureTheory Set
open scoped ENNReal

namespace DPCoupled

lemma fail_lift_meas {Z : Type} [MeasurableSpace Z] {n : ℕ} (p : Z → Fin n → ℝ)
    (q : Fin n → ℝ) (hp : ∀ i, Measurable (fun z => p z i)) :
    MeasurableSet {z : Z × Coins n | z.2.1 ∈ failSet (p z.1) q} :=
  (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) (measurable_fail p q hp)

lemma fail_average_bound {Z : Type} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure Z) [IsProbabilityMeasure μ] (σ : Measure (Fin n)) [IsProbabilityMeasure σ]
    (p : Z → Fin n → ℝ) (hp : ∀ z i, 0 ≤ p z i) (hs : ∀ z, ∑ i, p z i = 1)
    (hm : ∀ i, Measurable (fun z => p z i)) (G : Set Z) (hG : MeasurableSet G)
    (β a : ℝ) (ha : 0 ≤ a) (hβ : 0 ≤ β) (hb : ENNReal.ofReal (1-β) ≤ μ G)
    (hg : ∀ z ∈ G, remainder (p z) (fun i => σ.real {i}) ≤ a) :
    (μ.prod (coinLaw σ)) {z | z.2.1 ∈ failSet (p z.1) (fun i => σ.real {i})} ≤
      ENNReal.ofReal (β+a) := by
  let q : Fin n → ℝ := fun i => σ.real {i}
  have mb : MeasurableSet {z : Z × Coins n | z.2.1 ∈ failSet (p z.1) q} :=
    fail_lift_meas p q hm
  let E : Set (Z × Coins n) := {z | z.2.1 ∈ failSet (p z.1) q}
  have good (z : Z) (hz : z ∈ G) :
      coinLaw σ (Prod.mk z ⁻¹' E) ≤ ENNReal.ofReal a := by
    have eq : Prod.mk z ⁻¹' E = failSet (p z) q ×ˢ univ := by ext r; simp [E]
    rw [eq, coinLaw, Measure.prod_prod, measure_univ, mul_one]
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal ha]
    exact (fail_mass σ (p z) (hp z) (hs z)).trans_le (hg z hz)
  have hc : μ Gᶜ ≤ ENNReal.ofReal β := by
    have hb' := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ G)).mp hb
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hβ]
    change μ.real Gᶜ ≤ β
    rw [measureReal_compl hG, probReal_univ]
    change 1-β ≤ μ.real G at hb'
    linarith
  change (μ.prod (coinLaw σ)) E ≤ _
  rw [Measure.prod_apply mb]
  have fstM : Measurable (Gᶜ.indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hG.compl
  calc
    _ ≤ ∫⁻ z, Gᶜ.indicator (fun _ => (1 : ℝ≥0∞)) z + ENNReal.ofReal a ∂μ := by
      apply lintegral_mono
      intro z
      change coinLaw σ (Prod.mk z ⁻¹' E) ≤ Gᶜ.indicator (fun _ => (1 : ℝ≥0∞)) z + ENNReal.ofReal a
      by_cases hz : z ∈ G
      · rw [indicator_of_notMem (show z ∉ Gᶜ from not_not_intro hz), zero_add]
        exact good z hz
      · rw [indicator_of_mem (show z ∈ Gᶜ from hz)]
        exact prob_le_one.trans (le_self_add)
    _ = μ Gᶜ + ENNReal.ofReal a := by
      rw [lintegral_add_left fstM, lintegral_indicator_const hG.compl, one_mul, lintegral_const,
        measure_univ, mul_one]
    _ ≤ _ := by
      rw [ENNReal.ofReal_add hβ ha]
      exact add_le_add_left hc _

lemma disagreement_bound {Z : Type} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure Z) [IsProbabilityMeasure μ] (σ : Measure (Fin n)) [IsProbabilityMeasure σ]
    (d : Fin n) (p : Z → Fin n → ℝ) (hm : ∀ i, Measurable (fun z => p z i))
    (pmax : ℝ) (hb : (μ.prod (coinLaw σ))
        {z | z.2.1 ∈ failSet (p z.1) (fun i => σ.real {i})} ≤ ENNReal.ofReal pmax)
    (hmax : 0 ≤ pmax) :
    (μ.prod (μ.prod (coinLaw σ)))
        {z | out d (p z.1) (fun i => σ.real {i}) z.2.2 ≠
             out d (p z.2.1) (fun i => σ.real {i}) z.2.2} ≤
      ENNReal.ofReal (2*pmax) := by
  let q : Fin n → ℝ := fun i => σ.real {i}
  let ν := coinLaw σ
  let E : Set (Z × Coins n) := {z | z.2.1 ∈ failSet (p z.1) q}
  let L : Set (Z × (Z × Coins n)) := {z | (z.1,z.2.2) ∈ E}
  let R : Set (Z × (Z × Coins n)) := Prod.snd ⁻¹' E
  have eb : MeasurableSet E := fail_lift_meas p q hm
  have hL : MeasurableSet L :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) eb
  have oneF : (μ.prod (μ.prod ν)) L = (μ.prod ν) E := by
    rw [Measure.prod_apply hL, Measure.prod_apply eb]
    apply lintegral_congr
    intro z
    have eq : Prod.mk z ⁻¹' L = univ ×ˢ (Prod.mk z ⁻¹' E) := by
      ext w
      simp [L]
    rw [eq, Measure.prod_prod, measure_univ, one_mul]
  have twoF : (μ.prod (μ.prod ν)) R = (μ.prod ν) E :=
    (measurePreserving_snd (μ := μ) (ν := μ.prod ν)).measure_preimage eb.nullMeasurableSet
  have sub : {z : Z × (Z × Coins n) | out d (p z.1) q z.2.2 ≠ out d (p z.2.1) q z.2.2} ⊆ L ∪ R := by
    intro z hz
    by_contra! h
    have h₁ : z ∉ L := fun h₁ => h (Or.inl h₁)
    have h₂ : z ∉ R := fun h₂ => h (Or.inr h₂)
    have a₁ : z.2.2.1.2 ∈ Ico 0 (acceptAnchor (p z.1) q z.2.2.1.1) := by
      simpa only [L, E, failSet, mem_setOf_eq, not_not] using h₁
    have a₂ : z.2.2.1.2 ∈ Ico 0 (acceptAnchor (p z.2.1) q z.2.2.1.1) := by
      simpa only [R, E, failSet, mem_preimage, mem_setOf_eq, not_not] using h₂
    exact hz (by
      classical
      simp only [out, if_pos a₁, if_pos a₂])
  change (μ.prod (μ.prod ν)) _ ≤ _
  calc
    _ ≤ (μ.prod (μ.prod ν)) (L ∪ R) := measure_mono sub
    _ ≤ (μ.prod (μ.prod ν)) L + (μ.prod (μ.prod ν)) R := measure_union_le _ _
    _ ≤ ENNReal.ofReal pmax + ENNReal.ofReal pmax := by
      rw [oneF,twoF]
      exact add_le_add hb hb
    _ = ENNReal.ofReal (2*pmax) := by rw [← ENNReal.ofReal_add hmax hmax]; ring_nf

end DPCoupled

open MeasureTheory Set
open scoped ENNReal
namespace DPCoupled

attribute [local irreducible] weights residual remainder

lemma measurable_out {Z : Type} [MeasurableSpace Z] {n : ℕ} (d : Fin n)
    (p : Z → Fin n → ℝ) (q : Fin n → ℝ) (hp : ∀ i, Measurable (fun z => p z i)) :
    Measurable (fun x : Z × Coins n => out d (p x.1) q x.2) := by
  classical
  let G : Set (Z × Coins n) := {x | x.2.1.2 ∈ Ico 0 (acceptAnchor (p x.1) q x.2.1.1)}
  let f : Z × Coins n → Fin n := fun x => x.2.1.1
  let g : Z × Coins n → Fin n := fun x => draw d (weights d (p x.1) q) x.2.2
  have ma : Measurable (fun x : Z × Coins n => x.2.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_snd)
  have mb : Measurable (fun x : Z × Coins n => acceptAnchor (p x.1) q x.2.1.1) :=
    (measurable_anchor p q hp).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hg : MeasurableSet G :=
    (measurableSet_le measurable_const ma).inter (measurableSet_lt ma mb)
  have mf : Measurable f := measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hr : Measurable (fun z : Z × ℝ => draw d (weights d (p z.1) q) z.2) :=
    measurable_draw (Z := Z) d (fun z j => weights d (p z) q j)
      (fun j => measurable_weights d p q hp j)
      (fun z j => weights_nonneg d (p z) q j)
  have hmap : Measurable (fun x : Z × Coins n => (x.1,x.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have mg : Measurable g := hr.comp hmap
  apply measurable_to_countable'
  intro j
  have eq : (fun x : Z × Coins n => out d (p x.1) q x.2) ⁻¹' {j} =
      (G ∩ (f ⁻¹' {j})) ∪ (Gᶜ ∩ (g ⁻¹' {j})) := by
    ext x
    by_cases h : x ∈ G
    · have h' : x.2.1.2 ∈ Ico 0 (acceptAnchor (p x.1) q x.2.1.1) := h
      simp only [mem_preimage, mem_singleton_iff, out, if_pos h', mem_union, mem_inter_iff,
        h, mem_compl_iff, not_true, true_and, false_and, or_false, f]
    · have h' : x.2.1.2 ∉ Ico 0 (acceptAnchor (p x.1) q x.2.1.1) := h
      simp only [mem_preimage, mem_singleton_iff, out, if_neg h', mem_union, mem_inter_iff,
        h, mem_compl_iff, not_false_eq_true, true_and, false_and, false_or, g]
  rw [eq]
  exact (hg.inter (mf (measurableSet_singleton j))).union
    (hg.compl.inter (mg (measurableSet_singleton j)))


end DPCoupled

open MeasureTheory Set DPVerify DPCoupled
open scoped ENNReal BigOperators

attribute [local irreducible] DPCoupled.out DPCoupled.weights DPCoupled.residual DPCoupled.remainder DPCoupled.cut DPCoupled.draw

private lemma law_has_prob {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {m : ℕ} (A : RandAlg X Y m) (S : Fin m → X) : IsProbabilityMeasure (A.law S) := by
  have H : Measurable (A.run S) :=
    A.measurable_run.comp (measurable_const.prodMk measurable_id)
  exact Measure.isProbabilityMeasure_map H.aemeasurable

private lemma massMeas {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {m : ℕ} (A : RandAlg X Y m) (U : Set Y) (hU : MeasurableSet U) :
    Measurable (fun S => (A.law S).real U) := by
  have he : (fun S => A.law S U) =
      fun S => A.P (Prod.mk S ⁻¹' (Function.uncurry A.run ⁻¹' U)) := by
    funext S
    unfold RandAlg.law
    exact Measure.map_apply (A.measurable_run.comp (measurable_const.prodMk measurable_id)) hU
  change Measurable (fun S => (A.law S U).toReal)
  have h : Measurable (fun S => A.law S U) := he.symm ▸ measurable_measure_prodMk_left (A.measurable_run hU)
  exact ENNReal.measurable_toReal.comp h

private lemma anchorFail_owpg {X Y : Type} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] {m : ℕ} (A : RandAlg X Y m) (S : Fin m → X)
    (Sim : Measure Y) [IsProbabilityMeasure Sim] (ρ δ : ℝ)
    (he0 : 0 ≤ ρ) (he1 : ρ ≤ 1) (hd : 0 ≤ δ)
    (good : ∀ O, MeasurableSet O →
      A.law S O ≤ ENNReal.ofReal (Real.exp ρ) * Sim O + ENNReal.ofReal δ) :
    let e := Fintype.equivFin Y
    let p : Fin (Fintype.card Y) → ℝ := fun i => (A.law S).real {e.symm i}
    let σ := Sim.map e
    let q : Fin (Fintype.card Y) → ℝ := fun i => σ.real {i}
    remainder p q ≤ 2*ρ + δ := by
  classical
  intro e p σ q
  have me : Measurable e := Measurable.of_discrete
  let τ : Measure (Fin (Fintype.card Y)) := (A.law S).map e
  haveI : IsProbabilityMeasure (A.law S) := law_has_prob A S
  haveI : IsProbabilityMeasure τ := Measure.isProbabilityMeasure_map me.aemeasurable
  haveI : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map me.aemeasurable
  have ie (i : Fin (Fintype.card Y)) : e ⁻¹' {i} = {e.symm i} := by
    ext y
    exact e.apply_eq_iff_eq_symm_apply
  have te (i : Fin (Fintype.card Y)) : τ.real {i} = p i := by
    unfold Measure.real τ
    rw [Measure.map_apply me (measurableSet_singleton i), ie]
    rfl
  have hqs : ∑ i, q i = 1 := real_sum_mass σ
  apply owpg_residual_bound (p := p) (q := q) (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg)
    hqs ρ δ he0 he1
  intro I
  change (∑ i ∈ I, p i) ≤ Real.exp ρ * (∑ i ∈ I, σ.real {i}) + δ
  simp_rw [← te]
  rw [← real_finset_mass, ← real_finset_mass]
  have mi : MeasurableSet (I : Set (Fin (Fintype.card Y))) := MeasurableSet.of_discrete
  have H := good (e ⁻¹' I) (me mi)
  have he : ENNReal.ofReal (Real.exp ρ) * Sim (e ⁻¹' I) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hfin : ENNReal.ofReal (Real.exp ρ) * Sim (e ⁻¹' I) + ENNReal.ofReal δ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨he, ENNReal.ofReal_ne_top⟩
  have hreal := ENNReal.toReal_mono hfin H
  unfold Measure.real τ σ
  rw [Measure.map_apply me mi, Measure.map_apply me mi]
  rwa [ENNReal.toReal_add he ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos ρ).le, ENNReal.toReal_ofReal hd] at hreal

private noncomputable def anchored {X Y : Type} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] {m : ℕ} (A : RandAlg X Y m) (Sim : Measure Y)
    [IsProbabilityMeasure Sim] (d : Fin (Fintype.card Y)) : RandAlg X Y m := by
  let e := Fintype.equivFin Y
  let p (S : Fin m → X) (i : Fin (Fintype.card Y)) := (A.law S).real {e.symm i}
  let σ := Sim.map e
  let q : Fin (Fintype.card Y) → ℝ := fun i => σ.real {i}
  have me : Measurable e := Measurable.of_discrete
  have ms : Measurable e.symm := Measurable.of_discrete
  haveI : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map me.aemeasurable
  have hp (i : Fin (Fintype.card Y)) : Measurable (fun z => p z i) :=
    massMeas A _ (measurableSet_singleton _)
  exact {
    Ω := Coins (Fintype.card Y),
    P := coinLaw σ,
    run := fun S r => e.symm (out d (p S) q r),
    measurable_run := ms.comp (measurable_out d p q hp)
  }

private lemma anchor_same_law {X Y : Type} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] {m : ℕ} (A : RandAlg X Y m) (Sim : Measure Y)
    [IsProbabilityMeasure Sim] (d : Fin (Fintype.card Y)) :
    ∀ S, (anchored A Sim d).law S = A.law S := by
  classical
  let e := Fintype.equivFin Y
  let p (S : Fin m → X) (i : Fin (Fintype.card Y)) := (A.law S).real {e.symm i}
  let σ := Sim.map e
  let q : Fin (Fintype.card Y) → ℝ := fun i => σ.real {i}
  have me : Measurable e := Measurable.of_discrete
  haveI : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map me.aemeasurable
  let B := anchored A Sim d
  intro S
  haveI : IsProbabilityMeasure (A.law S) := law_has_prob A S
  haveI : IsProbabilityMeasure (B.law S) := law_has_prob B S
  apply (ext_iff_measureReal_singleton).mpr
  intro y
  have hb : Measurable (B.run S) := B.measurable_run.comp (measurable_const.prodMk measurable_id)
  have hc : B.run S ⁻¹' {y} = out d (p S) q ⁻¹' {e y} := by
    ext r
    change e.symm (out d (p S) q r) = y ↔ out d (p S) q r = e y
    exact e.symm_apply_eq
  have hps : ∑ i, p S i = 1 := by
    unfold p
    rw [e.symm.sum_comp (fun t => (A.law S).real {t}), real_sum_mass]
  change (B.law S {y}).toReal = _
  rw [RandAlg.law, Measure.map_apply hb (measurableSet_singleton y), hc]
  change (coinLaw σ).real (_ ⁻¹' {e y}) = _
  rw [coupled_law_fiber d σ (p S) (fun _ => measureReal_nonneg) hps (e y)]
  simp [p]

private lemma anchored_rep {X Y : Type} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] {m : ℕ} (A : RandAlg X Y m) (D : ProbabilityMeasure X)
    (Sim : Measure Y) [IsProbabilityMeasure Sim] (d : Fin (Fintype.card Y))
    (G : Set (Fin m → X)) (hG : MeasurableSet G) (β ε δ : ℝ)
    (hβ : 0 ≤ β) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ)
    (hb : ENNReal.ofReal (1-β) ≤ (Measure.pi fun _ : Fin m => (D : Measure X)) G)
    (good : ∀ S ∈ G, ∀ O, MeasurableSet O →
      A.law S O ≤ ENNReal.ofReal (Real.exp ε) * Sim O + ENNReal.ofReal δ) :
    IsReplicableAt (anchored A Sim d) D (2*(β+2*ε+δ)) := by
  classical
  let e := Fintype.equivFin Y
  let p (S : Fin m → X) (i : Fin (Fintype.card Y)) := (A.law S).real {e.symm i}
  let σ := Sim.map e
  let q : Fin (Fintype.card Y) → ℝ := fun i => σ.real {i}
  let μ : Measure (Fin m → X) := Measure.pi fun _ => (D : Measure X)
  let η := μ.prod (μ.prod (coinLaw σ))
  have me : Measurable e := Measurable.of_discrete
  haveI : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map me.aemeasurable
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  haveI : IsProbabilityMeasure η := by unfold η; infer_instance
  have hpm (i : Fin (Fintype.card Y)) : Measurable (fun z => p z i) :=
    massMeas A _ (measurableSet_singleton _)
  have hp (S : Fin m → X) (i : Fin (Fintype.card Y)) : 0 ≤ p S i := measureReal_nonneg
  have hps (S : Fin m → X) : ∑ i, p S i = 1 := by
    haveI : IsProbabilityMeasure (A.law S) := law_has_prob A S
    unfold p
    rw [e.symm.sum_comp (fun t => (A.law S).real {t}), real_sum_mass]
  have h₁ : ∀ S ∈ G, remainder (p S) q ≤ 2*ε + δ := by
    intro S hS
    exact anchorFail_owpg A S Sim ε δ hε0 hε1 hδ (good S hS)
  have hsum : 0 ≤ 2*ε+δ := by positivity
  have htotal : 0 ≤ β + (2*ε+δ) := by positivity
  have hb₁ := fail_average_bound μ σ p hp hps hpm G hG β (2*ε+δ)
    hsum hβ hb h₁
  have hb₂ := disagreement_bound μ σ d p hpm (β+(2*ε+δ)) hb₁ htotal
  let E : Set ((Fin m → X) × ((Fin m → X) × Coins (Fintype.card Y))) :=
    {z | out d (p z.1) q z.2.2 = out d (p z.2.1) q z.2.2}
  have hodd : Measurable (fun x : (Fin m → X) × Coins (Fintype.card Y) => out d (p x.1) q x.2) :=
    measurable_out (Z := Fin m → X) d p q hpm
  have mE : MeasurableSet E := measurableSet_eq_fun
    (hodd.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    (hodd.comp measurable_snd)
  have hb₃ : η Eᶜ ≤ ENNReal.ofReal (2*(β+2*ε+δ)) := by
    rw [show 2*(β+2*ε+δ) = 2*(β+(2*ε+δ)) by ring]
    exact hb₂
  have hfin : 0 ≤ 2*(β+2*ε+δ) := by positivity
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb₃
  rw [ENNReal.toReal_ofReal hfin] at hr
  change η.real Eᶜ ≤ _ at hr
  rw [measureReal_compl mE, probReal_univ] at hr
  change ENNReal.ofReal (1-2*(β+2*ε+δ)) ≤
    η {z | e.symm (out d (p z.1) q z.2.2) = e.symm (out d (p z.2.1) q z.2.2)}
  simp only [e.symm.injective.eq_iff]
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  change 1-2*(β+2*ε+δ) ≤ η.real E
  linarith

theorem solution (X Y : Type) [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] (m : ℕ) (β ε δ : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (A : RandAlg X Y m) (D : ProbabilityMeasure X)
    (h : IsOWPGAt A D β ε δ) :
    ∃ A' : RandAlg X Y m, (∀ S, A'.law S = A.law S) ∧
      IsReplicableAt A' D (4 * (β + 2 * ε + δ)) := by
  classical
  obtain ⟨Sim, simProb, G, hG, hb, good⟩ := h
  letI : IsProbabilityMeasure Sim := simProb
  have hY : Nonempty Y := by
    by_contra hn
    letI : IsEmpty Y := not_nonempty_iff.mp hn
    have hh : Sim univ = 1 := measure_univ
    have he : (univ : Set Y) = ∅ := by ext y; exact isEmptyElim y
    rw [he, measure_empty] at hh
    exact zero_ne_one hh
  let d := Fintype.equivFin Y (Classical.choice hY)
  refine ⟨anchored A Sim d, anchor_same_law A Sim d, ?_⟩
  have r := anchored_rep A D Sim d G hG β ε δ hβ0.le hε0.le hε1.le hδ0.le hb good
  unfold IsReplicableAt at r ⊢
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans r

#print axioms solution
