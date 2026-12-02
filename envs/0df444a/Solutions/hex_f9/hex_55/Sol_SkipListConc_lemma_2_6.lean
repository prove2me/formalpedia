-- Prove2me | solution 1 for SkipListConc.lemma_2_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:48:49.14438+00:00
-- url     : https://prove2.me/submissions/e9cd70f4-3b11-4954-84f4-4cc80d9a08d3

import Mathlib
import Definitions.hex_b1.hex_c8.Def_SennottDP_ResidualLife_Distributions
import Definitions.hex_73.hex_d5.Def_SkipListConc_IsPromotionNoise
import Definitions.hex_9e.hex_3a.Def_SkipListConc_hitTime

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.L26
open SkipListConc

section Det
variable {p : ℝ} {K : ℕ} {α Ω : Type*} {ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ} {x : α}

lemma morris_succ (j : ℕ) (hj : 1 ≤ j) (ω : Ω) :
    morris p ξ x (j + 1) ω = if (ξ (x, j + 1) ω).1 ≤ p ^ morris p ξ x j ω
      then morris p ξ x j ω + 1 else morris p ξ x j ω := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rfl

lemma one_le_morris (ω : Ω) : ∀ j, 1 ≤ morris p ξ x j ω := by
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact le_rfl
    · rw [morris_succ j hj]; split_ifs <;> omega

lemma morris_le_succ (ω : Ω) (j : ℕ) : morris p ξ x j ω ≤ morris p ξ x (j + 1) ω := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact le_rfl
  · rw [morris_succ j hj]; split_ifs <;> omega

lemma morris_succ_le (ω : Ω) (j : ℕ) : morris p ξ x (j + 1) ω ≤ morris p ξ x j ω + 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [morris]
  · rw [morris_succ j hj]; split_ifs <;> omega

lemma morris_mono (ω : Ω) : Monotone (fun j => morris p ξ x j ω) :=
  monotone_nat_of_le_succ (morris_le_succ ω)

lemma hit_eq_iff (ℓ t : ℕ) (ω : Ω) :
    hitTime p ξ x ℓ ω = (t : ℕ∞) ↔
      1 ≤ t ∧ ℓ ≤ morris p ξ x t ω ∧ ∀ j, 1 ≤ j → j < t → morris p ξ x j ω < ℓ := by
  classical
  unfold hitTime
  by_cases h : ∃ j, 1 ≤ j ∧ ℓ ≤ morris p ξ x j ω
  · rw [dif_pos h]
    rw [Nat.cast_inj]
    constructor
    · rintro rfl
      obtain ⟨h1, h2⟩ := Nat.find_spec h
      refine ⟨h1, h2, fun j hj1 hjt => ?_⟩
      have := Nat.find_min h hjt
      push_neg at this
      exact this hj1
    · rintro ⟨h1, h2, h3⟩
      apply le_antisymm
      · exact Nat.find_min' h ⟨h1, h2⟩
      · by_contra hlt
        push_neg at hlt
        obtain ⟨a, b⟩ := Nat.find_spec h
        have := h3 _ a hlt
        omega
  · rw [dif_neg h]
    simp only [ENat.top_ne_coe, false_iff]
    rintro ⟨h1, h2, _⟩
    exact h ⟨t, h1, h2⟩

lemma hit_lt_top_iff (ℓ : ℕ) (ω : Ω) :
    hitTime p ξ x ℓ ω ≠ ⊤ ↔ ∃ j, 1 ≤ j ∧ ℓ ≤ morris p ξ x j ω := by
  classical
  unfold hitTime
  by_cases h : ∃ j, 1 ≤ j ∧ ℓ ≤ morris p ξ x j ω
  · simp [dif_pos h, h]
  · simp [dif_neg h, h]

/-- occupation count -/
noncomputable def occ (p : ℝ) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α) (r : ℕ) (ω : Ω) :
    ℕ∞ := Set.encard {j : ℕ | 1 ≤ j ∧ morris p ξ x j ω = r}

lemma occ_sum (ω : Ω) (ℓ : ℕ) :
    Set.encard {j : ℕ | 1 ≤ j ∧ morris p ξ x j ω < ℓ + 1} =
      ∑ r ∈ Finset.Icc 1 ℓ, occ p ξ x r ω := by
  induction ℓ with
  | zero =>
    have : {j : ℕ | 1 ≤ j ∧ morris p ξ x j ω < 0 + 1} = ∅ := by
      ext j; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _; have := one_le_morris (p := p) (ξ := ξ) (x := x) ω j; omega
    rw [this, Set.encard_empty, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  | succ ℓ ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    have : {j : ℕ | 1 ≤ j ∧ morris p ξ x j ω < ℓ + 1 + 1} =
        {j : ℕ | 1 ≤ j ∧ morris p ξ x j ω < ℓ + 1} ∪ {j : ℕ | 1 ≤ j ∧ morris p ξ x j ω = ℓ + 1} := by
      ext j; simp only [Set.mem_setOf_eq, Set.mem_union]; omega
    rw [this, Set.encard_union_eq]
    · rfl
    · rw [Set.disjoint_left]
      rintro j ⟨_, h1⟩ ⟨_, h2⟩; omega

lemma hit_eq_one_add (ω : Ω) (ℓ : ℕ) :
    hitTime p ξ x ℓ ω = 1 + Set.encard {j : ℕ | 1 ≤ j ∧ morris p ξ x j ω < ℓ} := by
  classical
  by_cases h : ∃ j, 1 ≤ j ∧ ℓ ≤ morris p ξ x j ω
  · have hne := (hit_lt_top_iff (p := p) (ξ := ξ) (x := x) ℓ ω).2 h
    obtain ⟨t, ht⟩ : ∃ t : ℕ, hitTime p ξ x ℓ ω = t := ENat.ne_top_iff_exists.1 hne |>.imp fun a h => h.symm
    obtain ⟨h1, h2, h3⟩ := (hit_eq_iff ℓ t ω).1 ht
    have : {j : ℕ | 1 ≤ j ∧ morris p ξ x j ω < ℓ} = Set.Ico 1 t := by
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_Ico]
      constructor
      · rintro ⟨a, b⟩
        refine ⟨a, ?_⟩
        by_contra hc
        push_neg at hc
        have := morris_mono (p := p) (ξ := ξ) (x := x) ω hc
        simp only at this
        omega
      · rintro ⟨a, b⟩; exact ⟨a, h3 j a b⟩
    rw [this, ht, ← Finset.coe_Ico, Set.encard_coe_eq_coe_finsetCard, Nat.card_Ico]
    have : (1:ℕ∞) + ((t - 1 : ℕ) : ℕ∞) = t := by norm_cast; omega
    exact this.symm
  · have h1 : hitTime p ξ x ℓ ω = ⊤ := by
      unfold hitTime; rw [dif_neg h]
    have h2 : {j : ℕ | 1 ≤ j ∧ morris p ξ x j ω < ℓ} = {j : ℕ | 1 ≤ j} := by
      ext j; simp only [Set.mem_setOf_eq, and_iff_left_iff_imp]
      intro hj; by_contra hc; exact h ⟨j, hj, by omega⟩
    have h3 : ({j : ℕ | 1 ≤ j}).Infinite := by
      have : {j : ℕ | 1 ≤ j} = Set.Ici 1 := by ext; simp
      rw [this]; exact Set.Ici_infinite 1
    rw [h1, h2, h3.encard_eq]; simp

end Det

section Prob

/-- the gate uniforms -/
def Uf {K : ℕ} {α Ω : Type*} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α) (j : ℕ) (ω : Ω) : ℝ :=
  (ξ (x, j) ω).1

/-- sigma-algebra generated by the uniforms indexed by `S`. -/
def mU {Ω : Type*} (U : ℕ → Ω → ℝ) (S : Set ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ S, MeasurableSpace.comap (U i) inferInstance

lemma mU_mono {Ω : Type*} (U : ℕ → Ω → ℝ) {S T : Set ℕ} (h : S ⊆ T) : mU U S ≤ mU U T :=
  biSup_mono h

lemma meas_U {Ω : Type*} (U : ℕ → Ω → ℝ) (S : Set ℕ) (i : ℕ) (hi : i ∈ S) :
    Measurable[mU U S] (U i) := by
  rw [measurable_iff_comap_le]
  exact le_iSup₂ (f := fun i (_ : i ∈ S) => MeasurableSpace.comap (U i) inferInstance) i hi

lemma geom0_Ici (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (g : ℕ) :
    SkipListConc.geom0 p (Set.Ici g) = ENNReal.ofReal (p ^ g) := by
  unfold SkipListConc.geom0
  rw [Measure.sum_apply _ measurableSet_Ici]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Ici, smul_eq_mul]
  set r : ℕ → ℝ := fun n => if g ≤ n then (1 - p) * p ^ n else 0 with hr
  have hnn : ∀ n, 0 ≤ r n := fun n => by
    simp only [hr]; split_ifs
    · have : 0 ≤ 1 - p := by linarith
      positivity
    · exact le_rfl
  have hsum : HasSum (fun k : ℕ => r (k + g)) (p ^ g) := by
    have h := (hasSum_geometric_of_lt_one hp0.le hp1).mul_left ((1 - p) * p ^ g)
    have h2 : ((1 - p) * p ^ g) * (1 - p)⁻¹ = p ^ g := by
      field_simp [(sub_pos.2 hp1).ne']
    rw [h2] at h
    have hf : (fun k : ℕ => r (k + g)) = fun i => (1 - p) * p ^ g * p ^ i := by
      funext k
      simp only [hr, le_add_iff_nonneg_left, zero_le, if_true]
      ring
    rw [hf]; exact h
  have hS : HasSum r (p ^ g) := by
    rw [← hasSum_nat_add_iff' g]
    have : ∑ i ∈ Finset.range g, r i = 0 := Finset.sum_eq_zero (fun i hi => by
      simp [hr, Finset.mem_range.1 hi |>.not_ge])
    rw [this]; simpa using hsum
  rw [← hS.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hS.summable]
  congr 1; funext n
  simp only [hr, Set.indicator_apply, Set.mem_Ici, Pi.one_apply]
  split_ifs
  · simp
  · simp

variable {p : ℝ} {K : ℕ} {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {μJ : Measure (ℕ → Fin K)} {ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ} {x : α}

lemma PU_le (hp0 : 0 < p) (hp1 : p < 1) (hξ : IsPromotionNoise p K μJ P ξ) (i : α × ℕ)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    P {ω | (ξ i ω).1 ≤ s} = ENNReal.ofReal s := by
  haveI := hξ.isProbabilityMeasure_jump
  have hm : MeasurableSet (Set.Iic s ×ˢ (Set.univ : Set ((ℕ → Fin K) × ℕ))) :=
    measurableSet_Iic.prod MeasurableSet.univ
  have : {ω | (ξ i ω).1 ≤ s} = ξ i ⁻¹' (Set.Iic s ×ˢ (Set.univ : Set ((ℕ → Fin K) × ℕ))) := by
    ext ω; simp
  rw [this, ← Measure.map_apply (hξ.measurable i) hm, hξ.law i, Measure.prod_prod,
    Measure.restrict_apply measurableSet_Iic]
  have h0 : SkipListConc.geom0 p Set.univ = 1 := by
    have := geom0_Ici p hp0 hp1 0
    have e : (Set.Ici (0:ℕ)) = Set.univ := by ext; simp
    rw [e] at this
    simpa using this
  have h2 : (μJ.prod (SkipListConc.geom0 p)) Set.univ = 1 := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, h0, one_mul]
  rw [h2, mul_one]
  have : Set.Iic s ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 s := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨h1, h2, h1.trans hs1⟩
  rw [this, Real.volume_Icc]; simp

lemma PU_gt (hp0 : 0 < p) (hp1 : p < 1) (hξ : IsPromotionNoise p K μJ P ξ) (i : α × ℕ)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    P {ω | s < (ξ i ω).1} = ENNReal.ofReal (1 - s) := by
  haveI := hξ.isProbabilityMeasure
  have hm : MeasurableSet {ω | (ξ i ω).1 ≤ s} :=
    measurableSet_le (measurable_fst.comp (hξ.measurable i)) measurable_const
  have : {ω | s < (ξ i ω).1} = {ω | (ξ i ω).1 ≤ s}ᶜ := by
    ext ω; simp
  rw [this, measure_compl hm (measure_ne_top _ _), measure_univ, PU_le hp0 hp1 hξ i s hs0 hs1,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hs0]

lemma hUm (hξ : IsPromotionNoise p K μJ P ξ) (j : ℕ) : Measurable (Uf ξ x j) :=
  measurable_fst.comp (hξ.measurable _)

lemma hUind (hξ : IsPromotionNoise p K μJ P ξ) : iIndepFun (Uf ξ x) P := by
  have h1 : iIndepFun (fun j : ℕ => ξ (x, j)) P :=
    hξ.indep.precomp (g := fun j : ℕ => (x, j)) (fun a b h => by simpa using h)
  exact h1.comp (fun _ => Prod.fst) (fun _ => measurable_fst)

lemma indepFT (hξ : IsPromotionNoise p K μJ P ξ) (t : ℕ) :
    Indep (mU (Uf ξ x) (Set.Icc 1 t)) (mU (Uf ξ x) (Set.Ioi t)) P := by
  refine indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (Uf ξ x i) inferInstance)
    (fun i => (hUm hξ i).comap_le) ((iIndepFun_iff_iIndep _ _ _).1 (hUind hξ)) ?_
  rw [Set.disjoint_left]
  intro i hi hi'
  have := hi.2; have := hi'; simp at *; omega

lemma mU_le (hξ : IsPromotionNoise p K μJ P ξ) (S : Set ℕ) :
    mU (Uf ξ x) S ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le (fun i _ => (hUm hξ i).comap_le)

lemma meas_morris (hξ : IsPromotionNoise p K μJ P ξ) :
    ∀ j : ℕ, Measurable[mU (Uf ξ x) (Set.Icc 1 j)] (morris p ξ x j) := by
  intro j
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact measurable_const
    · have hle : mU (Uf ξ x) (Set.Icc 1 j) ≤ mU (Uf ξ x) (Set.Icc 1 (j+1)) :=
        mU_mono _ (Set.Icc_subset_Icc_right (by omega))
      have hU := meas_U (Uf ξ x) (Set.Icc 1 (j+1)) (j+1) ⟨by omega, le_rfl⟩
      have hM : Measurable[mU (Uf ξ x) (Set.Icc 1 (j+1))] (morris p ξ x j) := ih.mono hle le_rfl
      have : morris p ξ x (j + 1) = fun ω => if (Uf ξ x (j+1) ω) ≤ p ^ morris p ξ x j ω
          then morris p ξ x j ω + 1 else morris p ξ x j ω := by
        funext ω; exact morris_succ j hj ω
      rw [this]
      have hpow : Measurable[mU (Uf ξ x) (Set.Icc 1 (j+1))] fun ω => p ^ morris p ξ x j ω :=
        (measurable_from_nat (f := fun n : ℕ => p ^ n)).comp hM
      exact Measurable.ite (measurableSet_le hU hpow) (hM.add_const 1) hM

end Prob

section WLaw

open Classical in
/-- first index after `t` at which the gate of level `r` opens -/
noncomputable def W {K : ℕ} {α Ω : Type*} (p : ℝ) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α)
    (r t : ℕ) (ω : Ω) : ℕ∞ :=
  if h : ∃ k, 1 ≤ k ∧ Uf ξ x (t + k) ω ≤ p ^ r then (Nat.find h : ℕ∞) else ⊤

variable {p : ℝ} {K : ℕ} {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {μJ : Measure (ℕ → Fin K)} {ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ} {x : α}

lemma W_eq_iff (r t m : ℕ) (ω : Ω) :
    W p ξ x r t ω = (m : ℕ∞) ↔
      1 ≤ m ∧ Uf ξ x (t + m) ω ≤ p ^ r ∧ ∀ k, 1 ≤ k → k < m → p ^ r < Uf ξ x (t + k) ω := by
  classical
  unfold W
  by_cases h : ∃ k, 1 ≤ k ∧ Uf ξ x (t + k) ω ≤ p ^ r
  · rw [dif_pos h, Nat.cast_inj]
    constructor
    · rintro rfl
      obtain ⟨h1, h2⟩ := Nat.find_spec h
      refine ⟨h1, h2, fun k hk1 hkt => ?_⟩
      have := Nat.find_min h hkt
      push_neg at this
      exact this hk1
    · rintro ⟨h1, h2, h3⟩
      apply le_antisymm
      · exact Nat.find_min' h ⟨h1, h2⟩
      · by_contra hlt
        push_neg at hlt
        obtain ⟨a, b⟩ := Nat.find_spec h
        have := h3 _ a hlt
        linarith
  · rw [dif_neg h]
    simp only [ENat.top_ne_coe, false_iff]
    rintro ⟨h1, h2, _⟩
    exact h ⟨m, h1, h2⟩

lemma W_top_iff (r t : ℕ) (ω : Ω) :
    W p ξ x r t ω = ⊤ ↔ ∀ k, 1 ≤ k → p ^ r < Uf ξ x (t + k) ω := by
  classical
  unfold W
  by_cases h : ∃ k, 1 ≤ k ∧ Uf ξ x (t + k) ω ≤ p ^ r
  · rw [dif_pos h]
    simp only [ENat.coe_ne_top, false_iff]
    push_neg
    exact h
  · rw [dif_neg h]
    simp only [true_iff]
    push_neg at h
    exact h

lemma W_singleton (r t m : ℕ) :
    (W p ξ x r t ⁻¹' {(m : ℕ∞)}) =
      if 1 ≤ m then {ω | Uf ξ x (t + m) ω ≤ p ^ r} ∩
        ⋂ k ∈ Finset.Ico 1 m, {ω | p ^ r < Uf ξ x (t + k) ω} else ∅ := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, W_eq_iff]
  split_ifs with h
  · simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_Ico]
    constructor
    · rintro ⟨_, h2, h3⟩; exact ⟨h2, fun k hk => h3 k hk.1 hk.2⟩
    · rintro ⟨h2, h3⟩; exact ⟨h, h2, fun k h1 h4 => h3 k ⟨h1, h4⟩⟩
  · simp only [Set.mem_empty_iff_false, iff_false]
    exact fun h' => h h'.1

lemma meas_W (hξ : IsPromotionNoise p K μJ P ξ) (r t : ℕ) :
    Measurable[mU (Uf ξ x) (Set.Ioi t)] (W p ξ x r t) := by
  letI : MeasurableSpace Ω := mU (Uf ξ x) (Set.Ioi t)
  refine ENat.measurable_iff.2 (fun m => ?_)
  rw [W_singleton]
  split_ifs
  · have hU : ∀ k, 1 ≤ k → Measurable (Uf ξ x (t + k)) := fun k hk =>
      meas_U (Uf ξ x) (Set.Ioi t) (t + k) (by simp; omega)
    refine (measurableSet_le (hU m (by omega)) measurable_const).inter ?_
    exact Finset.measurableSet_biInter _ (fun k hk =>
      measurableSet_lt measurable_const (hU k (Finset.mem_Ico.1 hk).1))
  · exact MeasurableSet.empty


lemma q_bounds (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) (hr : 1 ≤ r) : 0 < p ^ r ∧ p ^ r < 1 :=
  ⟨pow_pos hp0 r, pow_lt_one₀ hp0.le hp1 (by omega)⟩

lemma PW_eq (hp0 : 0 < p) (hp1 : p < 1) (hξ : IsPromotionNoise p K μJ P ξ) (r t m : ℕ)
    (hr : 1 ≤ r) (hm : 1 ≤ m) :
    P (W p ξ x r t ⁻¹' {(m : ℕ∞)}) = ENNReal.ofReal (p ^ r * (1 - p ^ r) ^ (m - 1)) := by
  obtain ⟨hq0, hq1⟩ := q_bounds hp0 hp1 r hr
  have hshift : iIndepFun (fun k : ℕ => Uf ξ x (t + k)) P :=
    (hUind hξ).precomp (g := fun k : ℕ => t + k) (fun a b h => by simpa using h)
  let sets : ℕ → Set ℝ := fun k => if k = m then Set.Iic (p ^ r) else Set.Ioi (p ^ r)
  have hsm : ∀ k ∈ Finset.Icc 1 m, MeasurableSet (sets k) := by
    intro k _; simp only [sets]; split_ifs
    · exact measurableSet_Iic
    · exact measurableSet_Ioi
  have hset : W p ξ x r t ⁻¹' {(m : ℕ∞)} = ⋂ k ∈ Finset.Icc 1 m, Uf ξ x (t + k) ⁻¹' sets k := by
    rw [W_singleton, if_pos hm]
    have : Finset.Icc 1 m = insert m (Finset.Ico 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [this, Finset.set_biInter_insert]
    congr 1
    · simp [sets]; rfl
    · ext ω
      simp only [Set.mem_iInter, Finset.mem_Ico, Set.mem_preimage, sets, Set.mem_setOf_eq]
      constructor
      · intro h k hk; rw [if_neg (by omega)]; exact h k hk
      · intro h k hk; have := h k hk; rwa [if_neg (by omega)] at this
  rw [hset, hshift.measure_inter_preimage_eq_mul (Finset.Icc 1 m) hsm]
  have : Finset.Icc 1 m = insert m (Finset.Ico 1 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [this, Finset.prod_insert (by simp)]
  have h1 : P (Uf ξ x (t + m) ⁻¹' sets m) = ENNReal.ofReal (p ^ r) := by
    simp only [sets, if_true]
    exact PU_le hp0 hp1 hξ (x, t + m) _ hq0.le hq1.le
  have h2 : ∀ k ∈ Finset.Ico 1 m, P (Uf ξ x (t + k) ⁻¹' sets k) = ENNReal.ofReal (1 - p ^ r) := by
    intro k hk
    have hk' : k ≠ m := by have := (Finset.mem_Ico.1 hk).2; omega
    simp only [sets, if_neg hk']
    exact PU_gt hp0 hp1 hξ (x, t + k) _ hq0.le hq1.le
  rw [h1, Finset.prod_congr rfl h2, Finset.prod_const, Nat.card_Ico,
    ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul hq0.le]

lemma PW_top (hp0 : 0 < p) (hp1 : p < 1) (hξ : IsPromotionNoise p K μJ P ξ) (r t : ℕ)
    (hr : 1 ≤ r) : P (W p ξ x r t ⁻¹' {⊤}) = 0 := by
  obtain ⟨hq0, hq1⟩ := q_bounds hp0 hp1 r hr
  have hshift : iIndepFun (fun k : ℕ => Uf ξ x (t + k)) P :=
    (hUind hξ).precomp (g := fun k : ℕ => t + k) (fun a b h => by simpa using h)
  have hle : ∀ n : ℕ, P (W p ξ x r t ⁻¹' {⊤}) ≤ ENNReal.ofReal ((1 - p ^ r) ^ n) := by
    intro n
    have hsm : ∀ k ∈ Finset.Icc 1 n, MeasurableSet (Set.Ioi (p ^ r)) := fun _ _ => measurableSet_Ioi
    have h := hshift.measure_inter_preimage_eq_mul (Finset.Icc 1 n)
      (sets := fun _ => Set.Ioi (p ^ r)) hsm
    have h2 : ∀ k ∈ Finset.Icc 1 n, P (Uf ξ x (t + k) ⁻¹' Set.Ioi (p ^ r)) =
        ENNReal.ofReal (1 - p ^ r) := fun k hk =>
      PU_gt hp0 hp1 hξ (x, t + k) _ hq0.le hq1.le
    rw [Finset.prod_congr rfl h2, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
      ← ENNReal.ofReal_pow (by linarith)] at h
    rw [← h]
    refine measure_mono (fun ω hω => ?_)
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi]
    intro k hk
    exact (W_top_iff r t ω).1 hω k (Finset.mem_Icc.1 hk).1
  have ht : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((1 - p ^ r) ^ n)) Filter.atTop (nhds 0) := by
    have := (ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith)
      (by linarith : 1 - p ^ r < 1)))
    simpa using this
  exact le_antisymm (ge_of_tendsto' ht hle) (zero_le)


lemma PW_preimage_eq (hp0 : 0 < p) (hp1 : p < 1) (hξ : IsPromotionNoise p K μJ P ξ)
    (r t t' : ℕ) (hr : 1 ≤ r) (B : Set ℕ∞) :
    P (W p ξ x r t ⁻¹' B) = P (W p ξ x r t' ⁻¹' B) := by
  have hmeas : ∀ u, Measurable (W p ξ x r u) := fun u =>
    (meas_W hξ r u).mono (mU_le hξ _) le_rfl
  rw [← tsum_measure_preimage_singleton (Set.to_countable B) (fun y _ => hmeas t (measurableSet_singleton y)),
    ← tsum_measure_preimage_singleton (Set.to_countable B) (fun y _ => hmeas t' (measurableSet_singleton y))]
  refine tsum_congr (fun b => ?_)
  generalize (b : ℕ∞) = v
  induction v using ENat.recTopCoe with
  | top => rw [PW_top hp0 hp1 hξ r t hr, PW_top hp0 hp1 hξ r t' hr]
  | coe m =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have e : ∀ u, W p ξ x r u ⁻¹' {((0 : ℕ) : ℕ∞)} = ∅ := fun u => by
        rw [W_singleton]; simp
      rw [e, e]
    · rw [PW_eq hp0 hp1 hξ r t m hr hm, PW_eq hp0 hp1 hξ r t' m hr hm]

end WLaw

section Run

variable {p : ℝ} {K : ℕ} {α Ω : Type*} [MeasurableSpace Ω] {ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ} {x : α}

lemma morris_hit (ω : Ω) (r t : ℕ) (hr : 1 ≤ r) (h : hitTime p ξ x r ω = (t : ℕ∞)) :
    morris p ξ x t ω = r := by
  obtain ⟨h1, h2, h3⟩ := (hit_eq_iff r t ω).1 h
  by_cases ht : t = 1
  · subst ht; have : morris p ξ x 1 ω = 1 := rfl
    omega
  · have := h3 (t - 1) (by omega) (by omega)
    have h4 := morris_succ_le (p := p) (ξ := ξ) (x := x) ω (t - 1)
    have e : t - 1 + 1 = t := by omega
    rw [e] at h4
    omega

lemma morris_run (ω : Ω) (r t : ℕ) (ht : 1 ≤ t) (hM : morris p ξ x t ω = r) :
    ∀ k : ℕ, (∀ k', 1 ≤ k' → k' ≤ k → p ^ r < (ξ (x, t + k') ω).1) → morris p ξ x (t + k) ω = r := by
  intro k
  induction k with
  | zero => intro _; simpa using hM
  | succ k ih =>
    intro h
    have ih' := ih (fun k' h1 h2 => h k' h1 (by omega))
    have e := morris_succ (p := p) (ξ := ξ) (x := x) (t + k) (by omega) ω
    have h5 : p ^ r < (ξ (x, t + k + 1) ω).1 := h (k + 1) (by omega) le_rfl
    rw [ih'] at e
    have : t + (k + 1) = t + k + 1 := by omega
    show morris p ξ x (t + k + 1) ω = r
    rw [e, if_neg (not_le.2 h5)]


lemma morris_rise (ω : Ω) (r t m : ℕ) (ht : 1 ≤ t) (hM : morris p ξ x t ω = r) (hm : 1 ≤ m)
    (h1 : ∀ k, 1 ≤ k → k < m → p ^ r < (ξ (x, t + k) ω).1)
    (h2 : (ξ (x, t + m) ω).1 ≤ p ^ r) : morris p ξ x (t + m) ω = r + 1 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h3 := morris_run (p := p) (ξ := ξ) (x := x) ω r t ht hM m' (fun k' a b => h1 k' a (by omega))
  have e := morris_succ (p := p) (ξ := ξ) (x := x) (t + m') (by omega) ω
  rw [h3] at e
  show morris p ξ x (t + m' + 1) ω = r + 1
  have h2' : (ξ (x, t + m' + 1) ω).1 ≤ p ^ r := h2
  rw [e, if_pos h2']

lemma occ_eq_W (ω : Ω) (r t : ℕ) (hr : 1 ≤ r) (h : hitTime p ξ x r ω = (t : ℕ∞)) :
    occ p ξ x r ω = W p ξ x r t ω := by
  obtain ⟨ht, hrt, hlt⟩ := (hit_eq_iff r t ω).1 h
  have hM := morris_hit (p := p) (ξ := ξ) (x := x) ω r t hr h
  unfold occ
  by_cases hw : W p ξ x r t ω = ⊤
  · rw [hw]
    have hall := (W_top_iff r t ω).1 hw
    have hinf : ({j : ℕ | 1 ≤ j ∧ morris p ξ x j ω = r}).Infinite := by
      refine Set.Infinite.mono (s := Set.Ici t) ?_ (Set.Ici_infinite t)
      intro j hj
      have hj' : t ≤ j := hj
      obtain ⟨k, rfl⟩ : ∃ k, j = t + k := ⟨j - t, by omega⟩
      exact ⟨by omega, morris_run (p := p) (ξ := ξ) (x := x) ω r t ht hM k
        (fun k' a _ => hall k' a)⟩
    exact hinf.encard_eq
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, W p ξ x r t ω = m := ENat.ne_top_iff_exists.1 hw |>.imp fun a h => h.symm
    rw [hm]
    obtain ⟨hm1, hm2, hm3⟩ := (W_eq_iff r t m ω).1 hm
    have hrise := morris_rise (p := p) (ξ := ξ) (x := x) ω r t m ht hM hm1 hm3 hm2
    have : {j : ℕ | 1 ≤ j ∧ morris p ξ x j ω = r} = Set.Ico t (t + m) := by
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_Ico]
      constructor
      · rintro ⟨a, b⟩
        constructor
        · by_contra hc; have := hlt j a (by omega); omega
        · by_contra hc
          have := morris_mono (p := p) (ξ := ξ) (x := x) ω (show t + m ≤ j by omega)
          simp only at this; omega
      · rintro ⟨a, b⟩
        obtain ⟨k, rfl⟩ : ∃ k, j = t + k := ⟨j - t, by omega⟩
        exact ⟨by omega, morris_run (p := p) (ξ := ξ) (x := x) ω r t ht hM k
          (fun k' a' b' => hm3 k' a' (by omega))⟩
    rw [this, ← Finset.coe_Ico, Set.encard_coe_eq_coe_finsetCard, Nat.card_Ico]
    simp

end Run



section Core

variable {p : ℝ} {K : ℕ} {α Ω : Type*} [MeasurableSpace Ω]
  {ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ} {x : α}

/-- the event `τ_r = t` -/
def A (p : ℝ) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α) (r t : ℕ) : Set Ω :=
  {ω | hitTime p ξ x r ω = (t : ℕ∞)}

lemma meas_A_gen (r t : ℕ) (hm : ∀ j, j ≤ t → Measurable (morris p ξ x j)) :
    MeasurableSet (A p ξ x r t) := by
  have : A p ξ x r t = if 1 ≤ t then {ω | r ≤ morris p ξ x t ω} ∩
      ⋂ j ∈ Finset.Ico 1 t, {ω | morris p ξ x j ω < r} else ∅ := by
    ext ω
    simp only [A, Set.mem_setOf_eq, hit_eq_iff]
    split_ifs with h
    · simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_Ico]
      constructor
      · rintro ⟨_, h2, h3⟩; exact ⟨h2, fun j hj => h3 j hj.1 hj.2⟩
      · rintro ⟨h2, h3⟩; exact ⟨h, h2, fun j a b => h3 j ⟨a, b⟩⟩
    · simp only [Set.mem_empty_iff_false, iff_false]
      exact fun h' => h h'.1
  rw [this]
  split_ifs with h
  · refine (measurableSet_le measurable_const (hm t le_rfl)).inter ?_
    exact Finset.measurableSet_biInter _ (fun j hj =>
      measurableSet_lt (hm j (Finset.mem_Ico.1 hj).2.le) measurable_const)
  · exact MeasurableSet.empty

/-- count of visits of the chain to level `s` up to time `t` -/
noncomputable def cnt (p : ℝ) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α) (t s : ℕ) (ω : Ω) :
    ℕ :=
  ((Finset.Icc 1 t).filter (fun j => morris p ξ x j ω = s)).card

lemma meas_cnt_gen (t s : ℕ) (hm : ∀ j, j ≤ t → Measurable (morris p ξ x j)) :
    Measurable (cnt p ξ x t s) := by
  have : cnt p ξ x t s = fun ω => ∑ j ∈ Finset.Icc 1 t, if morris p ξ x j ω = s then 1 else 0 := by
    funext ω; unfold cnt; rw [Finset.card_filter]
  rw [this]
  refine Finset.measurable_sum _ (fun j hj => ?_)
  exact Measurable.ite (measurableSet_eq_fun (hm j (Finset.mem_Icc.1 hj).2)
    measurable_const) measurable_const measurable_const

omit [MeasurableSpace Ω] in
lemma occ_eq_cnt (ω : Ω) (r t s : ℕ) (hs : s < r)
    (h : hitTime p ξ x r ω = (t : ℕ∞)) : occ p ξ x s ω = (cnt p ξ x t s ω : ℕ∞) := by
  obtain ⟨ht, hrt, _⟩ := (hit_eq_iff r t ω).1 h
  unfold occ cnt
  have : {j : ℕ | 1 ≤ j ∧ morris p ξ x j ω = s} =
      ↑((Finset.Icc 1 t).filter (fun j => morris p ξ x j ω = s)) := by
    ext j
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨a, b⟩
      refine ⟨⟨a, ?_⟩, b⟩
      by_contra hc
      have := morris_mono (p := p) (ξ := ξ) (x := x) ω (show t ≤ j by omega)
      simp only at this; omega
    · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
  rw [this, Set.encard_coe_eq_coe_finsetCard]

/-- the event "the first `n` occupation counts lie in `B`" -/
def E (p : ℝ) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α) (B : ℕ → Set ℕ∞) (n : ℕ) : Set Ω :=
  ⋂ s ∈ Finset.range n, {ω | occ p ξ x (s + 1) ω ∈ B s}

lemma meas_E_inter_A_gen (B : ℕ → Set ℕ∞) (n t : ℕ)
    (hm : ∀ j, j ≤ t → Measurable (morris p ξ x j)) :
    MeasurableSet (E p ξ x B n ∩ A p ξ x (n + 1) t) := by
  have : E p ξ x B n ∩ A p ξ x (n + 1) t =
      (⋂ s ∈ Finset.range n, {ω | ((cnt p ξ x t (s + 1) ω : ℕ) : ℕ∞) ∈ B s}) ∩ A p ξ x (n + 1) t := by
    ext ω
    simp only [E, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun s hs => ?_, h2⟩
      have := h1 s hs
      rwa [occ_eq_cnt ω (n + 1) t (s + 1) (by omega) h2] at this
    · rintro ⟨h1, h2⟩
      refine ⟨fun s hs => ?_, h2⟩
      have := h1 s hs
      rwa [occ_eq_cnt ω (n + 1) t (s + 1) (by omega) h2]
  rw [this]
  refine MeasurableSet.inter ?_ (meas_A_gen _ _ hm)
  refine Finset.measurableSet_biInter _ (fun s _ => ?_)
  exact (measurable_from_top (f := fun n : ℕ => (n : ℕ∞))).comp (meas_cnt_gen t (s + 1) hm)
    (MeasurableSet.of_discrete)

end Core


section Main

variable {p : ℝ} {K : ℕ} {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {μJ : Measure (ℕ → Fin K)} {ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ} {x : α}

lemma morris_amb (hξ : IsPromotionNoise p K μJ P ξ) (j : ℕ) : Measurable (morris p ξ x j) :=
  (meas_morris hξ j).mono (mU_le hξ _) le_rfl

lemma meas_morris_le (hξ : IsPromotionNoise p K μJ P ξ) {j t : ℕ} (h : j ≤ t) :
    Measurable[mU (Uf ξ x) (Set.Icc 1 t)] (morris p ξ x j) :=
  (meas_morris hξ j).mono (mU_mono _ (Set.Icc_subset_Icc_right h)) le_rfl

lemma meas_A_amb (hξ : IsPromotionNoise p K μJ P ξ) (r t : ℕ) : MeasurableSet (A p ξ x r t) :=
  meas_A_gen r t (fun j _ => morris_amb hξ j)

lemma meas_A_F (hξ : IsPromotionNoise p K μJ P ξ) (r t : ℕ) :
    MeasurableSet[mU (Uf ξ x) (Set.Icc 1 t)] (A p ξ x r t) :=
  @meas_A_gen p K α Ω (mU (Uf ξ x) (Set.Icc 1 t)) ξ x r t (fun j hj => meas_morris_le hξ hj)

lemma meas_E_inter_A (hξ : IsPromotionNoise p K μJ P ξ) (B : ℕ → Set ℕ∞) (n t : ℕ) :
    MeasurableSet[mU (Uf ξ x) (Set.Icc 1 t)] (E p ξ x B n ∩ A p ξ x (n + 1) t) :=
  @meas_E_inter_A_gen p K α Ω (mU (Uf ξ x) (Set.Icc 1 t)) ξ x B n t
    (fun j hj => meas_morris_le hξ hj)

lemma indep_W (hξ : IsPromotionNoise p K μJ P ξ) (r t : ℕ) (E' : Set Ω)
    (hE : MeasurableSet[mU (Uf ξ x) (Set.Icc 1 t)] E') (B : Set ℕ∞) :
    P (E' ∩ W p ξ x r t ⁻¹' B) = P E' * P (W p ξ x r t ⁻¹' B) :=
  (Indep_iff _ _ _).1 (indepFT hξ t) E' _ hE ((meas_W hξ r t) (MeasurableSet.of_discrete))

lemma hit_null (hp0 : 0 < p) (hp1 : p < 1) (hξ : IsPromotionNoise p K μJ P ξ) (r : ℕ)
    (hr : 1 ≤ r) : P {ω | hitTime p ξ x r ω = ⊤} = 0 := by
  induction r, hr using Nat.le_induction with
  | base =>
    have : {ω : Ω | hitTime p ξ x 1 ω = ⊤} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      have : hitTime p ξ x 1 ω = ((1 : ℕ) : ℕ∞) :=
        (hit_eq_iff 1 1 ω).2 ⟨le_rfl, one_le_morris ω 1, fun j h1 h2 => by omega⟩
      rw [this]; exact ENat.coe_ne_top 1
    rw [this]; simp
  | succ r hr ih =>
    have hsub : {ω : Ω | hitTime p ξ x (r + 1) ω = ⊤} ⊆
        {ω | hitTime p ξ x r ω = ⊤} ∪ ⋃ t : ℕ, (A p ξ x r t ∩ W p ξ x r t ⁻¹' {⊤}) := by
      intro ω hω
      by_cases h : hitTime p ξ x r ω = ⊤
      · exact Or.inl h
      · right
        obtain ⟨t, ht⟩ : ∃ t : ℕ, hitTime p ξ x r ω = t :=
          ENat.ne_top_iff_exists.1 h |>.imp fun a h => h.symm
        simp only [Set.mem_iUnion]
        refine ⟨t, ht, ?_⟩
        by_contra hW
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hW
        obtain ⟨m, hm⟩ : ∃ m : ℕ, W p ξ x r t ω = m := ENat.ne_top_iff_exists.1 hW |>.imp fun a h => h.symm
        obtain ⟨ht1, hrt, hlt⟩ := (hit_eq_iff r t ω).1 ht
        have hM := morris_hit (p := p) (ξ := ξ) (x := x) ω r t hr ht
        obtain ⟨hm1, hm2, hm3⟩ := (W_eq_iff r t m ω).1 hm
        have hrise := morris_rise (p := p) (ξ := ξ) (x := x) ω r t m ht1 hM hm1 hm3 hm2
        have : hitTime p ξ x (r + 1) ω ≠ ⊤ :=
          (hit_lt_top_iff (r + 1) ω).2 ⟨t + m, by omega, by omega⟩
        exact this hω
    refine measure_mono_null hsub (measure_union_null ih (measure_iUnion_null (fun t => ?_)))
    rw [indep_W hξ r t _ (meas_A_F hξ r t), PW_top hp0 hp1 hξ r t hr, mul_zero]

lemma P_eq_tsum (hp0 : 0 < p) (hp1 : p < 1) (hξ : IsPromotionNoise p K μJ P ξ) (r : ℕ)
    (hr : 1 ≤ r) (X : Set Ω) (hX : MeasurableSet X) :
    P X = ∑' t : ℕ, P (X ∩ A p ξ x r t) := by
  have hdisj : Pairwise (Function.onFun Disjoint fun t : ℕ => X ∩ A p ξ x r t) := by
    intro t t' hne
    refine Set.disjoint_left.2 (fun ω h1 h2 => hne ?_)
    have a := h1.2; have b := h2.2
    simp only [A, Set.mem_setOf_eq] at a b
    rw [a] at b; exact_mod_cast b
  rw [← measure_iUnion hdisj (fun t => hX.inter (meas_A_amb hξ r t))]
  apply le_antisymm
  · calc P X ≤ P ((⋃ t : ℕ, X ∩ A p ξ x r t) ∪ {ω | hitTime p ξ x r ω = ⊤}) := by
          refine measure_mono (fun ω hω => ?_)
          by_cases h : hitTime p ξ x r ω = ⊤
          · exact Or.inr h
          · obtain ⟨t, ht⟩ : ∃ t : ℕ, hitTime p ξ x r ω = t :=
              ENat.ne_top_iff_exists.1 h |>.imp fun a h => h.symm
            exact Or.inl (Set.mem_iUnion.2 ⟨t, hω, ht⟩)
      _ ≤ P (⋃ t : ℕ, X ∩ A p ξ x r t) + P {ω | hitTime p ξ x r ω = ⊤} := measure_union_le _ _
      _ = _ := by rw [hit_null hp0 hp1 hξ r hr, add_zero]
  · exact measure_mono (Set.iUnion_subset (fun t => Set.inter_subset_left))

lemma key (hp0 : 0 < p) (hp1 : p < 1) (hξ : IsPromotionNoise p K μJ P ξ) (r : ℕ) (hr : 1 ≤ r)
    (E' : Set Ω) (hE : MeasurableSet E')
    (hEt : ∀ t, MeasurableSet[mU (Uf ξ x) (Set.Icc 1 t)] (E' ∩ A p ξ x r t))
    (B : Set ℕ∞) (hocc : Measurable (occ p ξ x r)) :
    P (E' ∩ occ p ξ x r ⁻¹' B) = P E' * P (W p ξ x r 0 ⁻¹' B) := by
  rw [P_eq_tsum hp0 hp1 hξ r hr _ (hE.inter (hocc (MeasurableSet.of_discrete))),
    P_eq_tsum hp0 hp1 hξ r hr E' hE, ← ENNReal.tsum_mul_right]
  refine tsum_congr (fun t => ?_)
  have : (E' ∩ occ p ξ x r ⁻¹' B) ∩ A p ξ x r t = (E' ∩ A p ξ x r t) ∩ W p ξ x r t ⁻¹' B := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, h3⟩, ?_⟩
      rwa [← occ_eq_W ω r t hr h3]
    · rintro ⟨⟨h1, h3⟩, h2⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      rwa [occ_eq_W ω r t hr h3]
  rw [this, indep_W hξ r t _ (hEt t), PW_preimage_eq hp0 hp1 hξ r t 0 hr]


lemma occ_amb (hξ : IsPromotionNoise p K μJ P ξ) (r : ℕ) : Measurable (occ p ξ x r) := by
  have h : Measurable fun ω => {j : ℕ | 1 ≤ j ∧ morris p ξ x j ω = r} := by
    refine measurable_pi_iff.2 (fun j => ?_)
    show Measurable fun ω => (1 ≤ j ∧ morris p ξ x j ω = r)
    exact measurableSet_setOfPred.1
      ((MeasurableSet.const (1 ≤ j)).inter (measurableSet_eq_fun (morris_amb hξ j) measurable_const))
  exact measurable_encard.comp h


lemma law_occ (hp0 : 0 < p) (hp1 : p < 1) (hξ : IsPromotionNoise p K μJ P ξ) (r : ℕ) (hr : 1 ≤ r)
    (B : Set ℕ∞) : P (occ p ξ x r ⁻¹' B) = P (W p ξ x r 0 ⁻¹' B) := by
  haveI := hξ.isProbabilityMeasure
  have := key (x := x) hp0 hp1 hξ r hr Set.univ MeasurableSet.univ
    (fun t => by rw [Set.univ_inter]; exact meas_A_F (x := x) hξ r t) B (occ_amb (x := x) hξ r)
  simpa using this

lemma meas_E (hξ : IsPromotionNoise p K μJ P ξ) (B : ℕ → Set ℕ∞) (n : ℕ) :
    MeasurableSet (E p ξ x B n) :=
  Finset.measurableSet_biInter _ (fun s _ => (occ_amb (x := x) hξ (s + 1)) MeasurableSet.of_discrete)

lemma prod_E (hp0 : 0 < p) (hp1 : p < 1) (hξ : IsPromotionNoise p K μJ P ξ) (B : ℕ → Set ℕ∞)
    (n : ℕ) : P (E p ξ x B n) = ∏ s ∈ Finset.range n, P (occ p ξ x (s + 1) ⁻¹' B s) := by
  haveI := hξ.isProbabilityMeasure
  induction n with
  | zero =>
    have : E p ξ x B 0 = Set.univ := by simp [E]
    simp [this]
  | succ n ih =>
    have : E p ξ x B (n + 1) = E p ξ x B n ∩ occ p ξ x (n + 1) ⁻¹' B n := by
      ext ω
      simp only [E, Finset.range_add_one, Finset.set_biInter_insert, Set.mem_inter_iff,
        Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq]
      tauto
    rw [this, key (x := x) hp0 hp1 hξ (n + 1) (by omega) _ (meas_E (x := x) hξ B n)
      (fun t => meas_E_inter_A (x := x) hξ B n t) _ (occ_amb (x := x) hξ _), ih, Finset.prod_range_succ,
      ← law_occ (x := x) hp0 hp1 hξ (n + 1) (by omega)]

lemma indep_occ (hp0 : 0 < p) (hp1 : p < 1) (hξ : IsPromotionNoise p K μJ P ξ) :
    iIndepFun (fun s : ℕ => occ p ξ x (s + 1)) P := by
  haveI := hξ.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  classical
  set n := S.sup id + 1 with hn
  have hSn : S ⊆ Finset.range n := fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  set B : ℕ → Set ℕ∞ := fun s => if s ∈ S then sets s else Set.univ with hB
  have h1 : (⋂ i ∈ S, occ p ξ x (i + 1) ⁻¹' sets i) = E p ξ x B n := by
    ext ω
    simp only [E, Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq, Finset.mem_range, hB]
    constructor
    · intro h i hi
      by_cases his : i ∈ S
      · simp only [if_pos his]; exact h i his
      · simp only [if_neg his, Set.mem_univ]
    · intro h i hi
      have := h i (Finset.mem_range.1 (hSn hi))
      simpa only [if_pos hi] using this
  rw [h1, prod_E hp0 hp1 hξ B n]
  rw [← Finset.prod_subset hSn (fun i _ hi => by
    simp only [hB, if_neg hi, Set.preimage_univ, measure_univ])]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  simp only [hB, if_pos hi]

end Main

end SkipListConc.Dev.L26

namespace SkipListConc

theorem chk_lemma_2_6 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K)
    {α Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μJ : Measure (ℕ → Fin K))
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hξ : IsPromotionNoise p K μJ P ξ) (x : α) :
    ∃ G : ℕ → Ω → ℕ∞,
      (∀ r : ℕ, 1 ≤ r → Measurable (G r) ∧
        ∀ m : ℕ, 1 ≤ m → P {ω | G r ω = m} = SennottDP.ResidualLife.geomTrials (p ^ r) m) ∧
      iIndepFun (fun r : {r : ℕ // 1 ≤ r} => G r) P ∧
      ∀ ω : Ω, ∀ ℓ : ℕ, 2 ≤ ℓ →
        hitTime p ξ x ℓ ω = 1 + ∑ r ∈ Finset.Icc 1 (ℓ - 1), G r ω := by
  refine ⟨Dev.L26.occ p ξ x, ?_, ?_, ?_⟩
  · intro r hr
    refine ⟨Dev.L26.occ_amb hξ r, fun m hm => ?_⟩
    have h := Dev.L26.law_occ (x := x) hp0 hp1 hξ r hr {(m : ℕ∞)}
    have e : {ω | Dev.L26.occ p ξ x r ω = (m : ℕ∞)} = Dev.L26.occ p ξ x r ⁻¹' {(m : ℕ∞)} := rfl
    rw [e, h, Dev.L26.PW_eq hp0 hp1 hξ r 0 m hr hm]
    simp [SennottDP.ResidualLife.geomTrials, hm]
  · have h := (Dev.L26.indep_occ (x := x) hp0 hp1 hξ).precomp
      (g := fun r : {r : ℕ // 1 ≤ r} => r.1 - 1) (fun a b hab => by
        apply Subtype.ext
        have := a.2; have := b.2
        simp only at hab; omega)
    have e : (fun r : {r : ℕ // 1 ≤ r} => Dev.L26.occ p ξ x (r.1 - 1 + 1)) =
        fun r : {r : ℕ // 1 ≤ r} => Dev.L26.occ p ξ x r.1 := by
      funext r
      rw [Nat.sub_add_cancel r.2]
    rw [← e]
    exact h
  · intro ω ℓ hℓ
    obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 2 := ⟨ℓ - 2, by omega⟩
    rw [Dev.L26.hit_eq_one_add ω (k + 2)]
    have e : k + 2 - 1 = k + 1 := by omega
    rw [e, ← Dev.L26.occ_sum ω (k + 1)]

end SkipListConc
end

theorem solution : type_of% @SkipListConc.chk_lemma_2_6 := @SkipListConc.chk_lemma_2_6
