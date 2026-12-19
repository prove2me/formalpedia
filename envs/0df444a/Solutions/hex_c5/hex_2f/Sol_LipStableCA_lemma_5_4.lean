-- Prove2me | solution 1 for LipStableCA.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:32:54.47782+00:00
-- url     : https://prove2.me/submissions/076d3e32-44ce-4027-812d-4cc4d42affbc

import Definitions.hex_61.hex_99.Def_LipStableCA_Mechanism
import Definitions.hex_3a.hex_25.Def_LipStableCA_IsLipschitz
import Definitions.hex_3f.hex_97.Def_LipStableCA_offerBundle
open MeasureTheory

open LipStableCA

private theorem valid_update {n m : ℕ} {v : Profile n m} (hv : IsProfile v) (i : Fin n)
    {u : Finset (Fin m) → ℝ} (hu : IsValuation u) : IsProfile (Function.update v i u) := by
  intro j
  by_cases h : j = i
  · simpa [h] using hu
  · simpa [h] using hv j

private theorem law_integral {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Mechanism n m Ω) {v : Profile n m} (hv : Measurable (M.alloc v))
    (f : Alloc n m → ℝ) : (∫ ω, f (M.alloc v ω) ∂μ) = ∑ T, M.law μ v T * f T := by
  rw [← integral_map hv.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro T _
  rw [smul_eq_mul, measureReal_def, Measure.map_apply hv (measurableSet_singleton _)]
  rfl

private theorem law_int {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → Alloc n m} (hA : Measurable A) (f : Alloc n m → ℝ) :
    Integrable (fun ω => f (A ω)) μ :=
  (integrable_map_measure (measurable_of_finite f).aestronglyMeasurable hA.aemeasurable).mp Integrable.of_finite

private theorem law_valid {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Mechanism n m Ω) {v : Profile n m} (hv : Measurable (M.alloc v)) :
    IsLaw (M.law μ v) := by
  refine ⟨fun _ => measureReal_nonneg, ?_⟩
  simpa using (law_integral μ M hv (fun _ => 1)).symm

private theorem emd_ge {n m : ℕ} {p q : Alloc n m → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (f g : Alloc n m → ℝ) (h : ∀ S T, f S + g T ≤ l1Dist S T) :
    (∑ S, p S * f S) + (∑ T, q T * g T) ≤ emd p q := by
  apply le_csInf
  · refine ⟨_, fun x => p x.1 * q x.2, ⟨fun x => mul_nonneg (hp.1 _) (hq.1 _), ?_, ?_⟩, rfl⟩
    · intro S; simp only [← Finset.mul_sum, hq.2, mul_one]
    · intro T; simp only [← Finset.sum_mul, hp.2, one_mul]
  · rintro _ ⟨γ, hγ, rfl⟩
    have hf : (∑ x : Alloc n m × Alloc n m, γ x * f x.1) = ∑ S, p S * f S := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.sum_mul, hγ.2.1]
    have hg : (∑ x : Alloc n m × Alloc n m, γ x * g x.2) = ∑ T, q T * g T := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [← Finset.sum_mul, hγ.2.2]
    rw [← hf, ← hg, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h _ _) (hγ.1 _)

private theorem ld_same {x : ℝ} (hx : 0 ≤ x) : ld x x = 0 := by
  rcases hx.eq_or_lt with h|h
  · simp [← h, ld]
  · simp [ld, h.ne', h]

private noncomputable def flat {m : ℕ} (t : ℝ) (Q : Finset (Fin m)) : ℝ := if Q = ∅ then 0 else t * t

private noncomputable def bump {m : ℕ} (t : ℝ) (j : Fin m) (Q : Finset (Fin m)) : ℝ :=
  flat t Q + if j ∈ Q then t else 0

private theorem valid_flat {m : ℕ} (t : ℝ) : IsValuation (flat (m := m) t) := by
  refine ⟨if_pos rfl, ?_⟩
  intro A B h
  by_cases ha : A = ∅
  · simp only [flat, if_pos ha]; split <;> nlinarith [sq_nonneg t]
  · have hb := Finset.nonempty_iff_ne_empty.mp ((Finset.nonempty_iff_ne_empty.mpr ha).mono h)
    simp [flat,ha,hb]

private theorem valid_bump {m : ℕ} {t : ℝ} (ht : 0 < t) (j : Fin m) : IsValuation (bump t j) := by
  constructor
  · change bump t j ∅ = 0
    simp [bump,flat]
  · intro A B h
    apply add_le_add ((valid_flat t).2 A B h)
    by_cases ha : j ∈ A
    · simp [ha,h ha]
    · rw [if_neg ha]
      split
      · exact ht.le
      · exact le_rfl

private theorem flat_dist {n m : ℕ} (v : Profile n m) (hv : IsProfile v) (i : Fin n) {t : ℝ} (ht : 0 < t)
    (j : Fin m) : profileDist (Function.update v i (flat t)) (Function.update v i (bump t j)) ≤
      ENNReal.ofReal (1 / t) := by
  rw [profileDist, Finset.sum_eq_single i]
  · apply iSup_le; intro B; apply iSup_le; intro hb
    simp only [Function.update_self, bump, flat, if_neg hb]
    by_cases hj : j ∈ B
    · rw [if_pos hj]
      have hp : 0 < t*t := by positivity
      have hp' : 0 < t*t + t := by positivity
      simp only [ld,hp.ne',false_and,if_false,hp,hp',and_self,if_true]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.log_div hp.ne' hp'.ne', abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (Real.log_le_log hp (le_add_of_nonneg_right ht.le))), ← Real.log_div hp'.ne' hp.ne']
      apply (Real.log_le_sub_one_of_pos (div_pos hp' hp)).trans
      apply le_of_eq
      field_simp
      <;> ring
    · rw [if_neg hj, add_zero, ld_same (by positivity)]
      exact bot_le
  · intro k _ hki
    apply le_antisymm _ bot_le
    apply iSup_le; intro B; apply iSup_le; intro _
    have hn := (hv k).2 ∅ B (Finset.empty_subset _)
    rw [(hv k).1] at hn
    simp [hki, ld_same hn]
  · simp

private theorem ic_update {n m : ℕ} {S : Profile n m → Alloc n m} {p : Profile n m → Fin n → ℝ}
    (hs : IsTruthful S p) {v : Profile n m} (hv : IsProfile v) (i : Fin n)
    {u w : Finset (Fin m) → ℝ} (hu : IsValuation u) (hw : IsValuation w) :
    u ((S (Function.update v i w)).1 i) - p (Function.update v i w) i ≤
      u ((S (Function.update v i u)).1 i) - p (Function.update v i u) i := by
  simpa using hs i _ w (valid_update hv i hu) hw

private theorem gain_bound {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Mechanism n m Ω) (hM : M.Measurable) (hUT : M.IsUT μ) {K : ℝ} (hK : IsLipschitz (M.law μ) K)
    (i : Fin n) (v : Profile n m) (hv : IsProfile v) {t : ℝ} (ht : 0 < t) (j : Fin m) :
    μ.real {ω | j ∈ (M.alloc (Function.update v i (bump t j)) ω).1 i ∧
      j ∉ (M.alloc (Function.update v i (flat t)) ω).1 i} ≤ |K| * (1/t) := by
  let u := Function.update v i (flat t)
  let w := Function.update v i (bump t j)
  have hu : IsProfile u := valid_update hv i (valid_flat t)
  have hw : IsProfile w := valid_update hv i (valid_bump ht j)
  let E := {ω | j ∈ (M.alloc w ω).1 i ∧ j ∉ (M.alloc u ω).1 i}
  have hE : MeasurableSet E := by
    have hs : MeasurableSet {T : Alloc n m | j ∈ T.1 i} := Set.toFinite _ |>.measurableSet
    exact ((hM w hw) hs).inter ((hM u hu) hs).compl
  let f := fun T : Alloc n m => incidence T i j
  have he : μ.real E = (∫ ω, f (M.alloc w ω) ∂μ) - (∫ ω, f (M.alloc u ω) ∂μ) := by
    rw [← integral_sub (law_int μ (hM w hw) f) (law_int μ (hM u hu) f), ← integral_indicator_one hE]
    apply integral_congr_ae
    filter_upwards [hUT] with ω hω
    have h₁ := ic_update hω hv i (valid_flat t) (valid_bump ht j)
    have h₂ := ic_update hω hv i (valid_bump ht j) (valid_flat t)
    change flat t ((M.alloc w ω).1 i) - M.pay w ω i ≤ flat t ((M.alloc u ω).1 i) - M.pay u ω i at h₁
    change bump t j ((M.alloc u ω).1 i) - M.pay u ω i ≤ bump t j ((M.alloc w ω).1 i) - M.pay w ω i at h₂
    by_cases a : j ∈ (M.alloc w ω).1 i <;> by_cases b : j ∈ (M.alloc u ω).1 i
    all_goals simp [Set.indicator, E, f, incidence, a, b]
    simp only [bump, if_neg a, if_pos b] at h₂
    linarith
  change μ.real E ≤ _
  rw [he, law_integral μ M (hM w hw) f, law_integral μ M (hM u hu) f]
  have hd : ∀ S T, -f S + f T ≤ l1Dist S T := by
    intro S T
    rw [neg_add_eq_sub]
    apply le_trans (le_abs_self _)
    rw [abs_sub_comm]
    unfold l1Dist
    apply le_trans _ (Finset.single_le_sum (f := fun k => ∑ l, |incidence S k l - incidence T k l|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun l => |incidence S i l - incidence T i l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hb := emd_ge (law_valid μ M (hM u hu)) (law_valid μ M (hM w hw)) (fun T => -f T) f hd
  simp only [mul_neg, Finset.sum_neg_distrib, neg_add_eq_sub] at hb
  have hdist : profileDist u w ≤ ENNReal.ofReal (1 / t) := flat_dist v hv i ht j
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  exact hb.trans ((hK _ _ hu hw (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdist)).trans
    (mul_le_mul (le_abs_self K) hreal ENNReal.toReal_nonneg (abs_nonneg _)))

private theorem rigid_seed {n m : ℕ} (S : Profile n m → Alloc n m) (p : Profile n m → Fin n → ℝ)
    (hs : IsTruthful S p) (i : Fin n) (v : Profile n m) (hv : IsProfile v)
    (good : ∀ N : ℕ, ∃ t : ℝ, (N : ℝ) < t ∧ ∀ j : Fin m,
      j ∈ (S (Function.update v i (bump t j))).1 i → j ∈ (S (Function.update v i (flat t))).1 i) :
    (offerBundle S i v ≠ ∅ → ∃ u₀, IsValuation u₀ ∧
      (S (Function.update v i u₀)).1 i = offerBundle S i v ∧
      ∀ u, IsValuation u → (S (Function.update v i u)).1 i ≠ ∅ →
        p (Function.update v i u₀) i ≤ p (Function.update v i u) i) ∧
    (∀ u, IsValuation u → IsStrictlyMonotone u →
      (S (Function.update v i u)).1 i = offerBundle S i v ∨ (S (Function.update v i u)).1 i = ∅) := by
  classical
  let B := offerBundle S i v
  let A := fun u => (S (Function.update v i u)).1 i
  let P := fun u => p (Function.update v i u) i
  have sub : ∀ u, IsValuation u → A u ⊆ B := by
    intro u hu j hj
    have hn : A u ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨j,hj⟩
    exact Finset.mem_biUnion.mpr ⟨A u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, u, hu, rfl⟩,hj⟩
  have att : ∀ j ∈ B, ∃ u, IsValuation u ∧ j ∈ A u := by
    intro j hj
    obtain ⟨Q,hQ,hjQ⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨u,hu,he⟩ := (Finset.mem_filter.mp hQ).2.2
    exact ⟨u,hu,by unfold A; rw [he]; exact hjQ⟩
  have core : B ≠ ∅ → ∃ u₀, IsValuation u₀ ∧ A u₀ = B ∧
      ∀ u, IsValuation u → A u ≠ ∅ → P u₀ ≤ P u := by
    intro hn
    let zero : Finset (Fin m) → ℝ := fun _ => 0
    have hzero : IsValuation zero := ⟨rfl,fun _ _ _ => le_rfl⟩
    have ev : ∀ᶠ N : ℕ in Filter.atTop, ∀ j ∈ B, ∃ u, IsValuation u ∧ j ∈ A u ∧ P u - P zero < (N : ℝ) := by
      apply Filter.eventually_all.mpr
      intro j
      by_cases hj : j ∈ B
      · obtain ⟨u,hu,hju⟩ := att j hj
        obtain ⟨N,hN⟩ := exists_nat_gt (P u - P zero)
        filter_upwards [Filter.eventually_ge_atTop N] with k hk
        exact fun _ => ⟨u,hu,hju,hN.trans_le (by exact_mod_cast hk)⟩
      · exact Filter.Eventually.of_forall (fun _ h => (hj h).elim)
    obtain ⟨N,hN⟩ := ev.exists
    obtain ⟨t,ht,hgood⟩ := good N
    have ht0 : 0 < t := lt_of_le_of_lt (by positivity) ht
    have hb : A (flat t) = B := by
      apply Finset.Subset.antisymm (sub _ (valid_flat t))
      intro j hj
      obtain ⟨u,hu,hju,hpu⟩ := hN j hj
      apply hgood j
      by_contra hnot
      have hnn : A u ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨j,hju⟩
      have hic : bump t j (A u) - P u ≤ bump t j (A (bump t j)) - P (bump t j) :=
        ic_update hs hv i (valid_bump ht0 j) hu
      have hp : 0 - P (bump t j) ≤ 0 - P zero := ic_update hs hv i hzero (valid_bump ht0 j)
      change j ∉ A (bump t j) at hnot
      simp only [bump, flat, if_neg hnn, if_pos hju, if_neg hnot, add_zero] at hic
      split at hic <;> nlinarith [sq_nonneg t]
    refine ⟨flat t,valid_flat t,hb,?_⟩
    intro u hu hnu
    have hic : flat t (A u) - P u ≤ flat t (A (flat t)) - P (flat t) := ic_update hs hv i (valid_flat t) hu
    rw [hb,flat,if_neg hnu,flat,if_neg hn] at hic
    linarith
  refine ⟨core, ?_⟩
  intro u hu hstrict
  change A u = B ∨ A u = ∅
  by_cases he : A u = ∅
  · exact Or.inr he
  left
  have hsub := sub u hu
  have hn : B ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ((Finset.nonempty_iff_ne_empty.mpr he).mono hsub)
  obtain ⟨w,hw,hew,hpw⟩ := core hn
  by_contra hne
  have hlt := hstrict _ _ (show A u ⊂ B from ⟨hsub,fun hb => hne (Finset.Subset.antisymm hsub hb)⟩)
  have hic : u (A w) - P w ≤ u (A u) - P u := ic_update hs hv i hu hw
  rw [hew] at hic
  linarith [hpw u hu he]

theorem solution {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Mechanism n m Ω) (hM : M.Measurable) (hUT : M.IsUT μ) (hLip : ∃ K, IsLipschitz (M.law μ) K)
    (i : Fin n) (v : Profile n m) (hv : IsProfile v) :
    ∀ᵐ ω ∂μ,
      (offerBundle (fun u => M.alloc u ω) i v ≠ ∅ →
        ∃ u₀, IsValuation u₀ ∧
          (M.alloc (Function.update v i u₀) ω).1 i = offerBundle (fun u => M.alloc u ω) i v ∧
          ∀ u, IsValuation u → (M.alloc (Function.update v i u) ω).1 i ≠ ∅ →
            M.pay (Function.update v i u₀) ω i ≤ M.pay (Function.update v i u) ω i) ∧
      (∀ u, IsValuation u → IsStrictlyMonotone u →
        (M.alloc (Function.update v i u) ω).1 i = offerBundle (fun u => M.alloc u ω) i v ∨
          (M.alloc (Function.update v i u) ω).1 i = ∅) := by
  obtain ⟨K,hK⟩ := hLip
  let E := fun (t : ℝ) (j : Fin m) => {ω | j ∈ (M.alloc (Function.update v i (bump t j)) ω).1 i ∧
    j ∉ (M.alloc (Function.update v i (flat t)) ω).1 i}
  have hg : ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ t : ℝ, (N : ℝ) < t ∧ ω ∉ ⋃ j, E t j := by
    rw [ae_all_iff]
    intro N
    rw [ae_iff, ← measureReal_eq_zero_iff]
    let F := {ω | ¬ ∃ t : ℝ, (N : ℝ) < t ∧ ω ∉ ⋃ j, E t j}
    change μ.real F = 0
    by_contra hn
    have hp : 0 < μ.real F := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
    obtain ⟨t,ht⟩ := exists_gt (max (N : ℝ) (m * |K| / μ.real F))
    have hN : (N : ℝ) < t := (le_max_left _ _).trans_lt ht
    have ht0 : 0 < t := (Nat.cast_nonneg N).trans_lt hN
    have hs : F ⊆ ⋃ j, E t j := fun ω hω => by
      by_contra h
      exact hω ⟨t,hN,h⟩
    have hle := (measureReal_mono (μ := μ) hs).trans ((measureReal_iUnion_fintype_le (μ := μ) (E t)).trans
      (Finset.sum_le_sum (fun j _ => gain_bound μ M hM hUT hK i v hv ht0 j)))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← mul_div_assoc,
      mul_one, le_div_iff₀ ht0] at hle
    have hlt := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt ht)
    linarith
  filter_upwards [hUT,hg] with ω hω hgω
  apply rigid_seed _ _ hω i v hv
  intro N
  obtain ⟨t,ht,hg'⟩ := hgω N
  refine ⟨t,ht,?_⟩
  intro j hj
  by_contra hn
  exact hg' (Set.mem_iUnion.mpr ⟨j,hj,hn⟩)
