-- Prove2me | solution 1 for PowerOfDUniversality.Fluid.proposition_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:08:33.7964+00:00
-- url     : https://prove2.me/submissions/ceefa98a-ae9f-45c3-b55a-b73f7da4743c

import Mathlib
import Definitions.hex_57.hex_23.Def_PowerOfDUniversality_Fluid_Model

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Fluid.SampAux

open PowerOfDUniversality.Fluid

/-- The uniform law on `[0,1]`. -/
noncomputable abbrev unif : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure unif := ⟨by simp⟩

/-- Rank of coordinate `i` of `v`, ties broken by the index. -/
noncomputable def rk {N : ℕ} (v : Fin N → ℝ) (i : Fin N) : ℕ :=
  (Finset.univ.filter (fun i' => v i' < v i ∨ (v i' = v i ∧ i' < i))).card

/-- The set of coordinates of rank `< d`. -/
noncomputable def Wset {N : ℕ} (d : ℕ) (v : Fin N → ℝ) : Finset (Fin N) :=
  Finset.univ.filter (fun i => rk v i < d)

lemma rk_eq_of_inj {N : ℕ} {v : Fin N → ℝ} (hv : Function.Injective v) (i : Fin N) :
    rk v i = (Finset.univ.filter (fun i' => v i' < v i)).card := by
  unfold rk
  congr 1
  apply Finset.filter_congr
  intro i' _
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact h
    · exact absurd (hv h1 ▸ h2) (lt_irrefl _)
  · exact Or.inl

lemma rk_lt_rk {N : ℕ} {v : Fin N → ℝ} (hv : Function.Injective v) {i j : Fin N}
    (h : v i < v j) : rk v i < rk v j := by
  rw [rk_eq_of_inj hv, rk_eq_of_inj hv]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i, by simp [h], by simp⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.trans h

lemma rk_injective {N : ℕ} {v : Fin N → ℝ} (hv : Function.Injective v) :
    Function.Injective (rk v) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne (hv.ne hne) with h | h
  · exact absurd hij (rk_lt_rk hv h).ne
  · exact absurd hij (rk_lt_rk hv h).ne'

lemma rk_lt_N {N : ℕ} (v : Fin N → ℝ) (i : Fin N) : rk v i < N := by
  unfold rk
  calc _ < (Finset.univ : Finset (Fin N)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
        exact ⟨i, Finset.mem_univ _, by simp⟩
    _ = N := by simp

lemma image_rk {N : ℕ} {v : Fin N → ℝ} (hv : Function.Injective v) :
    Finset.univ.image (rk v) = Finset.range N := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (rk_lt_N v i)
  · rw [Finset.card_image_of_injective _ (rk_injective hv)]
    simp

lemma card_Wset {N d : ℕ} (hdN : d ≤ N) {v : Fin N → ℝ} (hv : Function.Injective v) :
    (Wset d v).card = d := by
  have h1 : (Wset d v).image (rk v) = Finset.range d := by
    ext x
    simp only [Wset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      have : x ∈ Finset.univ.image (rk v) := by
        rw [image_rk hv]; exact Finset.mem_range.mpr (by omega)
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp this
      exact ⟨i, hx, rfl⟩
  rw [← Finset.card_image_of_injective _ (rk_injective hv), h1, Finset.card_range]

lemma rk_comp {N : ℕ} {v : Fin N → ℝ} (hv : Function.Injective v) (σ : Equiv.Perm (Fin N))
    (i : Fin N) : rk (v ∘ σ) i = rk v (σ i) := by
  rw [rk_eq_of_inj (hv.comp σ.injective), rk_eq_of_inj hv]
  apply Finset.card_bij (fun i' _ => σ i')
  · intro i' hi'
    simpa using hi'
  · intro a _ b _ h; exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, by simp⟩
    simpa using hj

lemma Wset_comp {N d : ℕ} {v : Fin N → ℝ} (hv : Function.Injective v) (σ : Equiv.Perm (Fin N)) :
    Wset d (v ∘ σ) = (Wset d v).map σ.symm.toEmbedding := by
  ext i
  simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
    Equiv.symm_symm]
  rw [rk_comp hv]

/-- The event `E_T`: injective labels whose `d` lowest-ranked coordinates are exactly `T`. -/
def ET {N : ℕ} (d : ℕ) (T : Finset (Fin N)) : Set (Fin N → ℝ) :=
  {v | Function.Injective v ∧ Wset d v = T}

lemma measurable_rk {N : ℕ} (i : Fin N) : Measurable (fun v : Fin N → ℝ => rk v i) := by
  classical
  have : (fun v : Fin N → ℝ => rk v i) = fun v => ∑ i' : Fin N,
      (if v i' < v i ∨ (v i' = v i ∧ i' < i) then 1 else 0) := by
    funext v; unfold rk; rw [Finset.card_filter]
  rw [this]
  refine Finset.measurable_sum _ (fun i' _ => Measurable.ite ?_ measurable_const measurable_const)
  refine (measurableSet_lt (measurable_pi_apply i') (measurable_pi_apply i)).union ?_
  exact (measurableSet_eq_fun (measurable_pi_apply i') (measurable_pi_apply i)).inter
    (MeasurableSet.const _)

lemma measurableSet_injective {N : ℕ} :
    MeasurableSet {v : Fin N → ℝ | Function.Injective v} := by
  have : {v : Fin N → ℝ | Function.Injective v} =
      ⋂ i : Fin N, ⋂ j : Fin N, {v | v i = v j → i = j} := by
    ext v; simp [Function.Injective]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases h : i = j
  · simp [h]
  · have : {v : Fin N → ℝ | v i = v j → i = j} = {v | v i = v j}ᶜ := by
      ext v; simp [h]
    rw [this]
    exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

lemma measurableSet_ET {N : ℕ} (d : ℕ) (T : Finset (Fin N)) : MeasurableSet (ET d T) := by
  have : ET d T = {v | Function.Injective v} ∩ ⋂ i : Fin N, {v | rk v i < d ↔ i ∈ T} := by
    ext v
    simp only [ET, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i => ?_⟩
      rw [← h2]; simp [Wset]
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      ext i; simp [Wset, h2 i]
  rw [this]
  refine measurableSet_injective.inter (MeasurableSet.iInter fun i => ?_)
  by_cases hi : i ∈ T
  · simp only [hi, iff_true]
    exact measurableSet_lt (measurable_rk i) measurable_const
  · simp only [hi, iff_false]
    exact (measurableSet_lt (measurable_rk i) measurable_const).compl

/-- The product law of `N` i.i.d. uniforms. -/
noncomputable abbrev muN (N : ℕ) : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N => unif)

lemma ae_injective (N : ℕ) : muN N {v | ¬ Function.Injective v} = 0 := by
  have hsub : {v : Fin N → ℝ | ¬ Function.Injective v} ⊆
      ⋃ i : Fin N, ⋃ j : Fin N, ⋃ (_ : i ≠ j), {v | v i = v j} := by
    intro v hv
    simp only [Function.Injective, not_forall, Set.mem_setOf_eq] at hv
    obtain ⟨i, j, h1, h2⟩ := hv
    simp only [Set.mem_iUnion]
    exact ⟨i, j, h2, h1⟩
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_
  have hind : iIndepFun (fun (k : Fin N) (v : Fin N → ℝ) => v k) (muN N) :=
    iIndepFun_pi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id.aemeasurable)
  have hij' := (hind.indepFun hij)
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable] at hij'
  have hev : ∀ k : Fin N, (muN N).map (fun v => v k) = unif := fun k =>
    (measurePreserving_eval (fun _ : Fin N => unif) k).map_eq
  rw [hev, hev] at hij'
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_diagonal
  have : {v : Fin N → ℝ | v i = v j} = (fun v => (v i, v j)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
  rw [this, ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hdiag,
    hij', Measure.prod_apply hdiag]
  simp only [Set.preimage_setOf_eq]
  have : ∀ x : ℝ, unif {y | x = y} = 0 := fun x => by
    have : {y : ℝ | x = y} = {x} := by ext; simp [eq_comm]
    rw [this]; exact measure_singleton x
  simp [this]

lemma piCongrLeft_eq {N : ℕ} (σ : Equiv.Perm (Fin N)) (g : Fin N → ℝ) :
    (MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) σ) g = g ∘ σ.symm := by
  funext a
  obtain ⟨b, rfl⟩ := σ.surjective a
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_apply]

lemma muN_ET_perm {N : ℕ} (d : ℕ) (T : Finset (Fin N)) (σ : Equiv.Perm (Fin N)) :
    muN N (ET d (T.map σ.symm.toEmbedding)) = muN N (ET d T) := by
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin N => unif) σ
  have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) σ) ⁻¹' (ET d T) =
      ET d (T.map σ.symm.toEmbedding) := by
    ext g
    simp only [Set.mem_preimage, piCongrLeft_eq, ET, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have hg : Function.Injective g := by
        have := h1.comp σ.injective
        simpa [Function.comp_def] using this
      refine ⟨hg, ?_⟩
      rw [Wset_comp hg] at h2
      rw [← h2]; ext x; simp
    · rintro ⟨h1, h2⟩
      refine ⟨h1.comp σ.symm.injective, ?_⟩
      rw [Wset_comp h1, h2]; ext x; simp
  have := hmp.measure_preimage_equiv (ET d T)
  rw [hpre] at this
  exact this

lemma exists_perm_map {N : ℕ} (T T' : Finset (Fin N)) (h : T.card = T'.card) :
    ∃ σ : Equiv.Perm (Fin N), T.map σ.toEmbedding = T' := by
  classical
  have h1 : Fintype.card {x // x ∈ T} = Fintype.card {x // x ∈ T'} := by simp [h]
  have h2 : Fintype.card {x // ¬ x ∈ T} = Fintype.card {x // ¬ x ∈ T'} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]; simp [h]
  refine ⟨Equiv.subtypeCongr (Fintype.equivOfCardEq h1) (Fintype.equivOfCardEq h2), ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    have : (Equiv.subtypeCongr (Fintype.equivOfCardEq h1) (Fintype.equivOfCardEq h2)) x =
        ((Fintype.equivOfCardEq h1) ⟨x, hx⟩ : Fin N) := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl, hx]
    simp only [Equiv.toEmbedding_apply]
    rw [this]
    exact ((Fintype.equivOfCardEq h1) ⟨x, hx⟩).2
  · simp [h]

lemma muN_ET_eq {N d : ℕ} (T T' : Finset (Fin N)) (h : T.card = T'.card) :
    muN N (ET d T) = muN N (ET d T') := by
  obtain ⟨σ, hσ⟩ := exists_perm_map T' T h.symm
  rw [← muN_ET_perm d T' σ.symm]
  simp only [Equiv.symm_symm]
  rw [hσ]

lemma iUnion_ET {N d : ℕ} (hdN : d ≤ N) :
    (⋃ T ∈ Finset.powersetCard d (Finset.univ : Finset (Fin N)), ET d T) =
      {v : Fin N → ℝ | Function.Injective v} := by
  ext v
  simp only [Set.mem_iUnion, ET, Set.mem_setOf_eq, Finset.mem_powersetCard, exists_prop]
  constructor
  · rintro ⟨T, _, hv, _⟩; exact hv
  · intro hv
    exact ⟨Wset d v, ⟨Finset.subset_univ _, card_Wset hdN hv⟩, hv, rfl⟩

lemma muN_injective (N : ℕ) : muN N {v | Function.Injective v} = 1 := by
  have h := ae_injective N
  have : {v : Fin N → ℝ | ¬ Function.Injective v} = {v | Function.Injective v}ᶜ := rfl
  rw [this, measure_compl measurableSet_injective (measure_ne_top _ _), measure_univ] at h
  have hle : muN N {v | Function.Injective v} ≤ 1 := prob_le_one
  rcases eq_or_lt_of_le hle with h' | h'
  · exact h'
  · exfalso
    have : (1 : ℝ≥0∞) - muN N {v | Function.Injective v} ≠ 0 := by
      rw [ne_eq, tsub_eq_zero_iff_le, not_le]; exact h'
    exact this h

lemma choose_mul_muN_ET {N d : ℕ} (hdN : d ≤ N) (T : Finset (Fin N)) (hT : T.card = d) :
    (N.choose d : ℝ≥0∞) * muN N (ET d T) = 1 := by
  have hdisj : Set.PairwiseDisjoint
      ((Finset.powersetCard d (Finset.univ : Finset (Fin N)) : Set (Finset (Fin N))))
      (fun T => ET d T) := by
    intro T1 _ T2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro v ⟨_, h1⟩ ⟨_, h2⟩
    exact hne (h1.symm.trans h2)
  have hsum := measure_biUnion_finset (μ := muN N) hdisj (fun T _ => measurableSet_ET d T)
  rw [iUnion_ET hdN, muN_injective] at hsum
  rw [hsum, Finset.sum_congr rfl (fun T' hT' => muN_ET_eq (d := d) T' T (by
    rw [(Finset.mem_powersetCard.mp hT').2, hT])), Finset.sum_const, Finset.card_powersetCard]
  simp

lemma descFactorial_mul_pow_le (m N : ℕ) (hmN : m ≤ N) (d : ℕ) :
    m.descFactorial d * N ^ d ≤ N.descFactorial d * m ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h2 : (m - d) * N ≤ (N - d) * m := by
      rcases le_or_gt m d with h | h
      · rw [Nat.sub_eq_zero_of_le h]; simp
      · have : (m - d) * N + d * N = m * N := by
          rw [← Nat.add_mul, Nat.sub_add_cancel h.le]
        have h' : (N - d) * m + d * m = N * m := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have : d * m ≤ d * N := Nat.mul_le_mul_left d hmN
        nlinarith
    calc (m - d) * m.descFactorial d * (N ^ d * N)
        = (m.descFactorial d * N ^ d) * ((m - d) * N) := by ring
      _ ≤ (N.descFactorial d * m ^ d) * ((N - d) * m) := Nat.mul_le_mul ih h2
      _ = (N - d) * N.descFactorial d * (m ^ d * m) := by ring

lemma choose_ratio_le (m N d : ℕ) (hmN : m ≤ N) (hdN : d ≤ N) (hN : 0 < N) :
    (m.choose d : ℝ) / N.choose d ≤ ((m : ℝ) / N) ^ d := by
  have hc : (0 : ℝ) < N.choose d := by exact_mod_cast Nat.choose_pos hdN
  rw [div_pow, div_le_div_iff₀ hc (by positivity)]
  have h1 := descFactorial_mul_pow_le m N hmN d
  have hm := Nat.descFactorial_eq_factorial_mul_choose m d
  have hN' := Nat.descFactorial_eq_factorial_mul_choose N d
  rw [hm, hN'] at h1
  have hf : 0 < d.factorial := Nat.factorial_pos d
  have h2 : m.choose d * N ^ d ≤ N.choose d * m ^ d := by
    have : d.factorial * (m.choose d * N ^ d) ≤ d.factorial * (N.choose d * m ^ d) := by
      calc d.factorial * (m.choose d * N ^ d) = d.factorial * m.choose d * N ^ d := by ring
        _ ≤ d.factorial * N.choose d * m ^ d := h1
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left this hf
  have h3 : ((m.choose d * N ^ d : ℕ) : ℝ) ≤ ((N.choose d * m ^ d : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h3
  linarith

/-- **Core sampling bound.** Under i.i.d. uniform labels, the probability that none of the first
`m` coordinates is among the `d` lowest-ranked ones is at most `((N - m)/N)^d`. -/
lemma muN_avoid_le {N d m : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) (hm : m ≤ N) :
    muN N {v | ∀ i : Fin N, (i : ℕ) < m → d ≤ rk v i} ≤
      ENNReal.ofReal ((((N - m : ℕ) : ℝ) / N) ^ d) := by
  have hN : 0 < N := by omega
  obtain ⟨T0, hT0⟩ : ∃ T0 : Finset (Fin N), T0.card = d := by
    obtain ⟨T0, _, h⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
      (n := d) (by simpa using hdN)
    exact ⟨T0, h⟩
  set c := muN N (ET d T0) with hc
  set F := Finset.powersetCard d (Finset.univ.filter (fun i : Fin N => m ≤ (i : ℕ))) with hF
  have hsub : {v : Fin N → ℝ | ∀ i : Fin N, (i : ℕ) < m → d ≤ rk v i} ⊆
      {v | ¬ Function.Injective v} ∪ ⋃ T ∈ F, ET d T := by
    intro v hv
    by_cases hinj : Function.Injective v
    · right
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨Wset d v, ?_, hinj, rfl⟩
      rw [hF, Finset.mem_powersetCard]
      refine ⟨?_, card_Wset hdN hinj⟩
      intro i hi
      simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra h
      push Not at h
      exact absurd (hv i h) (not_le.mpr hi)
    · left; exact hinj
  have hFc : F.card = (N - m).choose d := by
    rw [hF, Finset.card_powersetCard]
    congr 1
    have : (Finset.univ.filter (fun i : Fin N => m ≤ (i : ℕ))).map Fin.valEmbedding =
        Finset.Ico m N := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_Ico]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i.2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
    rw [← Finset.card_map, this, Nat.card_Ico]
  calc muN N {v | ∀ i : Fin N, (i : ℕ) < m → d ≤ rk v i}
      ≤ muN N {v | ¬ Function.Injective v} + muN N (⋃ T ∈ F, ET d T) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ 0 + ∑ T ∈ F, muN N (ET d T) := by
        rw [ae_injective]; gcongr; exact measure_biUnion_finset_le _ _
    _ = ((N - m).choose d : ℝ≥0∞) * c := by
        rw [zero_add, Finset.sum_congr rfl (fun T hT => muN_ET_eq (d := d) T T0 (by
          rw [(Finset.mem_powersetCard.mp hT).2, hT0])), Finset.sum_const, hFc, nsmul_eq_mul]
    _ = ENNReal.ofReal (((N - m).choose d : ℝ) / N.choose d) := by
        have h1 := choose_mul_muN_ET hdN T0 hT0
        have hpos : (N.choose d : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos hdN).ne'
        have hc' : c = (N.choose d : ℝ≥0∞)⁻¹ := by
          rw [← hc] at h1
          exact (ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h1))
        rw [hc', ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.choose_pos hdN), div_eq_mul_inv]
        simp
    _ ≤ ENNReal.ofReal ((((N - m : ℕ) : ℝ) / N) ^ d) :=
        ENNReal.ofReal_le_ofReal (choose_ratio_le _ _ _ (by omega) hdN hN)

/-! ### Labels of a mark -/

/-- The labels `u (c + 3)`, `c = 1, …, N`, as a vector indexed by `Fin N`. -/
def labels (N : ℕ) (u : ℕ → ℝ) : Fin N → ℝ := fun i => u ((i : ℕ) + 4)

lemma labelRank_eq (N : ℕ) (u : ℕ → ℝ) (i : Fin N) :
    labelRank N u ((i : ℕ) + 1) = rk (labels N u) i := by
  classical
  have h4 : ∀ x : ℕ, x + 1 + 3 = x + 4 := fun x => by omega
  unfold labelRank rk labels
  symm
  apply Finset.card_bij (fun (i' : Fin N) _ => ((i' : ℕ) + 1 : ℕ))
  · intro i' hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rw [h4 (i' : ℕ), h4 (i : ℕ)]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rcases hi' with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, by have := Fin.lt_def.mp h2; omega⟩
  · intro a _ b _ h; exact Fin.ext (by omega)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_Icc] at hc
    rw [h4 (i : ℕ)] at hc
    obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
    refine ⟨⟨c - 1, by omega⟩, ?_, by simp; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hc' : c - 1 + 4 = c + 3 := by omega
    rw [hc']
    rcases hc3 with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, by rw [Fin.lt_def]; show c - 1 < (i : ℕ); omega⟩

/-- The avoid event: none of the first `m` labels is among the `d` lowest-ranked ones. -/
def Avoid (N d m : ℕ) : Set (Fin N → ℝ) := {v | ∀ i : Fin N, (i : ℕ) < m → d ≤ rk v i}

lemma measurableSet_Avoid (N d m : ℕ) : MeasurableSet (Avoid N d m) := by
  have : Avoid N d m = ⋂ i : Fin N, {v | (i : ℕ) < m → d ≤ rk v i} := by
    ext v; simp [Avoid]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : (i : ℕ) < m
  · simp only [hi, true_implies]
    exact measurableSet_le measurable_const (measurable_rk i)
  · simp [hi]

lemma labels_mem_Avoid {N d m : ℕ} {u : ℕ → ℝ} (h : m < sampledMin N d u) :
    labels N u ∈ Avoid N d m := by
  intro i hi
  by_contra hlt
  push Not at hlt
  have hmem : (i : ℕ) + 1 ∈ {c : ℕ | 1 ≤ c ∧ c ≤ N ∧ labelRank N u c < d} :=
    ⟨by omega, by omega, by rw [labelRank_eq]; exact hlt⟩
  have := Nat.sInf_le hmem
  unfold sampledMin at h
  omega

lemma differ_imp {N n d j : ℕ} {Q Q' : ℕ →₀ ℕ} {u : ℕ → ℝ}
    (h : jsqd N d j Q u ≠ jsqnd N n d j Q' u) : n + 1 < sampledMin N d u := by
  unfold jsqd jsqnd at h
  by_contra hc
  push Not at hc
  simp [hc] at h

/-! ### Measurability of clock and arrival counts on the mark space -/

lemma sSup_eq_iSup_ite (p : ℕ → Prop) [DecidablePred p] :
    sSup {i | p i} = ⨆ i, (if p i then i else 0) := by
  set f : ℕ → ℕ := fun i => if p i then i else 0 with hf
  by_cases hb : BddAbove {i | p i}
  · obtain ⟨B, hB⟩ := hb
    have hbf : BddAbove (Set.range f) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨i, rfl⟩
      simp only [hf]; split_ifs with h
      · exact hB h
      · exact Nat.zero_le _
    apply le_antisymm
    · apply csSup_le'
      intro i hi
      have : f i = i := by simp [hf, show p i from hi]
      rw [← this]; exact le_ciSup hbf i
    · apply ciSup_le
      intro i
      simp only [hf]
      split_ifs with h
      · exact le_csSup ⟨B, hB⟩ h
      · exact Nat.zero_le _
  · have hbf : ¬ BddAbove (Set.range f) := by
      intro ⟨B, hB⟩
      apply hb
      refine ⟨B, fun i hi => ?_⟩
      have : f i = i := by simp [hf, show p i from hi]
      rw [← this]; exact hB ⟨i, rfl⟩
    rw [csSup_of_not_bddAbove hb, iSup, csSup_of_not_bddAbove hbf]

lemma measurable_sSup_nat {X : Type*} [MeasurableSpace X] (p : X → ℕ → Prop)
    (hp : ∀ i, MeasurableSet {x | p x i}) : Measurable (fun x => sSup {i | p x i}) := by
  classical
  have : (fun x => sSup {i | p x i}) = fun x => ⨆ i, (if p x i then i else 0) := by
    funext x; exact sSup_eq_iSup_ite (p x)
  rw [this]
  exact Measurable.iSup fun i => Measurable.ite (hp i) measurable_const measurable_const

lemma renewalCount_toNat (X : ℕ → ℝ) (t : ℝ) :
    (BellWilliams2001.ThresholdPolicy.renewalCount X t).toNat = sSup {n | X n ≤ t} := by
  unfold BellWilliams2001.ThresholdPolicy.renewalCount
  by_cases hb : BddAbove {n | X n ≤ t}
  · have key : (⨆ (n : ℕ) (_ : X n ≤ t), (n : ℕ∞)) = ((sSup {n | X n ≤ t} : ℕ) : ℕ∞) := by
      apply le_antisymm
      · apply iSup₂_le
        intro n hn
        exact_mod_cast le_csSup hb hn
      · rcases Set.eq_empty_or_nonempty {n | X n ≤ t} with he | hne
        · rw [he, csSup_empty]; simp
        · exact le_iSup₂_of_le (sSup {n | X n ≤ t}) (Nat.sSup_mem hne hb) le_rfl
    rw [key, ENat.toNat_natCast]
  · rw [csSup_of_not_bddAbove hb, csSup_empty]
    have : (⨆ (n : ℕ) (_ : X n ≤ t), (n : ℕ∞)) = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro m
      have : ¬ ∀ n, X n ≤ t → n ≤ m := fun h => hb ⟨m, h⟩
      push Not at this
      obtain ⟨n, hn, hmn⟩ := this
      exact le_iSup₂_of_le n hn (by exact_mod_cast hmn.le)
    rw [this]; rfl

lemma eventCount_congr {x y : ℕ → ℕ → ℝ} (h : ∀ j, x j 0 = y j 0) (T : ℝ) :
    eventCount x T = eventCount y T := by
  unfold eventCount
  have : (fun j => x j 0) = fun j => y j 0 := funext h
  rw [this]

lemma measurable_eventCount (T : ℝ) : Measurable (fun x : ℕ → ℕ → ℝ => eventCount x T) := by
  have : (fun x : ℕ → ℕ → ℝ => eventCount x T) = fun x =>
      sSup {n | BellWilliams2001.ThresholdPolicy.partialSum (fun j => x j 0) n ≤ T} := by
    funext x; unfold eventCount; exact renewalCount_toNat _ _
  rw [this]
  apply measurable_sSup_nat
  intro n
  refine measurableSet_le ?_ measurable_const
  unfold BellWilliams2001.ThresholdPolicy.partialSum
  exact Finset.measurable_sum _ (fun i _ => (measurable_pi_apply 0).comp (measurable_pi_apply i))

/-- The number of arrivals among the events in `[0, T]`, as a function of the marks. -/
noncomputable def arrX (N : ℕ) (lam T : ℝ) (x : ℕ → ℕ → ℝ) : ℕ := by
  classical
  exact ((Finset.range (eventCount x T)).filter (fun k => IsArrival N lam (x (k + 1)))).card

lemma measurableSet_isArrival (N : ℕ) (lam : ℝ) (k : ℕ) :
    MeasurableSet {x : ℕ → ℕ → ℝ | IsArrival N lam (x (k + 1))} :=
  measurableSet_lt (measurable_const.mul
    ((measurable_pi_apply 1).comp (measurable_pi_apply (k + 1)))) measurable_const

lemma measurable_arrX (N : ℕ) (lam T : ℝ) : Measurable (arrX N lam T) := by
  classical
  have : arrX N lam T = (fun p : (ℕ → ℕ → ℝ) × ℕ =>
      ∑ k ∈ Finset.range p.2, (if IsArrival N lam (p.1 (k + 1)) then (1 : ℕ) else 0)) ∘
      (fun x => (x, eventCount x T)) := by
    funext x; simp only [arrX, Function.comp_apply, Finset.card_filter]
  rw [this]
  refine Measurable.comp ?_ (measurable_id.prodMk (measurable_eventCount T))
  apply measurable_from_prod_countable_left
  intro c
  dsimp only
  exact Finset.measurable_sum (M := ℕ) _ (fun k _ => Measurable.ite (measurableSet_isArrival N lam k)
    measurable_const measurable_const)

lemma arrX_congr {N : ℕ} {lam T : ℝ} {x y : ℕ → ℕ → ℝ} (h0 : ∀ j, x j 0 = y j 0)
    (h1 : ∀ j, x j 1 = y j 1) : arrX N lam T x = arrX N lam T y := by
  classical
  unfold arrX
  rw [eventCount_congr h0]
  congr 1
  apply Finset.filter_congr
  intro k _
  unfold IsArrival
  rw [h1]

/-! ### Proposition 3.6 -/

theorem prop36 (N : ℕ) (hN : 1 ≤ N) (b : ℕ∞) (lam : ℝ)
    (n d : ℕ) (hn : n ≤ N) (hd1 : 1 ≤ d) (hdN : d ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (sys₁ sys₂ : System P N b lam)
    (T : ℝ) (M : ℝ) (hM : 0 < M) (a : ℕ) :
    P {ω | M ≤ (sys₁.diffDecisions sys₂ (jsqd N d) (jsqnd N n d) ω T : ℝ) ∧
        sys₁.arrivals ω T = a}
      ≤ ENNReal.ofReal ((a : ℝ) / M * (1 - (n : ℝ) / N) ^ d) *
          P {ω | sys₁.arrivals ω T = a} := by
  classical
  set m := min (n + 1) N with hm
  -- restricted clock/arrival marks
  let Φ1 : Ω → ℕ → ℕ → ℝ := fun ω j r => if r ≤ 1 then sys₁.ξ j r ω else 0
  have hΦ1m : Measurable Φ1 := by
    refine measurable_pi_lambda _ (fun j => measurable_pi_lambda _ (fun r => ?_))
    by_cases hr : r ≤ 1
    · simp only [Φ1, hr, if_true]; exact sys₁.measurable_ξ j r
    · simp only [Φ1, hr, if_false]; exact measurable_const
  have hcnt : ∀ ω, sys₁.count ω T = eventCount (Φ1 ω) T := fun ω =>
    eventCount_congr (fun j => by simp [Φ1, System.marks]) T
  have harr : ∀ ω, sys₁.arrivals ω T = arrX N lam T (Φ1 ω) := fun ω => by
    have : sys₁.arrivals ω T = arrX N lam T (sys₁.marks ω) := rfl
    rw [this]
    exact arrX_congr (fun j => by simp [Φ1, System.marks]) (fun j => by simp [Φ1, System.marks])
  -- label vectors
  let V : ℕ → Ω → Fin N → ℝ := fun k ω i => sys₁.ξ (k + 1) ((i : ℕ) + 4) ω
  have hVm : ∀ k, Measurable (V k) := fun k =>
    measurable_pi_lambda _ (fun i => sys₁.measurable_ξ _ _)
  have hVlaw : ∀ k, P.map (V k) = muN N := by
    intro k
    have hg : Function.Injective (fun i : Fin N => ((k + 1, (i : ℕ) + 4) : ℕ × ℕ)) := by
      intro x y h
      simp only [Prod.mk.injEq] at h
      exact Fin.ext (by omega)
    have hiid := sys₁.iIndep_ξ.precomp hg
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (sys₁.measurable_ξ _ _).aemeasurable)] at hiid
    have hl : ∀ i : Fin N, P.map (sys₁.ξ (k + 1) ((i : ℕ) + 4)) = unif := fun i =>
      sys₁.law_mark _ _ (by omega)
    simp only [Function.comp_apply] at hiid
    rw [show V k = fun ω (i : Fin N) => sys₁.ξ (k + 1) ((i : ℕ) + 4) ω from rfl, hiid]
    simp only [hl]
  -- independence of the two groups of marks
  let mξ : ℕ × ℕ → MeasurableSpace Ω := fun p =>
    MeasurableSpace.comap (fun ω => sys₁.ξ p.1 p.2 ω) inferInstance
  have hI : iIndep mξ P := (iIndepFun_iff_iIndep _ _ _).mp sys₁.iIndep_ξ
  have hle : ∀ p, mξ p ≤ ‹MeasurableSpace Ω› := fun p => (sys₁.measurable_ξ p.1 p.2).comap_le
  have hindep : ∀ k, Indep (⨆ p ∈ {p : ℕ × ℕ | p.2 ≤ 1}, mξ p)
      (⨆ p ∈ {p : ℕ × ℕ | p.1 = k + 1 ∧ 4 ≤ p.2}, mξ p) P := by
    intro k
    apply indep_iSup_of_disjoint hle hI
    rw [Set.disjoint_left]
    rintro p h1 ⟨_, h2⟩
    simp only [Set.mem_setOf_eq] at h1
    omega
  have hΦ1F : Measurable[⨆ p ∈ {p : ℕ × ℕ | p.2 ≤ 1}, mξ p] Φ1 := by
    let _ : MeasurableSpace Ω := ⨆ p ∈ {p : ℕ × ℕ | p.2 ≤ 1}, mξ p
    refine measurable_pi_lambda _ (fun j => measurable_pi_lambda _ (fun r => ?_))
    by_cases hr : r ≤ 1
    · simp only [Φ1, hr, if_true]
      exact measurable_iff_comap_le.mpr
        (le_iSup₂_of_le (f := fun p (_ : p ∈ {p : ℕ × ℕ | p.2 ≤ 1}) => mξ p) (j, r) hr le_rfl)
    · simp only [Φ1, hr, if_false]; exact measurable_const
  have hVF : ∀ k, Measurable[⨆ p ∈ {p : ℕ × ℕ | p.1 = k + 1 ∧ 4 ≤ p.2}, mξ p] (V k) := by
    intro k
    let _ : MeasurableSpace Ω := ⨆ p ∈ {p : ℕ × ℕ | p.1 = k + 1 ∧ 4 ≤ p.2}, mξ p
    refine measurable_pi_lambda _ (fun i => ?_)
    exact measurable_iff_comap_le.mpr
      (le_iSup₂_of_le (f := fun p (_ : p ∈ {p : ℕ × ℕ | p.1 = k + 1 ∧ 4 ≤ p.2}) => mξ p)
        (k + 1, (i : ℕ) + 4) ⟨rfl, by omega⟩ le_rfl)
  -- the events
  let G : ℕ → Set (ℕ → ℕ → ℝ) := fun k =>
    {x | k < eventCount x T ∧ IsArrival N lam (x (k + 1)) ∧ arrX N lam T x = a}
  have hGm : ∀ k, MeasurableSet (G k) := by
    intro k
    refine (measurableSet_lt measurable_const (measurable_eventCount T)).inter
      ((measurableSet_isArrival N lam k).inter ?_)
    exact measurable_arrX N lam T (measurableSet_singleton a)
  let H : ℕ → Set Ω := fun k => Φ1 ⁻¹' G k ∩ V k ⁻¹' Avoid N d m
  have hHm : ∀ k, MeasurableSet (H k) := fun k =>
    (hΦ1m (hGm k)).inter (hVm k (measurableSet_Avoid N d m))
  set pbar := ENNReal.ofReal ((((N - m : ℕ) : ℝ) / N) ^ d) with hpbar
  have hPH : ∀ k, P (H k) ≤ P (Φ1 ⁻¹' G k) * pbar := by
    intro k
    have h := (Indep_iff _ _ P).mp (hindep k) _ _ (hΦ1F (hGm k))
      (hVF k (measurableSet_Avoid N d m))
    simp only [H]
    rw [h]
    gcongr
    rw [← Measure.map_apply (hVm k) (measurableSet_Avoid N d m), hVlaw k]
    exact muN_avoid_le hd1 hdN (by omega)
  -- the sum of the `G`-indicators
  have hGsum : ∀ ω, ∑' k, (Φ1 ⁻¹' G k).indicator (1 : Ω → ℝ≥0∞) ω =
      ({ω' | sys₁.arrivals ω' T = a}).indicator (fun _ => (a : ℝ≥0∞)) ω := by
    intro ω
    set x := Φ1 ω
    rw [tsum_eq_sum (s := Finset.range (eventCount x T))]
    · by_cases hA : sys₁.arrivals ω T = a
      · rw [Set.indicator_of_mem (by exact hA)]
        have hA' := hA
        rw [harr] at hA'
        rw [← hA']
        unfold arrX
        rw [Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hk' : IsArrival N lam (x (k + 1))
        · rw [if_pos hk', Set.indicator_of_mem]
          · simp
          · exact ⟨Finset.mem_range.mp hk, hk', hA'⟩
        · rw [if_neg hk', Set.indicator_of_notMem]
          · simp
          · rintro ⟨_, h, _⟩; exact hk' h
      · rw [Set.indicator_of_notMem (by exact hA)]
        apply Finset.sum_eq_zero
        intro k _
        rw [Set.indicator_of_notMem]
        rintro ⟨_, _, h⟩
        exact hA (by rw [harr]; exact h)
    · intro k hk
      rw [Set.indicator_of_notMem]
      rintro ⟨h, _, _⟩
      exact hk (Finset.mem_range.mpr h)
  have hGint : ∑' k, P (Φ1 ⁻¹' G k) = (a : ℝ≥0∞) * P {ω | sys₁.arrivals ω T = a} := by
    have hA : MeasurableSet {ω : Ω | sys₁.arrivals ω T = a} := by
      have : {ω : Ω | sys₁.arrivals ω T = a} = Φ1 ⁻¹' (arrX N lam T ⁻¹' {a}) := by
        ext ω; simp [harr]
      rw [this]; exact hΦ1m (measurable_arrX N lam T (measurableSet_singleton a))
    calc ∑' k, P (Φ1 ⁻¹' G k)
        = ∑' k, ∫⁻ ω, (Φ1 ⁻¹' G k).indicator 1 ω ∂P := by
          congr 1; funext k; rw [lintegral_indicator_one (hΦ1m (hGm k))]
      _ = ∫⁻ ω, ∑' k, (Φ1 ⁻¹' G k).indicator 1 ω ∂P := by
          rw [lintegral_tsum (fun k => (measurable_one.indicator (hΦ1m (hGm k))).aemeasurable)]
      _ = ∫⁻ ω, ({ω' | sys₁.arrivals ω' T = a}).indicator (fun _ => (a : ℝ≥0∞)) ω ∂P := by
          simp_rw [hGsum]
      _ = (a : ℝ≥0∞) * P {ω | sys₁.arrivals ω T = a} := by
          rw [lintegral_indicator_const hA]
  -- the dominating function
  let f : Ω → ℝ≥0∞ := fun ω => ∑' k, (H k).indicator 1 ω
  have hfm : Measurable f := Measurable.ennreal_tsum (fun k => measurable_one.indicator (hHm k))
  have hsub : {ω | M ≤ (sys₁.diffDecisions sys₂ (jsqd N d) (jsqnd N n d) ω T : ℝ) ∧
      sys₁.arrivals ω T = a} ⊆ {ω | ENNReal.ofReal M ≤ f ω} := by
    rintro ω ⟨hMΔ, hA⟩
    simp only [Set.mem_setOf_eq]
    calc ENNReal.ofReal M
        ≤ ENNReal.ofReal (sys₁.diffDecisions sys₂ (jsqd N d) (jsqnd N n d) ω T : ℝ) :=
          ENNReal.ofReal_le_ofReal hMΔ
      _ = ((sys₁.diffDecisions sys₂ (jsqd N d) (jsqnd N n d) ω T : ℕ) : ℝ≥0∞) := by simp
      _ ≤ ∑ k ∈ Finset.range (sys₁.count ω T), (H k).indicator 1 ω := by
          unfold System.diffDecisions
          rw [Finset.card_filter, Nat.cast_sum]
          apply Finset.sum_le_sum
          intro k hk
          split_ifs with hk'
          · rw [Set.indicator_of_mem]
            · simp
            · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
              · rw [← hcnt]; exact Finset.mem_range.mp hk
              · have := hk'.1
                unfold IsArrival at this ⊢
                simpa [Φ1, System.marks] using this
              · rw [← harr]; exact hA
              · have h1 := differ_imp hk'.2
                have h2 : m < sampledMin N d (sys₁.marks ω (k + 1)) := by omega
                exact labels_mem_Avoid h2
          · simp
      _ ≤ f ω := ENNReal.sum_le_tsum _
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P) hfm.aemeasurable (ENNReal.ofReal M)
  have hfint : ∫⁻ ω, f ω ∂P ≤ (a : ℝ≥0∞) * P {ω | sys₁.arrivals ω T = a} * pbar := by
    calc ∫⁻ ω, f ω ∂P = ∑' k, P (H k) := by
          rw [lintegral_tsum (fun k => (measurable_one.indicator (hHm k)).aemeasurable)]
          congr 1; funext k; rw [lintegral_indicator_one (hHm k)]
      _ ≤ ∑' k, P (Φ1 ⁻¹' G k) * pbar := ENNReal.tsum_le_tsum hPH
      _ = (a : ℝ≥0∞) * P {ω | sys₁.arrivals ω T = a} * pbar := by
          rw [ENNReal.tsum_mul_right, hGint]
  have hMpos : ENNReal.ofReal M ≠ 0 := by simpa using hM
  have key : P {ω | M ≤ (sys₁.diffDecisions sys₂ (jsqd N d) (jsqnd N n d) ω T : ℝ) ∧
      sys₁.arrivals ω T = a} ≤ (a : ℝ≥0∞) * P {ω | sys₁.arrivals ω T = a} * pbar /
        ENNReal.ofReal M := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hMpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    have h1 : ENNReal.ofReal M * P {ω | M ≤ (sys₁.diffDecisions sys₂ (jsqd N d) (jsqnd N n d) ω T : ℝ) ∧
        sys₁.arrivals ω T = a} ≤ ENNReal.ofReal M * P {ω | ENNReal.ofReal M ≤ f ω} := by
      gcongr
    exact (h1.trans hmarkov).trans hfint
  refine key.trans ?_
  have hq : (((N - m : ℕ) : ℝ) / N) ^ d ≤ (1 - (n : ℝ) / N) ^ d := by
    apply pow_le_pow_left₀ (by positivity)
    have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [one_sub_div hNr.ne', div_le_div_iff_of_pos_right hNr]
    have : ((N - m : ℕ) : ℝ) ≤ ((N - n : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have h2 : ((N - n : ℕ) : ℝ) = (N : ℝ) - n := by rw [Nat.cast_sub hn]
    linarith
  rw [ENNReal.div_le_iff hMpos ENNReal.ofReal_ne_top]
  set q := (1 - (n : ℝ) / N) ^ d with hqdef
  have e : ENNReal.ofReal ((a : ℝ) / M * q) * ENNReal.ofReal M = (a : ℝ≥0∞) * ENNReal.ofReal q := by
    have hq0 : 0 ≤ q := by
      apply pow_nonneg
      have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have : (n : ℝ) / N ≤ 1 := by rw [div_le_one hNr]; exact_mod_cast hn
      linarith
    rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) hq0), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  calc (a : ℝ≥0∞) * P {ω | sys₁.arrivals ω T = a} * pbar
      ≤ (a : ℝ≥0∞) * P {ω | sys₁.arrivals ω T = a} * ENNReal.ofReal q := by
        gcongr; rw [hpbar]; exact ENNReal.ofReal_le_ofReal hq
    _ = (a : ℝ≥0∞) * ENNReal.ofReal q * P {ω | sys₁.arrivals ω T = a} := by ring
    _ = ENNReal.ofReal ((a : ℝ) / M * q) * P {ω | sys₁.arrivals ω T = a} * ENNReal.ofReal M := by
        rw [← e]; ring

end PowerOfDUniversality.Fluid.SampAux

open PowerOfDUniversality.Fluid PowerOfDUniversality.Fluid.SampAux

theorem solution (N : ℕ) (hN : 1 ≤ N) (b : ℕ∞) (hb : 1 ≤ b) (lam : ℝ) (hlam : 0 ≤ lam)
    (n d : ℕ) (hn : n ≤ N) (hd1 : 1 ≤ d) (hdN : d ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (sys₁ sys₂ : System P N b lam) (hξ : sys₁.ξ = sys₂.ξ)
    (T : ℝ) (hT : 0 ≤ T) (M : ℝ) (hM : 0 < M) (a : ℕ) :
    P {ω | M ≤ (sys₁.diffDecisions sys₂ (jsqd N d) (jsqnd N n d) ω T : ℝ) ∧
        sys₁.arrivals ω T = a}
      ≤ ENNReal.ofReal ((a : ℝ) / M * (1 - (n : ℝ) / N) ^ d) * P {ω | sys₁.arrivals ω T = a} :=
  prop36 N hN b lam n d hn hd1 hdN P sys₁ sys₂ T M hM a

