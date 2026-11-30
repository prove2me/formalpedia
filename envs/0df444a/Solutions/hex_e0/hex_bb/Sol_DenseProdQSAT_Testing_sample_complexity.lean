-- Prove2me | solution 1 for DenseProdQSAT.Testing.sample_complexity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:37:31.322638+00:00
-- url     : https://prove2.me/submissions/dd7926e4-573c-4ff7-98da-3f2536c4f39b

import Theorems.hex_c9.hex_2a.Thm_DenseProdQSAT_Testing_weighted_density
import Theorems.hex_13.hex_ae.Thm_DenseProdQSAT_Testing_simultaneous_hitting

set_option autoImplicit false

namespace DenseProdQSAT.Testing.MainAux
open DenseProdQSAT.Testing

/-! ### Probability helpers -/

lemma subsetProb_mono {U : Type} [Fintype U] [DecidableEq U] (g : Finset U) (m : ℕ)
    (E E' : Finset U → Prop) (h : ∀ C, E C → E' C) :
    SubsetProbability g m E ≤ SubsetProbability g m E' := by
  classical
  unfold SubsetProbability
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro C hC
  rw [Finset.mem_filter] at hC ⊢
  exact ⟨hC.1, h C hC.2⟩

lemma subsetProb_eq_one {U : Type} [Fintype U] [DecidableEq U] (g : Finset U) (m : ℕ)
    (E : Finset U → Prop) (hm : m ≤ g.card) (h : ∀ C ∈ g.powersetCard m, E C) :
    SubsetProbability g m E = 1 := by
  classical
  unfold SubsetProbability
  have hpos : ((g.powersetCard m).card : ℝ) ≠ 0 := by
    rw [Finset.card_powersetCard]
    exact_mod_cast (Nat.choose_pos hm).ne'
  rw [div_eq_one_iff_eq hpos]
  congr 2
  apply Finset.filter_true_of_mem
  exact h

lemma subsetProb_add_compl {U : Type} [Fintype U] [DecidableEq U] (g : Finset U) (m : ℕ)
    (E : Finset U → Prop) (hm : m ≤ g.card) :
    SubsetProbability g m E + SubsetProbability g m (fun C => ¬ E C) = 1 := by
  classical
  unfold SubsetProbability
  have hpos : ((g.powersetCard m).card : ℝ) ≠ 0 := by
    rw [Finset.card_powersetCard]
    exact_mod_cast (Nat.choose_pos hm).ne'
  rw [← add_div, div_eq_one_iff_eq hpos]
  have := Finset.card_filter_add_card_filter_not (s := g.powersetCard m) E
  norm_cast
  convert this using 3
  exact Finset.filter_congr_decidable _ _ _

/-! ### Product vectors and compatibility -/

lemma productVector_congr {n d : ℕ} (S : Finset (Fin n)) (ψ ψ' : States n d)
    (h : ∀ z ∈ S, ψ z = ψ' z) : ProductVector S ψ = ProductVector S ψ' := by
  funext a
  unfold ProductVector
  apply Finset.prod_congr rfl
  intro z _
  rw [h z z.2]

lemma mixedTensor_single {n d : ℕ} (x : Fin n) (S : Finset (Fin n)) (hxS : {x} ⊆ S)
    (ψ : States n d) :
    MixedTensor {x} S hxS ψ (fun a => ψ x (a ⟨x, Finset.mem_singleton_self x⟩)) =
      ProductVector S ψ := by
  classical
  funext a
  have hx : x ∈ S := hxS (Finset.mem_singleton_self x)
  simp only [MixedTensor, LinearMap.coe_mk, AddHom.coe_mk, ProductVector]
  set g : Fin n → ℂ := fun y => if h : y ∈ S then ψ y (a ⟨y, h⟩) else 1 with hg
  have h1 : (∏ z : S, ψ z (a z)) = ∏ y ∈ S, g y := by
    rw [← Finset.prod_coe_sort S g]
    apply Finset.prod_congr rfl
    intro z _
    simp [hg, z.2]
  have h2 : (∏ z : ↥(S \ {x}), ψ z (a ⟨z.val, (Finset.mem_sdiff.mp z.property).1⟩)) =
      ∏ y ∈ S \ {x}, g y := by
    rw [← Finset.prod_coe_sort (S \ {x}) g]
    apply Finset.prod_congr rfl
    intro z _
    simp [hg, (Finset.mem_sdiff.mp z.property).1]
  rw [h1, h2, Finset.sdiff_singleton_eq_erase]
  rw [← Finset.mul_prod_erase S g hx]
  simp [hg, hx]

lemma satisfiesOn_mono {n k d : ℕ} (Φ : Instance n k d) {C C' : Finset (Fin n)}
    (ψ : States n d) (h : SatisfiesOn Φ C ψ) (hC : C' ⊆ C) : SatisfiesOn Φ C' ψ :=
  ⟨fun x hx => h.1 x (hC hx), fun S hS => h.2 S (hS.trans hC)⟩

lemma compatible_of_sat {n k d : ℕ} (Φ : Instance n k d) (F : List (Fin n))
    (ψ : States n d) (x : Fin n)
    (hsat : SatisfiesOn Φ (F ++ [x]).toFinset ψ) : Compatible Φ F ψ x (ψ x) := by
  refine ⟨hsat.1 x (by simp), ?_⟩
  unfold ExtensionSpace
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply]
  intro S hXS hSF
  rw [mixedTensor_single x S.val hXS ψ, Matrix.toLin'_apply]
  apply hsat.2 S
  intro y hy
  have := hSF hy
  simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset] at this ⊢
  simpa using this

/-! ### Potential facts -/

lemma potential_drop {n k d : ℕ} (Φ : Instance n k d) (F : List (Fin n)) (ψ : States n d)
    (x : Fin n) (j : ℕ) (hx : x ∈ BadSet Φ F ψ j)
    (hsat : SatisfiesOn Φ (F ++ [x]).toFinset ψ) :
    Potential Φ (F ++ [x]) ψ ≤ Potential Φ F ψ - Tau j * (n : ℝ) ^ (k - 1) := by
  classical
  unfold BadSet at hx
  rw [Finset.mem_filter] at hx
  have hc := compatible_of_sat Φ F ψ x hsat
  have := hx.2 F.length le_rfl (ψ x) (by rw [List.take_length]; exact hc)
  rw [List.take_length] at this
  unfold ExactDrop at this
  rw [Function.update_eq_self] at this
  linarith

lemma badSet_take_subset {n k d : ℕ} (Φ : Instance n k d) (F : List (Fin n))
    (ψ : States n d) (j s : ℕ) : BadSet Φ F ψ j ⊆ BadSet Φ (F.take s) ψ j := by
  classical
  intro y hy
  unfold BadSet at hy ⊢
  rw [Finset.mem_filter] at hy ⊢
  refine ⟨?_, ?_⟩
  · have := hy.1
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset] at this ⊢
    exact fun h => this (List.mem_of_mem_take h)
  · intro t ht v hv
    have hts : t ≤ s := le_trans ht (by simp)
    have ht' : t ≤ F.length := le_trans ht (by simp)
    have e : (F.take s).take t = F.take t := by
      rw [List.take_take]; congr 1; omega
    rw [e] at hv ⊢
    exact hy.2 t ht' v hv

lemma badSet_append_subset {n k d : ℕ} (Φ : Instance n k d) (F : List (Fin n))
    (ψ : States n d) (x : Fin n) (j : ℕ) : BadSet Φ (F ++ [x]) ψ j ⊆ BadSet Φ F ψ j := by
  have := badSet_take_subset Φ (F ++ [x]) ψ j F.length
  rwa [List.take_left] at this

lemma potential_nonneg {n k d : ℕ} (Φ : Instance n k d) (F : List (Fin n))
    (ψ : States n d) : 0 ≤ Potential Φ F ψ := by
  classical
  unfold Potential
  apply Finset.sum_nonneg
  intro X _
  positivity

lemma finrank_ext_le {n k d : ℕ} (Φ : Instance n k d) (F X : Finset (Fin n))
    (ψ : States n d) : Module.finrank ℂ (ExtensionSpace Φ F X ψ) ≤ d ^ X.card := by
  calc Module.finrank ℂ (ExtensionSpace Φ F X ψ) ≤ Module.finrank ℂ (QVector d X) :=
        Submodule.finrank_le _
    _ = d ^ X.card := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe]

lemma potential_le {n k d : ℕ} (Φ : Instance n k d) (F : List (Fin n)) (ψ : States n d) :
    Potential Φ F ψ ≤ Real.exp d * (n : ℝ) ^ (k - 1) := by
  classical
  let g : ℕ → ℝ := fun j => if 1 ≤ j ∧ j ≤ k - 1 then (n : ℝ) ^ (k - j - 1) * (d : ℝ) ^ j else 0
  have hg0 : ∀ j, 0 ≤ g j := by intro j; simp only [g]; split_ifs <;> positivity
  have step1 : Potential Φ F ψ ≤ ∑ X ∈ (Finset.univ : Finset (Fin n)).powerset, g X.card := by
    unfold Potential
    calc _ ≤ ∑ X ∈ (Finset.univ \ F.toFinset).powerset.filter
          (fun X => X.Nonempty ∧ X.card ≤ k - 1), g X.card := by
          apply Finset.sum_le_sum
          intro X hX
          rw [Finset.mem_filter] at hX
          have h1 : 1 ≤ X.card := Finset.card_pos.mpr hX.2.1
          simp only [g, if_pos (And.intro h1 hX.2.2)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast finrank_ext_le Φ _ X ψ
      _ ≤ ∑ X ∈ (Finset.univ : Finset (Fin n)).powerset, g X.card := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro X hX
            rw [Finset.mem_filter, Finset.mem_powerset] at hX
            exact Finset.mem_powerset.mpr (Finset.subset_univ _)
          · intro X _ _; exact hg0 _
  rw [Finset.sum_powerset_apply_card, Finset.card_univ, Fintype.card_fin] at step1
  refine step1.trans ?_
  have step2 : ∀ j ∈ Finset.range (n + 1), (n.choose j : ℕ) • g j ≤
      (n : ℝ) ^ (k - 1) * (if j < k then (d : ℝ) ^ j / j.factorial else 0) := by
    intro j _
    rw [nsmul_eq_mul]
    simp only [g]
    split_ifs with h1 h2 h2
    · have hc := Nat.choose_le_pow_div (α := ℝ) j n
      have hpow : (n : ℝ) ^ j * (n : ℝ) ^ (k - j - 1) = (n : ℝ) ^ (k - 1) := by
        rw [← pow_add]; congr 1; omega
      calc (n.choose j : ℝ) * ((n : ℝ) ^ (k - j - 1) * (d : ℝ) ^ j)
          ≤ ((n : ℝ) ^ j / j.factorial) * ((n : ℝ) ^ (k - j - 1) * (d : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = (n : ℝ) ^ (k - 1) * ((d : ℝ) ^ j / j.factorial) := by
            rw [← hpow]; field_simp
    · omega
    · simp only [mul_zero]; positivity
    · simp
  refine (Finset.sum_le_sum step2).trans ?_
  rw [← Finset.mul_sum, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Finset.sum_filter]
  calc ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j < k), (d : ℝ) ^ j / j.factorial
      ≤ ∑ j ∈ Finset.range k, (d : ℝ) ^ j / j.factorial := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          rw [Finset.mem_filter] at hj
          exact Finset.mem_range.mpr hj.2
        · intro j _ _; positivity
    _ ≤ Real.exp d := Real.sum_le_exp_of_nonneg (by positivity) k

/-! ### Geometric sums of the scales -/

lemma tau_succ (i : ℕ) : Tau (i + 1) = Tau i / 2 := by
  unfold Tau; rw [pow_succ]; ring

lemma tau_pos (i : ℕ) : 0 < Tau i := by unfold Tau; positivity

lemma tau_anti {i j : ℕ} (h : i ≤ j) : Tau j ≤ Tau i := by
  unfold Tau
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma sum_tau_Icc_le (a b : ℕ) : ∑ j ∈ Finset.Icc a b, Tau j ≤ 2 * Tau a := by
  unfold Tau
  have : Finset.Icc a b = Finset.Ico a (b + 1) := rfl
  rw [this]
  have h := geom_sum_Ico_le_of_lt_one (x := (2 : ℝ)⁻¹) (m := a) (n := b + 1)
    (by norm_num) (by norm_num)
  calc _ ≤ (2 : ℝ)⁻¹ ^ a / (1 - 2⁻¹) := h
    _ = 2 * (2 : ℝ)⁻¹ ^ a := by ring


/-! ### The extension process (proof of Theorem 3.3) -/

section Core
variable {n k d : ℕ} (Φ : Instance n k d) (ε : ℝ) (ψ : States n d)

/-- Active scales of a prefix: those whose bad set is still large. -/
noncomputable def Act (P : List (Fin n)) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (ScaleCount ε)).filter (fun j =>
    ε * n * (P.length + 1) / (128 * Real.exp d) < (BadSet Φ P ψ j).card)

lemma mem_Act (P : List (Fin n)) (j : ℕ) : j ∈ Act Φ ε ψ P ↔
    j ∈ Finset.Icc 1 (ScaleCount ε) ∧
      ε * n * (P.length + 1) / (128 * Real.exp d) < (BadSet Φ P ψ j).card := by
  classical
  unfold Act
  rw [Finset.mem_filter]

lemma Act_subset_Icc (P : List (Fin n)) : Act Φ ε ψ P ⊆ Finset.Icc 1 (ScaleCount ε) := by
  intro j hj; exact ((mem_Act Φ ε ψ P j).mp hj).1

noncomputable def Sfun (P : List (Fin n)) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (ScaleCount ε) \ Act Φ ε ψ P, Tau j * (BadSet Φ P ψ j).card

noncomputable def cst (n d : ℕ) (ε : ℝ) : ℝ := ε * n / (128 * Real.exp d)

/-- Invariant of the extension process. -/
def Good (C : Finset (Fin n)) (P : List (Fin n)) (σ : ℝ) : Prop :=
  P.Nodup ∧ P.toFinset ⊆ C ∧ 0 ≤ σ ∧
  Potential Φ P ψ + (n : ℝ) ^ (k - 1) * σ / 2 ≤ Potential Φ [] ψ ∧
  (∀ j ∈ Act Φ ε ψ P, Tau j * P.length ≤ σ) ∧
  Sfun Φ ε ψ P + cst n d ε * P.length * ∑ j ∈ Act Φ ε ψ P, Tau j ≤
    cst n d ε * ∑ j ∈ Finset.Icc 1 (ScaleCount ε) \ Act Φ ε ψ P, Tau j + 2 * cst n d ε * σ

lemma Act_append_subset (hε : 0 < ε) (P : List (Fin n)) (x : Fin n) :
    Act Φ ε ψ (P ++ [x]) ⊆ Act Φ ε ψ P := by
  intro j hj
  rw [mem_Act] at hj ⊢
  refine ⟨hj.1, ?_⟩
  have hsub := Finset.card_le_card (badSet_append_subset Φ P ψ x j)
  have hle : ε * n * ((P.length : ℝ) + 1) / (128 * Real.exp d) ≤
      ε * n * (((P ++ [x]).length : ℝ) + 1) / (128 * Real.exp d) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp
  calc _ ≤ _ := hle
    _ < _ := hj.2
    _ ≤ _ := by exact_mod_cast hsub

lemma good_init (C : Finset (Fin n)) (hε : 0 < ε) : Good Φ ε ψ C [] 0 := by
  refine ⟨List.nodup_nil, by simp, le_rfl, by simp, ?_, ?_⟩
  · intro j _; simp
  · simp only [List.length_nil, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    unfold Sfun
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_sdiff, mem_Act] at hj
    have h2 : ((BadSet Φ [] ψ j).card : ℝ) ≤ ε * n * ((([] : List (Fin n)).length : ℝ) + 1) /
        (128 * Real.exp d) := by
      by_contra h; exact hj.2 ⟨hj.1, lt_of_not_ge h⟩
    simp only [List.length_nil, Nat.cast_zero, zero_add, mul_one] at h2
    unfold cst
    have := (tau_pos j).le
    nlinarith

lemma good_step (C : Finset (Fin n)) (hε : 0 < ε) (hsat : SatisfiesOn Φ C ψ)
    (P : List (Fin n)) (σ : ℝ) (hG : Good Φ ε ψ C P σ) (i : ℕ) (hi : i ∈ Act Φ ε ψ P)
    (hmin : ∀ j ∈ Act Φ ε ψ P, i ≤ j) (x : Fin n) (hxC : x ∈ C)
    (hxR : x ∈ BadSet Φ P ψ (i + 1)) : Good Φ ε ψ C (P ++ [x]) (σ + Tau i) := by
  classical
  obtain ⟨hnd, hPC, hσ, hpot, hact, hS⟩ := hG
  have hxP : x ∉ P := by
    unfold BadSet at hxR
    rw [Finset.mem_filter] at hxR
    have := hxR.1
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset] at this
    exact this
  have hsub : (P ++ [x]).toFinset ⊆ C := by
    intro y hy
    simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_singleton,
      List.toFinset_cons, List.toFinset_nil] at hy
    rcases hy with hy | hy
    · exact hPC (List.mem_toFinset.mpr hy)
    · simp at hy; rw [hy]; exact hxC
  have hsat' := satisfiesOn_mono Φ ψ hsat hsub
  have hdrop := potential_drop Φ P ψ x (i + 1) hxR hsat'
  rw [tau_succ] at hdrop
  have hlen : ((P ++ [x]).length : ℝ) = P.length + 1 := by simp
  have hAsub := Act_append_subset Φ ε ψ hε P x
  set A := Act Φ ε ψ P with hA
  set A' := Act Φ ε ψ (P ++ [x]) with hA'
  set I := Finset.Icc 1 (ScaleCount ε) with hI
  have hAI : A ⊆ I := Act_subset_Icc Φ ε ψ P
  have hc : 0 ≤ cst n d ε := by unfold cst; positivity
  have hsumA : ∑ j ∈ A, Tau j ≤ 2 * Tau i := by
    calc ∑ j ∈ A, Tau j ≤ ∑ j ∈ Finset.Icc i (ScaleCount ε), Tau j := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj
            have := hAI hj
            rw [Finset.mem_Icc] at this ⊢
            exact ⟨hmin j hj, this.2⟩
          · intro j _ _; exact (tau_pos j).le
      _ ≤ 2 * Tau i := sum_tau_Icc_le _ _
  refine ⟨?_, hsub, by linarith [tau_pos i], ?_, ?_, ?_⟩
  · rw [List.nodup_append_comm]
    exact List.nodup_cons.mpr ⟨hxP, hnd⟩
  · have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ (k - 1) := by positivity
    nlinarith
  · intro j hj
    have hjA := hAsub hj
    have h1 := hact j hjA
    have h2 : Tau j ≤ Tau i := tau_anti (hmin j hjA)
    rw [hlen]
    nlinarith
  · -- the main bookkeeping inequality
    have hsplitA : ∑ j ∈ A, Tau j = ∑ j ∈ A \ A', Tau j + ∑ j ∈ A', Tau j :=
      (Finset.sum_sdiff hAsub).symm
    have hIA' : I \ A' = (I \ A) ∪ (A \ A') := by
      ext j; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro h; by_cases hj : j ∈ A
        · exact Or.inr ⟨hj, h.2⟩
        · exact Or.inl ⟨h.1, hj⟩
      · rintro (h | h)
        · exact ⟨h.1, fun h' => h.2 (hAsub h')⟩
        · exact ⟨hAI h.1, h.2⟩
    have hdisj : Disjoint (I \ A) (A \ A') := by
      rw [Finset.disjoint_left]; intro j h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hS' : Sfun Φ ε ψ (P ++ [x]) ≤ Sfun Φ ε ψ P +
        ∑ j ∈ A \ A', Tau j * (cst n d ε * (P.length + 2)) := by
      unfold Sfun
      rw [← hI, ← hA', hIA', Finset.sum_union hdisj]
      apply add_le_add
      · apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (tau_pos j).le
        exact_mod_cast Finset.card_le_card (badSet_append_subset Φ P ψ x j)
      · apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (tau_pos j).le
        rw [Finset.mem_sdiff] at hj
        have hjI := hAI hj.1
        have : ¬ (ε * n * (((P ++ [x]).length : ℝ) + 1) / (128 * Real.exp d) <
            (BadSet Φ (P ++ [x]) ψ j).card) := fun h => hj.2 ((mem_Act Φ ε ψ _ j).mpr ⟨hjI, h⟩)
        rw [not_lt, hlen] at this
        unfold cst
        calc _ ≤ _ := this
          _ = _ := by ring
    have hIsplit : ∑ j ∈ I \ A', Tau j = ∑ j ∈ I \ A, Tau j + ∑ j ∈ A \ A', Tau j := by
      rw [hIA', Finset.sum_union hdisj]
    rw [hlen, hIsplit]
    have hNsum : ∑ j ∈ A \ A', Tau j * (cst n d ε * (P.length + 2)) =
        cst n d ε * (P.length + 2) * ∑ j ∈ A \ A', Tau j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hNsum] at hS'
    rw [hsplitA] at hS hsumA
    have hcA : cst n d ε * (∑ j ∈ A \ A', Tau j + ∑ j ∈ A', Tau j) ≤ cst n d ε * (2 * Tau i) :=
      mul_le_mul_of_nonneg_left hsumA hc
    nlinarith

/-- Existence of a terminated run. -/
lemma exists_final (C : Finset (Fin n)) (hε : 0 < ε) (hsat : SatisfiesOn Φ C ψ)
    (hhit : ∀ (i : ℕ), i ∈ Finset.Icc 1 (ScaleCount ε) →
          ∀ (F : List (Fin n)) (ψ : States n d), IsLocal Φ F ψ → F.toFinset ⊆ C →
            (F.length : ℝ) ≤ 4 * Real.exp d / Tau i →
            ε * n * (F.length + 1) / (128 * Real.exp d) < (BadSet Φ F ψ i).card →
            ¬ Disjoint C (BadSet Φ F ψ (i + 1)))
    (hn : 1 ≤ n) :
    ∀ m : ℕ, ∀ (P : List (Fin n)) (σ : ℝ), Good Φ ε ψ C P σ → n - P.length = m →
      ∃ (P' : List (Fin n)) (σ' : ℝ), Good Φ ε ψ C P' σ' ∧ Act Φ ε ψ P' = ∅ := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro P σ hG hm
  by_cases hA : Act Φ ε ψ P = ∅
  · exact ⟨P, σ, hG, hA⟩
  have hne : (Act Φ ε ψ P).Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
  set i := (Act Φ ε ψ P).min' hne with hi_def
  have hi : i ∈ Act Φ ε ψ P := Finset.min'_mem _ hne
  have hmin : ∀ j ∈ Act Φ ε ψ P, i ≤ j := fun j hj => Finset.min'_le _ _ hj
  obtain ⟨hnd, hPC, hσ, hpot, hact, hS⟩ := hG
  have hiI := (mem_Act Φ ε ψ P i).mp hi
  -- length bound from the potential
  have hpn : (0 : ℝ) < (n : ℝ) ^ (k - 1) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hσle : σ ≤ 2 * Real.exp d := by
    have h1 := potential_nonneg Φ P ψ
    have h2 := potential_le Φ [] ψ
    have h3 : (n : ℝ) ^ (k - 1) * σ ≤ (n : ℝ) ^ (k - 1) * (2 * Real.exp d) := by nlinarith
    exact le_of_mul_le_mul_left h3 hpn
  have hlenle : (P.length : ℝ) ≤ 4 * Real.exp d / Tau i := by
    rw [le_div_iff₀ (tau_pos i)]
    have := hact i hi
    have he := Real.exp_pos (d : ℝ)
    nlinarith
  have hloc : IsLocal Φ P ψ := ⟨hnd, satisfiesOn_mono Φ ψ hsat (by simpa using hPC)⟩
  have hnd' := hhit i hiI.1 P ψ hloc hPC hlenle hiI.2
  obtain ⟨x, hxC, hxR⟩ := Finset.not_disjoint_iff.mp hnd'
  have hG' := good_step Φ ε ψ C hε hsat P σ ⟨hnd, hPC, hσ, hpot, hact, hS⟩ i hi hmin x hxC hxR
  have hlt : n - (P ++ [x]).length < m := by
    have hnd2 := hG'.1
    have hcard : (P ++ [x]).length ≤ n := by
      have := List.toFinset_card_of_nodup hnd2
      rw [← this]
      calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    simp only [List.length_append, List.length_singleton] at hcard ⊢
    omega
  exact ih _ hlt (P ++ [x]) (σ + Tau i) hG' rfl

end Core

/-- Deterministic core of Theorem 3.3: a sample with the simultaneous hitting property
induces an instance with no product-state solution. -/
lemma reject_of_hit {n k d : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (Φ : Instance n k d) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hfar : EpsilonFar Φ ε)
    (C : Finset (Fin n))
    (hhit : ∀ (i : ℕ), i ∈ Finset.Icc 1 (ScaleCount ε) →
          ∀ (F : List (Fin n)) (ψ : States n d), IsLocal Φ F ψ → F.toFinset ⊆ C →
            (F.length : ℝ) ≤ 4 * Real.exp d / Tau i →
            ε * n * (F.length + 1) / (128 * Real.exp d) < (BadSet Φ F ψ i).card →
            ¬ Disjoint C (BadSet Φ F ψ (i + 1))) :
    ¬ Accepts Φ C := by
  classical
  rintro ⟨ψ, hsat⟩
  obtain ⟨P, σ, hG, hA⟩ := exists_final Φ ε ψ C hε hsat hhit hn _ [] 0 (good_init Φ ε ψ C hε) rfl
  obtain ⟨hnd, hPC, hσ, hpot, hact, hS⟩ := hG
  have hloc : IsLocal Φ P ψ := ⟨hnd, satisfiesOn_mono Φ ψ hsat (by simpa using hPC)⟩
  have hwd := weighted_density hn hk hd Φ ε hε hε1 hfar P ψ hloc
  rw [hA] at hS
  simp only [Finset.sum_empty, mul_zero, add_zero, Finset.sdiff_empty] at hS
  unfold Sfun at hS
  rw [hA, Finset.sdiff_empty] at hS
  have hpn : (0 : ℝ) < (n : ℝ) ^ (k - 1) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hσle : σ ≤ 2 * Real.exp d := by
    have h1 := potential_nonneg Φ P ψ
    have h2 := potential_le Φ [] ψ
    have h3 : (n : ℝ) ^ (k - 1) * σ ≤ (n : ℝ) ^ (k - 1) * (2 * Real.exp d) := by nlinarith
    exact le_of_mul_le_mul_left h3 hpn
  have hsum1 : ∑ j ∈ Finset.Icc 1 (ScaleCount ε), Tau j ≤ 1 := by
    have := sum_tau_Icc_le 1 (ScaleCount ε)
    unfold Tau at this ⊢; norm_num at this ⊢; linarith
  have hc : 0 ≤ cst n d ε := by unfold cst; positivity
  have he1 : 1 ≤ Real.exp d := Real.one_le_exp (by positivity)
  have hnε : 0 < ε * n := by have : (0 : ℝ) < n := by exact_mod_cast hn
                             positivity
  have hbound : ∑ j ∈ Finset.Icc 1 (ScaleCount ε), Tau j * ((BadSet Φ P ψ j).card : ℝ) ≤
      cst n d ε * (1 + 4 * Real.exp d) := by
    have h1 := mul_le_mul_of_nonneg_left hsum1 hc
    have h2 := mul_le_mul_of_nonneg_left hσle hc
    nlinarith
  have hcst : cst n d ε * (1 + 4 * Real.exp d) ≤ 5 * (ε * n) / 128 := by
    unfold cst
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  nlinarith

/-! ### Generic facts -/

lemma far_not_accepts_univ {n k d : ℕ} (hn : 1 ≤ n) (Φ : Instance n k d) (ε : ℝ) (hε : 0 < ε)
    (hfar : EpsilonFar Φ ε) : ¬ Accepts Φ Finset.univ := by
  classical
  rintro ⟨ψ, hsat⟩
  have h := hfar ψ (fun x => hsat.1 x (Finset.mem_univ x))
  have hV : Violations Φ ψ = ∅ := by
    unfold Violations
    apply Finset.filter_false_of_mem
    intro S _ hS
    exact hS (hsat.2 S (Finset.subset_univ _))
  rw [hV, Finset.card_empty, Nat.cast_zero] at h
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have : 0 < ε * (n : ℝ) ^ k := by positivity
  linarith

lemma accepts_of_sat {n k d : ℕ} (Φ : Instance n k d) (h : ProductSatisfiable Φ)
    (C : Finset (Fin n)) : Accepts Φ C := by
  obtain ⟨ψ, hψ⟩ := h
  exact ⟨ψ, satisfiesOn_mono Φ ψ hψ (Finset.subset_univ C)⟩

lemma completeness {n k d : ℕ} (Φ : Instance n k d) (h : ProductSatisfiable Φ) (c : ℕ) :
    SubsetProbability Finset.univ (min n c) (Accepts Φ) = 1 := by
  apply subsetProb_eq_one
  · simp
  · intro C _; exact accepts_of_sat Φ h C

lemma sampleSize_pos (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ SampleSize A ε := by
  unfold SampleSize
  have hlog : 0 < Real.log (2 / ε) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hε]; linarith
  have : 0 < A * ε⁻¹ * Real.log (2 / ε) := by positivity
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'

/-! ### Case k, d ≥ 2 -/

lemma soundness_core (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) :
    ∃ A : ℝ, 0 < A ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ (n : ℕ), 1 ≤ n → ∀ Φ : Instance n k d,
        EpsilonFar Φ ε →
          3 / 4 ≤ SubsetProbability Finset.univ (min n (SampleSize A ε))
            (fun C => ¬ Accepts Φ C) := by
  obtain ⟨A₀, hA₀, H⟩ := simultaneous_hitting k d hk hd
  refine ⟨A₀, hA₀, ?_⟩
  intro ε hε hε1 n hn Φ hfar
  obtain ⟨_, H'⟩ := H A₀ le_rfl ε hε hε1
  by_cases hc : SampleSize A₀ ε ≤ n
  · rw [min_eq_right hc]
    refine le_trans (H' n hn hc Φ) ?_
    apply subsetProb_mono
    intro C hC
    exact reject_of_hit hn hk (by omega) Φ ε hε hε1 hfar C hC
  · rw [min_eq_left (by omega)]
    rw [subsetProb_eq_one]
    · norm_num
    · simp
    · intro C hC
      rw [Finset.mem_powersetCard] at hC
      have : C = Finset.univ := Finset.eq_univ_of_card C (by simp [hC.2])
      rw [this]
      exact far_not_accepts_univ hn Φ ε hε hfar

/-! ### Case k = 1 -/

section KOne

def supp1 {n : ℕ} (x : Fin n) : Supports n 1 := ⟨{x}, Finset.singleton_nonempty x, by simp⟩

lemma supp1_surj {n : ℕ} (S : Supports n 1) : ∃ x, S = supp1 x := by
  obtain ⟨S, hne, hc⟩ := S
  have : S.card = 1 := le_antisymm hc (Finset.card_pos.mpr hne)
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp this
  exact ⟨x, rfl⟩

noncomputable def Bad1 {n d : ℕ} (Φ : Instance n 1 d) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun x => ∀ ψ : States n d, UnitState (ψ x) →
    (Φ.projector (supp1 x)).mulVec (ProductVector {x} ψ) ≠ 0)

lemma mem_Bad1 {n d : ℕ} (Φ : Instance n 1 d) (x : Fin n) : x ∈ Bad1 Φ ↔
    ∀ ψ : States n d, UnitState (ψ x) →
      (Φ.projector (supp1 x)).mulVec (ProductVector {x} ψ) ≠ 0 := by
  classical
  unfold Bad1
  simp

lemma unit_basis {d : ℕ} (j0 : Fin d) : UnitState (fun j : Fin d => if j = j0 then (1:ℂ) else 0) := by
  unfold UnitState
  rw [Finset.sum_eq_single j0]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma bad1_card {n d : ℕ} (hd : 1 ≤ d) (Φ : Instance n 1 d) (ε : ℝ) (hfar : EpsilonFar Φ ε) :
    ε * n ≤ (Bad1 Φ).card := by
  classical
  have hex : ∀ x, x ∉ Bad1 Φ → ∃ ψ : States n d, UnitState (ψ x) ∧
      (Φ.projector (supp1 x)).mulVec (ProductVector {x} ψ) = 0 := by
    intro x hx
    rw [mem_Bad1] at hx
    push Not at hx
    exact hx
  let e0 : Fin d → ℂ := fun j => if j = ⟨0, hd⟩ then 1 else 0
  let ψ0 : States n d := fun x =>
    if h : x ∈ Bad1 Φ then e0 else (Classical.choose (hex x h)) x
  have hunit : ∀ x, UnitState (ψ0 x) := by
    intro x
    by_cases h : x ∈ Bad1 Φ
    · simp only [ψ0, dif_pos h]; exact unit_basis _
    · simp only [ψ0, dif_neg h]; exact (Classical.choose_spec (hex x h)).1
  have hviol : Violations Φ ψ0 ⊆ (Bad1 Φ).image supp1 := by
    intro S hS
    unfold Violations at hS
    rw [Finset.mem_filter] at hS
    obtain ⟨x, rfl⟩ := supp1_surj S
    rw [Finset.mem_image]
    refine ⟨x, ?_, rfl⟩
    by_contra h
    apply hS.2
    have hc := (Classical.choose_spec (hex x h)).2
    have : ProductVector (supp1 x).val ψ0 = ProductVector {x} (Classical.choose (hex x h)) := by
      apply productVector_congr
      intro z hz
      simp only [supp1, Finset.mem_singleton] at hz
      subst hz
      simp only [ψ0, dif_neg h]
    rw [this]; exact hc
  have h1 := hfar ψ0 hunit
  rw [pow_one] at h1
  calc ε * n ≤ (Violations Φ ψ0).card := h1
    _ ≤ ((Bad1 Φ).image supp1).card := by exact_mod_cast Finset.card_le_card hviol
    _ ≤ (Bad1 Φ).card := by exact_mod_cast Finset.card_image_le

lemma reject_of_bad1 {n d : ℕ} (Φ : Instance n 1 d) (C : Finset (Fin n))
    (h : ¬ Disjoint C (Bad1 Φ)) : ¬ Accepts Φ C := by
  rintro ⟨ψ, hsat⟩
  obtain ⟨x, hxC, hxB⟩ := Finset.not_disjoint_iff.mp h
  rw [mem_Bad1] at hxB
  exact hxB ψ (hsat.1 x hxC) (hsat.2 (supp1 x) (by simp [supp1, hxC]))

lemma choose_ratio (a N : ℕ) (haN : a ≤ N) (c : ℕ) :
    (a.choose c : ℝ) * (N : ℝ) ^ c ≤ (N.choose c : ℝ) * (a : ℝ) ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    by_cases hca : c + 1 ≤ a
    · have e1 := Nat.choose_succ_right_eq a c
      have e2 := Nat.choose_succ_right_eq N c
      have e1' : (a.choose (c + 1) : ℝ) * (c + 1) = a.choose c * ((a : ℝ) - c) := by
        have := congrArg (fun t : ℕ => (t : ℝ)) e1
        push_cast [Nat.cast_sub (by omega : c ≤ a)] at this
        linarith
      have e2' : (N.choose (c + 1) : ℝ) * (c + 1) = N.choose c * ((N : ℝ) - c) := by
        have := congrArg (fun t : ℕ => (t : ℝ)) e2
        push_cast [Nat.cast_sub (by omega : c ≤ N)] at this
        linarith
      have hc1 : (0 : ℝ) < c + 1 := by positivity
      have haN' : (a : ℝ) ≤ N := by exact_mod_cast haN
      have hca' : (c : ℝ) ≤ a := by exact_mod_cast (by omega : c ≤ a)
      have key : (a.choose (c + 1) : ℝ) * (N : ℝ) ^ (c + 1) * (c + 1) ≤
          (N.choose (c + 1) : ℝ) * (a : ℝ) ^ (c + 1) * (c + 1) := by
        calc (a.choose (c + 1) : ℝ) * (N : ℝ) ^ (c + 1) * (c + 1)
            = (a.choose c * (N : ℝ) ^ c) * (((a : ℝ) - c) * N) := by
              rw [pow_succ]; linear_combination (N : ℝ) ^ c * N * e1'
          _ ≤ (N.choose c * (a : ℝ) ^ c) * (((a : ℝ) - c) * N) := by
              apply mul_le_mul_of_nonneg_right ih
              have : (0 : ℝ) ≤ (a : ℝ) - c := by linarith
              positivity
          _ ≤ (N.choose c * (a : ℝ) ^ c) * (((N : ℝ) - c) * a) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              nlinarith
          _ = (N.choose (c + 1) : ℝ) * (a : ℝ) ^ (c + 1) * (c + 1) := by
              rw [pow_succ]; linear_combination -(a : ℝ) ^ c * a * e2'
      exact le_of_mul_le_mul_right key hc1
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp only [Nat.cast_zero, zero_mul]
      positivity

/-- Probability that a uniform `c`-subset misses a fixed set `B`. -/
lemma prob_disjoint_le {n : ℕ} (B : Finset (Fin n)) (c : ℕ) (hc : c ≤ n) (hn : 1 ≤ n) :
    SubsetProbability Finset.univ c (fun C => Disjoint C B) ≤
      (1 - (B.card : ℝ) / n) ^ c := by
  classical
  unfold SubsetProbability
  have hfil : (Finset.univ.powersetCard c).filter (fun C => Disjoint C B) =
      (Finset.univ \ B).powersetCard c := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
  rw [Finset.filter_congr_decidable, hfil, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_sdiff,
    Finset.card_univ, Fintype.card_fin]
  have hBn : B.card ≤ n := by
    calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  rw [Finset.inter_univ]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hchpos : (0 : ℝ) < (n.choose c : ℝ) := by exact_mod_cast Nat.choose_pos hc
  rw [div_le_iff₀ hchpos]
  have hr := choose_ratio (n - B.card) n (Nat.sub_le _ _) c
  have : (1 - (B.card : ℝ) / n) = ((n - B.card : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hBn]; field_simp
  rw [this, div_pow]
  have hnc : (0 : ℝ) < (n : ℝ) ^ c := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hnc]
  linarith

lemma soundness_k1 (d : ℕ) (hd : 1 ≤ d) :
    ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ (n : ℕ), 1 ≤ n → ∀ Φ : Instance n 1 d,
        EpsilonFar Φ ε →
          3 / 4 ≤ SubsetProbability Finset.univ (min n (SampleSize 2 ε))
            (fun C => ¬ Accepts Φ C) := by
  intro ε hε hε1 n hn Φ hfar
  have hb := bad1_card hd Φ ε hfar
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hbpos : 0 < (Bad1 Φ).card := by
    have : (0 : ℝ) < (Bad1 Φ).card := lt_of_lt_of_le (by positivity) hb
    exact_mod_cast this
  set m := min n (SampleSize 2 ε) with hm
  have hmn : m ≤ n := min_le_left _ _
  have hsum := subsetProb_add_compl Finset.univ m (fun C => Disjoint C (Bad1 Φ))
    (by simpa using hmn)
  have hmono := subsetProb_mono Finset.univ m (fun C => ¬ Disjoint C (Bad1 Φ))
    (fun C => ¬ Accepts Φ C) (fun C h => reject_of_bad1 Φ C h)
  have hdis : SubsetProbability Finset.univ m (fun C => Disjoint C (Bad1 Φ)) ≤ 1 / 4 := by
    by_cases hc : SampleSize 2 ε ≤ n
    · have hmc : m = SampleSize 2 ε := min_eq_right hc
      refine (prob_disjoint_le (Bad1 Φ) m hmn hn).trans ?_
      have h1 : 1 - ((Bad1 Φ).card : ℝ) / n ≤ Real.exp (-ε) := by
        have : ε ≤ ((Bad1 Φ).card : ℝ) / n := by rw [le_div_iff₀ hnpos]; linarith
        have := Real.add_one_le_exp (-ε)
        linarith
      have h0 : 0 ≤ 1 - ((Bad1 Φ).card : ℝ) / n := by
        have : ((Bad1 Φ).card : ℝ) ≤ n := by
          have := Finset.card_le_univ (Bad1 Φ)
          rw [Fintype.card_fin] at this; exact_mod_cast this
        rw [sub_nonneg, div_le_one hnpos]; exact this
      calc (1 - ((Bad1 Φ).card : ℝ) / n) ^ m ≤ Real.exp (-ε) ^ m :=
            pow_le_pow_left₀ h0 h1 m
        _ = Real.exp (-(ε * m)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-Real.log 4) := by
            apply Real.exp_le_exp.mpr
            have hlog2 : Real.log 2 ≤ Real.log (2 / ε) := by
              apply Real.log_le_log (by norm_num)
              rw [le_div_iff₀ hε]; linarith
            have hcm : 2 * ε⁻¹ * Real.log (2 / ε) ≤ (m : ℝ) := by
              rw [hmc]; unfold SampleSize; exact Nat.le_ceil _
            have h4 : Real.log 4 = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
            have : 2 * Real.log (2 / ε) ≤ ε * m := by
              have := mul_le_mul_of_nonneg_left hcm hε.le
              rw [show ε * (2 * ε⁻¹ * Real.log (2 / ε)) = 2 * Real.log (2 / ε) by
                field_simp] at this
              exact this
            linarith
        _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    · have hmc : m = n := min_eq_left (by omega)
      have : SubsetProbability Finset.univ m (fun C => Disjoint C (Bad1 Φ)) = 0 := by
        classical
        unfold SubsetProbability
        rw [div_eq_zero_iff]; left
        norm_cast
        rw [Finset.filter_congr_decidable, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro C hC
        rw [Finset.mem_powersetCard] at hC
        have : C = Finset.univ := Finset.eq_univ_of_card C (by simp [hC.2, hmc])
        rw [this]
        intro hd
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hbpos
        exact Finset.disjoint_left.mp hd (Finset.mem_univ y) hy
      rw [this]; norm_num
  linarith

end KOne

/-! ### Case d = 1: embedding into qubits -/

section DOne

def z0 {n : ℕ} (S : Finset (Fin n)) : Config 2 S := fun _ => 0
def w0 {n : ℕ} (S : Finset (Fin n)) : Config 1 S := fun _ => 0

lemma config1_eq {n : ℕ} (S : Finset (Fin n)) (a : Config 1 S) : a = w0 S :=
  funext fun z => Fin.fin_one_eq_zero (a z)

noncomputable def pval {n k : ℕ} (Φ : Instance n k 1) (S : Supports n k) : ℂ :=
  Φ.projector S (w0 S.val) (w0 S.val)

lemma pval_star {n k : ℕ} (Φ : Instance n k 1) (S : Supports n k) :
    star (pval Φ S) = pval Φ S := by
  have := congrFun (congrFun (Φ.self_adjoint S) (w0 S.val)) (w0 S.val)
  rw [Matrix.conjTranspose_apply] at this
  exact this

lemma pval_idem {n k : ℕ} (Φ : Instance n k 1) (S : Supports n k) :
    pval Φ S * pval Φ S = pval Φ S := by
  have := congrFun (congrFun (Φ.idempotent S) (w0 S.val)) (w0 S.val)
  rw [Matrix.mul_apply] at this
  have h2 : ∑ j, Φ.projector S (w0 S.val) j * Φ.projector S j (w0 S.val) =
      Φ.projector S (w0 S.val) (w0 S.val) * Φ.projector S (w0 S.val) (w0 S.val) := by
    rw [Finset.sum_eq_single (w0 S.val)]
    · intro b _ hb; exact absurd (config1_eq _ b) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold pval; rw [← h2]; exact this

noncomputable def embed {n k : ℕ} (Φ : Instance n k 1) : Instance n k 2 where
  projector S := Matrix.diagonal (fun a => if a = z0 S.val then pval Φ S else 1)
  self_adjoint S := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext a
    simp only [Pi.star_apply]
    split_ifs
    · exact pval_star Φ S
    · simp
  idempotent S := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    split_ifs
    · exact pval_idem Φ S
    · simp

lemma mulVec_d1 {n k : ℕ} (Φ : Instance n k 1) (S : Supports n k) (v : QVector 1 S.val) :
    (Φ.projector S).mulVec v = fun _ => pval Φ S * v (w0 S.val) := by
  funext a
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (w0 S.val)]
  · rw [config1_eq _ a]; rfl
  · intro b _ hb; exact absurd (config1_eq _ b) hb
  · intro h; exact absurd (Finset.mem_univ _) h

lemma unit1_ne {n : ℕ} (ψ : States n 1) (x : Fin n) (h : UnitState (ψ x)) : ψ x 0 ≠ 0 := by
  intro h0
  unfold UnitState at h
  rw [Fin.sum_univ_one, h0] at h
  simp at h

lemma accepts_d1_iff {n k : ℕ} (Φ : Instance n k 1) (C : Finset (Fin n)) :
    Accepts Φ C ↔ ∀ S : Supports n k, S.val ⊆ C → pval Φ S = 0 := by
  constructor
  · rintro ⟨ψ, hsat⟩ S hS
    have h := congrFun (hsat.2 S hS) (w0 S.val)
    rw [mulVec_d1] at h
    simp only [Pi.zero_apply, mul_eq_zero] at h
    rcases h with h | h
    · exact h
    · exfalso
      unfold ProductVector at h
      rw [Finset.prod_eq_zero_iff] at h
      obtain ⟨z, _, hz⟩ := h
      exact unit1_ne ψ z (hsat.1 z (hS z.2)) hz
  · intro h
    refine ⟨fun _ _ => 1, fun x _ => by simp [UnitState], fun S hS => ?_⟩
    rw [mulVec_d1, h S hS]
    funext a; simp

lemma unit2_cases (v : Fin 2 → ℂ) (h : UnitState v) (h0 : v 0 = 0) : v 1 ≠ 0 := by
  intro h1
  unfold UnitState at h
  rw [Fin.sum_univ_two, h0, h1] at h
  simp at h

lemma accepts_embed_iff {n k : ℕ} (hk : 1 ≤ k) (Φ : Instance n k 1) (C : Finset (Fin n)) :
    Accepts (embed Φ) C ↔ ∀ S : Supports n k, S.val ⊆ C → pval Φ S = 0 := by
  classical
  constructor
  · rintro ⟨ψ, hsat⟩ S hS
    -- first coordinate 1 vanishes on C
    have hone : ∀ x ∈ C, ψ x 1 = 0 := by
      intro x hx
      let Sx : Supports n k := ⟨{x}, Finset.singleton_nonempty x, by simp; omega⟩
      have h := congrFun (hsat.2 Sx (by simp [Sx, hx])) (fun _ => 1)
      simp only [embed, Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at h
      rcases h with h | h
      · split_ifs at h with h'
        · have := congrFun h' ⟨x, by simp [Sx]⟩
          simp [z0] at this
        · simp at h
      · unfold ProductVector at h
        simpa [Sx] using h
    have hzero : ∀ x ∈ C, ψ x 0 ≠ 0 := by
      intro x hx h0
      have hu := hsat.1 x hx
      unfold UnitState at hu
      rw [Fin.sum_univ_two, h0, hone x hx] at hu
      simp at hu
    have h := congrFun (hsat.2 S hS) (z0 S.val)
    simp only [embed, Matrix.mulVec_diagonal, Pi.zero_apply, if_pos rfl, mul_eq_zero] at h
    rcases h with h | h
    · exact h
    · exfalso
      unfold ProductVector at h
      rw [Finset.prod_eq_zero_iff] at h
      obtain ⟨z, _, hz⟩ := h
      exact hzero z (hS z.2) hz
  · intro h
    refine ⟨fun _ j => if j = 0 then 1 else 0, fun x _ => unit_basis 0, fun S hS => ?_⟩
    funext a
    simp only [embed, Matrix.mulVec_diagonal, Pi.zero_apply]
    by_cases ha : a = z0 S.val
    · rw [if_pos ha, h S hS, zero_mul]
    · rw [if_neg ha, one_mul]
      unfold ProductVector
      apply Finset.prod_eq_zero_iff.mpr
      have : ∃ z, a z ≠ 0 := by
        by_contra hc
        push Not at hc
        exact ha (funext hc)
      obtain ⟨z, hz⟩ := this
      exact ⟨z, Finset.mem_univ _, by simp [hz]⟩

lemma far_embed {n k : ℕ} (Φ : Instance n k 1) (ε : ℝ) (hfar : EpsilonFar Φ ε) :
    EpsilonFar (embed Φ) ε := by
  classical
  intro ψ hψ
  have h1 := hfar (fun _ _ => 1) (fun x => by simp [UnitState])
  refine h1.trans ?_
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro S hS
  unfold Violations at hS ⊢
  rw [Finset.mem_filter] at hS ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have hp : pval Φ S ≠ 0 := by
    intro hp; apply hS.2; rw [mulVec_d1, hp]; funext a; simp
  intro hzero
  let a : Config 2 S.val := fun z => if ψ z 0 ≠ 0 then 0 else 1
  have h := congrFun hzero a
  simp only [embed, Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at h
  rcases h with h | h
  · split_ifs at h
    · exact hp h
    · simp at h
  · unfold ProductVector at h
    rw [Finset.prod_eq_zero_iff] at h
    obtain ⟨z, _, hz⟩ := h
    simp only [a] at hz
    by_cases hz0 : ψ z 0 ≠ 0
    · rw [if_pos hz0] at hz; exact hz0 hz
    · rw [if_neg hz0] at hz
      push Not at hz0
      exact unit2_cases (ψ z) (hψ z) hz0 hz

lemma soundness_d1 (k : ℕ) (hk : 2 ≤ k) :
    ∃ A : ℝ, 0 < A ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ (n : ℕ), 1 ≤ n → ∀ Φ : Instance n k 1,
        EpsilonFar Φ ε →
          3 / 4 ≤ SubsetProbability Finset.univ (min n (SampleSize A ε))
            (fun C => ¬ Accepts Φ C) := by
  obtain ⟨A, hA, H⟩ := soundness_core k 2 hk le_rfl
  refine ⟨A, hA, ?_⟩
  intro ε hε hε1 n hn Φ hfar
  have := H ε hε hε1 n hn (embed Φ) (far_embed Φ ε hfar)
  have heq : (fun C => ¬ Accepts Φ C) = (fun C => ¬ Accepts (embed Φ) C) := by
    funext C
    rw [accepts_d1_iff, accepts_embed_iff (by omega)]
  rw [heq]; exact this

end DOne

lemma soundness (k d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    ∃ A : ℝ, 0 < A ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ (n : ℕ), 1 ≤ n → ∀ Φ : Instance n k d,
        EpsilonFar Φ ε →
          3 / 4 ≤ SubsetProbability Finset.univ (min n (SampleSize A ε))
            (fun C => ¬ Accepts Φ C) := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl : k = 1 := by omega
    exact ⟨2, by norm_num, soundness_k1 d hd⟩
  · rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · obtain rfl : d = 1 := by omega
      exact soundness_d1 k hk2
    · exact soundness_core k d hk2 hd2

end DenseProdQSAT.Testing.MainAux

open DenseProdQSAT.Testing DenseProdQSAT.Testing.MainAux in
theorem solution (k d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    ∃ A : ℝ, 0 < A ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      1 ≤ SampleSize A ε ∧ ∀ (n : ℕ), 1 ≤ n → ∀ Φ : Instance n k d,
        (ProductSatisfiable Φ →
          SubsetProbability Finset.univ (min n (SampleSize A ε)) (Accepts Φ) = 1) ∧
        (EpsilonFar Φ ε →
          3 / 4 ≤ SubsetProbability Finset.univ (min n (SampleSize A ε))
            (fun C => ¬ Accepts Φ C)) := by
  obtain ⟨A, hA, H⟩ := soundness k d hk hd
  refine ⟨A, hA, fun ε hε hε1 => ⟨sampleSize_pos A ε hA hε hε1, fun n hn Φ => ⟨?_, ?_⟩⟩⟩
  · intro h; exact completeness Φ h _
  · intro h; exact H ε hε hε1 n hn Φ h
