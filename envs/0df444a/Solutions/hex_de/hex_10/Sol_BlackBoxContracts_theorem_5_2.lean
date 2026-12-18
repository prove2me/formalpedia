-- Prove2me | solution 1 for BlackBoxContracts.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:05:41.37911+00:00
-- url     : https://prove2.me/submissions/746c70cb-ac7e-4bde-a331-9af5a4381327

import Mathlib
import Definitions.hex_8f.hex_de.Def_BlackBoxContracts_Model
import Definitions.hex_49.hex_f8.Def_BlackBoxContracts_RewardClasses
import Theorems.hex_08.hex_5a.Thm_BlackBoxContracts_lemma_5_3

set_option autoImplicit false

set_option linter.unusedSectionVars false
namespace BBCAux
open BlackBoxContracts

section
variable {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]

lemma others_union_own (M : Model ι T) (S : Finset T) (i : ι) :
    M.others S i ∪ M.own S i = S := by
  simp only [Model.others, Model.own]
  rw [Finset.union_comm]
  exact Finset.filter_union_filter_not_eq _ _

lemma sum_toReal_eq_one (D : PMF (Finset T)) : ∑ S, (D S).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top D a)]
  have : ∑ S, D S = 1 := by
    have h := D.tsum_coe
    rwa [tsum_fintype] at h
  simp [this]

lemma expect_pure (S0 : Finset T) (g : Finset T → ℝ) : expect (PMF.pure S0) g = g S0 := by
  unfold expect
  rw [Finset.sum_eq_single S0]
  · simp
  · intro b _ hb; simp [PMF.pure_apply, hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma expect_add (D : PMF (Finset T)) (g h : Finset T → ℝ) :
    expect D (fun S => g S + h S) = expect D g + expect D h := by
  unfold expect; rw [← Finset.sum_add_distrib]; congr 1; ext S; ring

lemma expect_sub (D : PMF (Finset T)) (g h : Finset T → ℝ) :
    expect D (fun S => g S - h S) = expect D g - expect D h := by
  unfold expect; rw [← Finset.sum_sub_distrib]; congr 1; ext S; ring

lemma expect_mul_left (D : PMF (Finset T)) (a : ℝ) (g : Finset T → ℝ) :
    expect D (fun S => a * g S) = a * expect D g := by
  unfold expect; rw [Finset.mul_sum]; congr 1; ext S; ring

lemma expect_const (D : PMF (Finset T)) (a : ℝ) : expect D (fun _ => a) = a := by
  unfold expect; rw [← Finset.sum_mul, sum_toReal_eq_one]; ring

lemma expect_mono (D : PMF (Finset T)) (g h : Finset T → ℝ) (hgh : ∀ S, D S ≠ 0 → g S ≤ h S) :
    expect D g ≤ expect D h := by
  unfold expect
  apply Finset.sum_le_sum
  intro S _
  by_cases hS : D S = 0
  · simp [hS]
  · exact mul_le_mul_of_nonneg_left (hgh S hS) ENNReal.toReal_nonneg

lemma expect_nonneg (D : PMF (Finset T)) (g : Finset T → ℝ) (hg : ∀ S, D S ≠ 0 → 0 ≤ g S) :
    0 ≤ expect D g := by
  have := expect_mono D (fun _ => 0) g hg
  rwa [expect_const] at this

lemma expect_congr (D : PMF (Finset T)) (g h : Finset T → ℝ) (hgh : ∀ S, D S ≠ 0 → g S = h S) :
    expect D g = expect D h :=
  le_antisymm (expect_mono D g h fun S hS => (hgh S hS).le)
    (expect_mono D h g fun S hS => (hgh S hS).ge)

/-- the union of the support of `D` -/
noncomputable def supp (D : PMF (Finset T)) : Finset T :=
  (Finset.univ.filter fun X : Finset T => D X ≠ 0).sup id

lemma subset_supp (D : PMF (Finset T)) (S : Finset T) (hS : D S ≠ 0) : S ⊆ supp D := by
  intro x hx
  unfold supp
  rw [Finset.mem_sup]
  exact ⟨S, by simp [hS], hx⟩

lemma mem_supp (D : PMF (Finset T)) (x : T) : x ∈ supp D ↔ ∃ S, D S ≠ 0 ∧ x ∈ S := by
  unfold supp
  rw [Finset.mem_sup]
  simp

lemma pne_pure_cce (M : Model ι T) (α : ι → ℝ) (S : Finset T) (h : M.IsPNE α S) :
    M.IsCCE α (PMF.pure S) := by
  intro i X hX
  rw [expect_pure, expect_pure]
  exact h i X hX

lemma pne_pure_ce (M : Model ι T) (α : ι → ℝ) (S : Finset T) (h : M.IsPNE α S) :
    M.IsCE α (PMF.pure S) := by
  intro i π hπ
  rw [expect_pure, expect_pure]
  apply h i
  apply hπ
  intro x hx
  simp only [Model.own, Finset.mem_filter] at hx
  simp [Model.actions, hx.2]

lemma principalUtilD_pure (M : Model ι T) (α : ι → ℝ) (S : Finset T) :
    M.principalUtilD α (PMF.pure S) = M.principalUtil α S := by
  unfold Model.principalUtilD; rw [expect_pure]

lemma own_subset_actions (M : Model ι T) (S : Finset T) (i : ι) : M.own S i ⊆ M.actions i := by
  intro x hx
  simp only [Model.own, Finset.mem_filter] at hx
  simp [Model.actions, hx.2]

end

lemma sSup_eq_of_cofinal (A B : Set ℝ) (hAB : ∀ a ∈ A, ∃ b ∈ B, a ≤ b)
    (hBA : ∀ b ∈ B, ∃ a ∈ A, b ≤ a) : sSup A = sSup B := by
  rcases A.eq_empty_or_nonempty with hA | hA
  · have hB : B = ∅ := by
      ext b; constructor
      · intro hb; obtain ⟨a, ha, _⟩ := hBA b hb; simp [hA] at ha
      · intro hb; simp at hb
    simp [hA, hB]
  have hB : B.Nonempty := by
    obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb, _⟩ := hAB a ha; exact ⟨b, hb⟩
  by_cases hbA : BddAbove A
  · have hbB : BddAbove B := by
      obtain ⟨u, hu⟩ := hbA
      exact ⟨u, fun b hb => by obtain ⟨a, ha, hba⟩ := hBA b hb; exact hba.trans (hu ha)⟩
    apply le_antisymm
    · apply csSup_le hA
      intro a ha; obtain ⟨b, hb, hab⟩ := hAB a ha
      exact hab.trans (le_csSup hbB hb)
    · apply csSup_le hB
      intro b hb; obtain ⟨a, ha, hba⟩ := hBA b hb
      exact hba.trans (le_csSup hbA ha)
  · have hbB : ¬ BddAbove B := by
      rintro ⟨u, hu⟩
      exact hbA ⟨u, fun a ha => by obtain ⟨b, hb, hab⟩ := hAB a ha; exact hab.trans (hu hb)⟩
    rw [Real.sSup_of_not_bddAbove hbA, Real.sSup_of_not_bddAbove hbB]

end BBCAux
namespace BBCAux
open BlackBoxContracts

lemma supermod_set {T : Type*} [DecidableEq T] (f : Finset T → ℝ) (hsup : IsSupermodular f)
    (b1 b2 Z : Finset T) (h12 : b1 ⊆ b2) (hZ : Disjoint Z b2) :
    f (b1 ∪ Z) - f b1 ≤ f (b2 ∪ Z) - f b2 := by
  induction Z using Finset.induction_on with
  | empty => simp
  | insert z Z hz ih =>
    have hd : Disjoint Z b2 := Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hZ
    have hzb : z ∉ b2 ∪ Z := by
      simp only [Finset.mem_union, not_or]
      exact ⟨Finset.disjoint_left.mp hZ (Finset.mem_insert_self _ _), hz⟩
    have h1 := hsup (b1 ∪ Z) (b2 ∪ Z) z (Finset.union_subset_union h12 le_rfl) hzb
    rw [Finset.union_insert, Finset.union_insert]; linarith [ih hd]

/-- the zero contract with the empty set is a PNE; utility 0 dominates negative-share cases -/
lemma neg_case {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]
    (owner : T → ι) (f : Finset T → ℝ) (c : T → ℝ) (hf0 : IsNonneg f) (hfn : IsNormalized f)
    (hc : ∀ j, 0 ≤ c j) (α : ι → ℝ) (D : PMF (Finset T)) (hneg : 1 - ∑ i, α i < 0) :
    ∃ (α' : ι → ℝ) (S' : Finset T), IsContract α' ∧ (Model.additive owner f c).IsPNE α' S' ∧
      (Model.additive owner f c).principalUtilD α D ≤ (Model.additive owner f c).principalUtil α' S' := by
  refine ⟨fun _ => 0, ∅, fun _ => ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · intro i X hX
    have h0 : (Model.additive owner f c).own ∅ i = ∅ := by ext x; simp [Model.own]
    rw [h0]
    simp only [Model.additive, zero_mul, Finset.sum_empty]
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ X) => hc j)]
  · unfold Model.principalUtilD Model.principalUtil
    simp only [Model.additive]
    rw [expect_mul_left]
    have : 0 ≤ expect D f := expect_nonneg D f (fun S _ => hf0 S)
    have h2 : f ∅ = 0 := hfn
    simp only [Finset.sum_const_zero, sub_zero, one_mul, h2]
    nlinarith
end BBCAux

open BlackBoxContracts BBCAux

theorem solution {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]
    (owner : T → ι) (f : Finset T → ℝ) (c : T → ℝ)
    (hf0 : IsNonneg f) (hfn : IsNormalized f) (hmono : IsMonotone f) (hsup : IsSupermodular f)
    (hc : ∀ j, 0 ≤ c j) :
    (∀ (α : ι → ℝ) (D : PMF (Finset T)), IsContract α → (Model.additive owner f c).IsCE α D →
      ∃ (α' : ι → ℝ) (S' : Finset T), IsContract α' ∧ (Model.additive owner f c).IsPNE α' S' ∧
        (Model.additive owner f c).principalUtilD α D ≤ (Model.additive owner f c).principalUtil α' S') ∧
    sSup {u : ℝ | ∃ (α : ι → ℝ) (D : PMF (Finset T)), IsContract α ∧
        (Model.additive owner f c).IsCE α D ∧ u = (Model.additive owner f c).principalUtilD α D} =
      sSup {u : ℝ | ∃ (α : ι → ℝ) (S : Finset T), IsContract α ∧
        (Model.additive owner f c).IsPNE α S ∧ u = (Model.additive owner f c).principalUtil α S} := by
  set M := Model.additive owner f c with hM
  have hcost : ∀ k Y, M.cost k Y = ∑ x ∈ Y, c x := fun _ _ => rfl
  have part1 : ∀ (α : ι → ℝ) (D : PMF (Finset T)), IsContract α → M.IsCE α D →
      ∃ (α' : ι → ℝ) (S' : Finset T), IsContract α' ∧ M.IsPNE α' S' ∧
        M.principalUtilD α D ≤ M.principalUtil α' S' := by
    intro α D hα hD
    by_cases hneg : 1 - ∑ i, α i < 0
    · exact neg_case owner f c hf0 hfn hc α D hneg
    push Not at hneg
    set Ts := supp D with hTs
    -- zero-share agents only use zero-cost actions in the support
    have hzero : ∀ j ∈ Ts, α (owner j) = 0 → c j = 0 := by
      intro j hj hαj
      obtain ⟨S0, hS0, hjS0⟩ := (mem_supp D j).1 hj
      set i := owner j
      have h := hD i (fun _ => ∅) (fun _ _ => Finset.empty_subset _)
      simp only [hαj, zero_mul, zero_sub, hcost, Finset.sum_empty] at h
      rw [expect_const] at h
      have h2 : expect D (fun S => ∑ x ∈ M.own S i, c x) ≤ 0 := by
        have := expect_sub D (fun _ => (0:ℝ)) (fun S => ∑ x ∈ M.own S i, c x)
        simp only [zero_sub, expect_const] at this
        have e : (expect D fun S => -∑ x ∈ M.own S i, c x) = - expect D (fun S => ∑ x ∈ M.own S i, c x) := by
          unfold expect; rw [← Finset.sum_neg_distrib]; congr 1; ext S; ring
        linarith
      unfold expect at h2
      have hnn : ∀ S ∈ (Finset.univ : Finset (Finset T)), 0 ≤ (D S).toReal * ∑ x ∈ M.own S i, c x :=
        fun S _ => mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun x _ => hc x)
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm h2 (Finset.sum_nonneg hnn))
        S0 (Finset.mem_univ _)
      have hpos : 0 < (D S0).toReal := ENNReal.toReal_pos hS0 (PMF.apply_ne_top D S0)
      have hsum : ∑ x ∈ M.own S0 i, c x = 0 := by
        rcases mul_eq_zero.1 hz with h | h
        · linarith
        · exact h
      have hjo : j ∈ M.own S0 i := by simp [hM, Model.own, Model.additive, hjS0, i]
      have := Finset.single_le_sum (fun x _ => hc x) hjo
      linarith [hc j]
    let F := Finset.univ.filter fun S : Finset T => Ts ⊆ S ∧ ∀ j ∈ S, α (owner j) = 0 → c j = 0
    have hTsF : Ts ∈ F := by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨le_rfl, hzero⟩
    let Φ : Finset T → ℝ := fun S => f S - ∑ k, M.cost k (M.own S k) / α k
    obtain ⟨Ss, hSsF, hSsmax⟩ := Finset.exists_max_image F Φ ⟨Ts, hTsF⟩
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hSsF
    obtain ⟨hTsSs, hSsz⟩ := hSsF
    refine ⟨α, Ss, hα, ?_, ?_⟩
    · intro i X hX
      by_cases hαi : α i = 0
      · have hc0 : M.cost i (M.own Ss i) = 0 := by
          rw [hcost]
          apply Finset.sum_eq_zero
          intro x hx
          simp only [hM, Model.own, Model.additive, Finset.mem_filter] at hx
          exact hSsz x hx.1 (by rw [hx.2]; exact hαi)
        rw [hαi, hc0, hcost]
        simp only [zero_mul, zero_sub, sub_zero, neg_nonpos]
        exact Finset.sum_nonneg fun x _ => hc x
      have hαpos : 0 < α i := lt_of_le_of_ne (hα i).1 (Ne.symm hαi)
      have hS : ∀ j, j ≠ i → M.own ((Finset.univ.filter fun X : Finset T => D X ≠ 0).sup id) j ⊆ Ss := by
        intro j _ x hx
        simp only [hM, Model.own, Model.additive, Finset.mem_filter] at hx
        exact hTsSs hx.1
      obtain ⟨Xb, hXb, hTX, hbest⟩ :=
        lemma_5_3 owner f c α D hf0 hfn hmono hsup hc hα hD i Ss hS
      change M.own Ts i ⊆ Xb at hTX
      have hXi : ∀ x ∈ Xb, owner x = i := by
        intro x hx; have := hXb hx
        exact (Finset.mem_filter.1 this).2
      set S2 := M.others Ss i ∪ Xb with hS2
      have hS2F : S2 ∈ F := by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro x hx
          by_cases hxi : owner x = i
          · exact Finset.mem_union_right _ (hTX (by simp [hM, Model.own, Model.additive, hx, hxi]))
          · exact Finset.mem_union_left _ (by
              simp [hM, Model.others, Model.additive, hTsSs hx, hxi])
        · intro x hx hαx
          rcases Finset.mem_union.1 hx with hx | hx
          · simp only [hM, Model.others, Model.additive, Finset.mem_filter] at hx
            exact hSsz x hx.1 hαx
          · exact absurd (by rw [← hXi x hx]; exact hαx) hαi
      have hle := hSsmax S2 hS2F
      have hown2 : ∀ k, M.own S2 k = if k = i then Xb else M.own Ss k := by
        intro k; ext x
        simp only [hS2, hM, Model.own, Model.others, Model.additive, Finset.mem_filter,
          Finset.mem_union]
        split_ifs with hk
        · subst hk
          constructor
          · rintro ⟨h | h, h2⟩
            · exact absurd h2 h.2
            · exact h
          · intro h; exact ⟨Or.inr h, hXi x h⟩
        · simp only [Finset.mem_filter]
          constructor
          · rintro ⟨h | h, h2⟩
            · exact ⟨h.1, h2⟩
            · exact absurd (h2.symm.trans (hXi x h)) hk
          · rintro ⟨h, h2⟩; exact ⟨Or.inl ⟨h, by rw [h2]; exact hk⟩, h2⟩
      have hsumdiff : ∑ k, M.cost k (M.own S2 k) / α k - ∑ k, M.cost k (M.own Ss k) / α k =
          M.cost i Xb / α i - M.cost i (M.own Ss i) / α i := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · rw [hown2]; simp
        · intro k _ hk; rw [hown2]; simp [hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp only [Φ] at hle
      have hkey : α i * f S2 - M.cost i Xb ≤ α i * f Ss - M.cost i (M.own Ss i) := by
        have h3 : f S2 - f Ss ≤ M.cost i Xb / α i - M.cost i (M.own Ss i) / α i := by linarith
        have h4 := mul_le_mul_of_nonneg_left h3 hαpos.le
        rw [mul_sub, mul_sub, mul_div_cancel₀ _ hαi, mul_div_cancel₀ _ hαi] at h4
        linarith
      have hb := hbest X hX
      have e1 : M.others Ss i ∪ M.own Ss i = Ss := others_union_own M Ss i
      rw [e1]
      have e2 : X ∪ M.others Ss i = M.others Ss i ∪ X := Finset.union_comm _ _
      have e3 : Xb ∪ M.others Ss i = S2 := Finset.union_comm _ _
      rw [e2, e3] at hb
      show α i * f (M.others Ss i ∪ X) - M.cost i X ≤ α i * f Ss - M.cost i (M.own Ss i)
      linarith
    · unfold Model.principalUtilD Model.principalUtil
      rw [expect_mul_left]
      have h1 : expect D M.f ≤ M.f Ss := by
        have := expect_mono D M.f (fun _ => M.f Ss)
          (fun S hS => hmono _ _ ((subset_supp D S hS).trans hTsSs))
        rwa [expect_const] at this
      exact mul_le_mul_of_nonneg_left h1 hneg
  refine ⟨part1, ?_⟩
  apply sSup_eq_of_cofinal
  · rintro u ⟨α, D, hα, hD, rfl⟩
    obtain ⟨α', S', hα', hS', hle⟩ := part1 α D hα hD
    exact ⟨_, ⟨α', S', hα', hS', rfl⟩, hle⟩
  · rintro u ⟨α, S, hα, hS, rfl⟩
    exact ⟨_, ⟨α, PMF.pure S, hα, pne_pure_ce M α S hS, rfl⟩, by rw [principalUtilD_pure]⟩
