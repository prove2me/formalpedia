-- Prove2me | solution 1 for GradDynFPA.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:06:15.095438+00:00
-- url     : https://prove2.me/submissions/5609a7e5-5c0b-4ad2-b3ba-d544a1ce3218

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential
import Definitions.hex_13.hex_f2.Def_GradDynFPA_IsOGARun
import Theorems.hex_05.hex_38.Thm_GradDynFPA_lemma_D_2
import Theorems.hex_34.hex_35.Thm_GradDynFPA_lemma_A_1
import Theorems.hex_7f.hex_24.Thm_GradDynFPA_oga_aggregate_regret
import Theorems.hex_37.hex_f0.Thm_GradDynFPA_tangentCone_criterion

universe u v

open GradDynFPA Finset

namespace T32

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

/-! ### The Euclidean norm on profiles -/

noncomputable def PE : Profile A →ₗ[ℝ] EuclideanSpace ℝ (Σ i, A i) where
  toFun v := WithLp.toLp 2 (fun p => v p.1 p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma PE_apply (v : Profile A) (p : Σ i, A i) : (PE v).ofLp p = v p.1 p.2 := rfl

noncomputable def pdot (v w : Profile A) : ℝ := ∑ i, ∑ a, v i a * w i a

lemma pl2_eq (v : Profile A) : pl2 v = ‖PE v‖ := by
  rw [EuclideanSpace.norm_eq, pl2]
  congr 1
  simp [PE_apply, Fintype.sum_sigma]

lemma pdot_eq (v w : Profile A) : pdot v w = inner ℝ (PE v) (PE w) := by
  simp [pdot, PE_apply, PiLp.inner_apply, Fintype.sum_sigma, mul_comm]

lemma pl2_nonneg (v : Profile A) : 0 ≤ pl2 v := Real.sqrt_nonneg _

lemma abs_pdot_le (v w : Profile A) : |pdot v w| ≤ pl2 v * pl2 w := by
  rw [pdot_eq, pl2_eq, pl2_eq]; exact abs_real_inner_le_norm _ _

lemma pl2_add_le (v w : Profile A) : pl2 (v + w) ≤ pl2 v + pl2 w := by
  rw [pl2_eq, pl2_eq, pl2_eq, map_add]; exact norm_add_le _ _

lemma pl2_smul (c : ℝ) (v : Profile A) : pl2 (c • v) = |c| * pl2 v := by
  rw [pl2_eq, pl2_eq, map_smul, norm_smul, Real.norm_eq_abs]

lemma pl2_sum_le {κ : Type*} (s : Finset κ) (f : κ → Profile A) :
    pl2 (∑ k ∈ s, f k) ≤ ∑ k ∈ s, pl2 (f k) := by
  rw [pl2_eq, map_sum]; simp only [pl2_eq]; exact norm_sum_le _ _

lemma pl2_sub_rev (v w : Profile A) : pl2 (v - w) = pl2 (w - v) := by
  rw [pl2_eq, pl2_eq, map_sub, map_sub, norm_sub_rev]

lemma sq_le_sum_abs {α : Type*} [Fintype α] (f : α → ℝ) : ∑ a, f a ^ 2 ≤ (∑ a, |f a|) ^ 2 := by
  calc ∑ a, f a ^ 2 = ∑ a, |f a| ^ 2 := sum_congr rfl fun a _ => (sq_abs _).symm
    _ ≤ _ := sum_sq_le_sq_sum_of_nonneg fun a _ => abs_nonneg _

lemma pl2_le_l1 (v : Profile A) : pl2 v ≤ ∑ i, ∑ a, |v i a| := by
  unfold pl2
  rw [Real.sqrt_le_left (sum_nonneg fun i _ => sum_nonneg fun a _ => abs_nonneg _)]
  calc ∑ i, ∑ a, v i a ^ 2 ≤ ∑ i, (∑ a, |v i a|) ^ 2 :=
        sum_le_sum fun i _ => sq_le_sum_abs _
    _ ≤ _ := sum_sq_le_sq_sum_of_nonneg fun i _ => sum_nonneg fun a _ => abs_nonneg _

lemma pl2_le_blocks (v : Profile A) : pl2 v ≤ ∑ i, l2 (v i) := by
  unfold pl2
  refine Real.sqrt_le_iff.2 ⟨sum_nonneg fun i _ => Real.sqrt_nonneg _, ?_⟩
  calc ∑ i, ∑ a, v i a ^ 2 = ∑ i, l2 (v i) ^ 2 := by
        refine sum_congr rfl fun i _ => ?_
        rw [l2, Real.sq_sqrt (sum_nonneg fun a _ => sq_nonneg _)]
    _ ≤ _ := sum_sq_le_sq_sum_of_nonneg fun i _ => Real.sqrt_nonneg _

lemma le_one_of_simplex {α : Type*} [Fintype α] {y : α → ℝ} (hy : y ∈ stdSimplex ℝ α) (a : α) :
    y a ≤ 1 := by
  have := single_le_sum (f := y) (fun b _ => hy.1 b) (mem_univ a)
  rw [hy.2] at this; exact this

lemma pl2_diam {x y : Profile A} (hx : x ∈ mixedProfiles A) (hy : y ∈ mixedProfiles A) :
    pl2 (x - y) ≤ 2 * Fintype.card ι := by
  refine (pl2_le_l1 _).trans ?_
  calc ∑ i, ∑ a, |(x - y) i a| ≤ ∑ i, ∑ a, (x i a + y i a) := by
        refine sum_le_sum fun i _ => sum_le_sum fun a _ => ?_
        simp only [Pi.sub_apply]
        rw [abs_le]; constructor <;> linarith [(hx i).1 a, (hy i).1 a]
    _ = 2 * Fintype.card ι := by
        simp only [sum_add_distrib, (hx _).2, (hy _).2, sum_const, card_univ, nsmul_eq_mul]
        ring

/-! ### Tangent cones -/

lemma tc_sum_zero {y v : Profile A}
    (hv : v ∈ tangentCone (mixedProfiles A) y) (hy : y ∈ mixedProfiles A) (i : ι) :
    ∑ a, v i a = 0 := by
  have hcont : Continuous (fun v : Profile A => ∑ a, v i a) := by fun_prop
  have hclosed : IsClosed {v : Profile A | ∑ a, v i a = 0} := isClosed_eq hcont continuous_const
  refine closure_minimal ?_ hclosed hv
  rintro _ ⟨y', hy', γ, _, rfl⟩
  simp only [Set.mem_ofPred_eq, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← mul_sum,
    sum_sub_distrib, (hy' i).2, (hy i).2, sub_self, mul_zero]

lemma tc_nonneg {y v : Profile A}
    (hv : v ∈ tangentCone (mixedProfiles A) y) (i : ι) (a : A i) (hya : y i a = 0) :
    0 ≤ v i a := by
  have hcont : Continuous (fun v : Profile A => v i a) := by fun_prop
  have hclosed : IsClosed {v : Profile A | 0 ≤ v i a} := isClosed_le continuous_const hcont
  refine closure_minimal ?_ hclosed hv
  rintro _ ⟨y', hy', γ, hγ, rfl⟩
  simp only [Set.mem_ofPred_eq, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hya, sub_zero]
  exact mul_nonneg hγ ((hy' i).1 a)

lemma tc_crit (x v : Profile A) (hx : x ∈ mixedProfiles A) (h1 : ∀ i, ∑ a, v i a = 0)
    (h2 : ∀ i a, x i a = 0 → 0 ≤ v i a) : v ∈ tangentCone (mixedProfiles A) x :=
  (tangentCone_criterion.{0, u, v}).2 x v hx h1 h2

/-! ### Bounds on utility gradients and on rates -/

noncomputable def UG (u : ι → (∀ i, A i) → ℝ) (x : Profile A) : Profile A := fun i => utilGrad u i x

noncomputable def Gu (u : ι → (∀ i, A i) → ℝ) : ℝ := ∑ i, ∑ _ai : A i, ∑ a, |u i a|

noncomputable def LU (u : ι → (∀ i, A i) → ℝ) : ℝ :=
  ∑ i, (∑ j, (Fintype.card (A j) : ℝ)) * ∑ a, |u i a|

lemma Gu_nonneg (u : ι → (∀ i, A i) → ℝ) : 0 ≤ Gu u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

lemma LU_nonneg (u : ι → (∀ i, A i) → ℝ) : 0 ≤ LU u :=
  sum_nonneg fun _ _ => mul_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (sum_nonneg fun _ _ => abs_nonneg _)

lemma utilGrad_abs_le (u : ι → (∀ i, A i) → ℝ) (i : ι) {x : Profile A}
    (hx : x ∈ mixedProfiles A) (ai : A i) : |utilGrad u i x ai| ≤ ∑ a, |u i a| := by
  unfold utilGrad
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun a _ => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun a _ _ => abs_nonneg (u i a))
  rw [abs_mul]
  have hp : |∏ j ∈ univ.erase i, x j (a j)| ≤ 1 := by
    rw [abs_prod]
    exact prod_le_one (fun j _ => abs_nonneg _) fun j _ => by
      rw [abs_of_nonneg ((hx j).1 _)]; exact le_one_of_simplex (hx j) _
  calc |∏ j ∈ univ.erase i, x j (a j)| * |u i a| ≤ 1 * |u i a| :=
        mul_le_mul_of_nonneg_right hp (abs_nonneg _)
    _ = |u i a| := one_mul _

lemma UG_bound (u : ι → (∀ i, A i) → ℝ) {x : Profile A} (hx : x ∈ mixedProfiles A) :
    pl2 (UG u x) ≤ Gu u :=
  (pl2_le_l1 _).trans (sum_le_sum fun i _ => sum_le_sum fun ai _ => utilGrad_abs_le u i hx ai)

lemma UG_lip (u : ι → (∀ i, A i) → ℝ) {x y : Profile A} (hx : x ∈ mixedProfiles A)
    (hy : y ∈ mixedProfiles A) : pl2 (UG u x - UG u y) ≤ LU u * pl2 (x - y) := by
  refine (pl2_le_blocks _).trans ?_
  rw [LU, sum_mul]
  refine sum_le_sum fun i _ => ?_
  exact (lemma_A_1 u i).2 (∑ a, |u i a|)
    (fun a => single_le_sum (f := fun a => |u i a|) (fun _ _ => abs_nonneg _) (mem_univ a))
    x hx y hy

lemma grad_bound (h : Profile A → ℝ) (L : ℝ) (hlip : IsLipDiffP h L) :
    ∃ B, 0 ≤ B ∧ ∀ x ∈ mixedProfiles A, pl2 (pgrad h x) ≤ B := by
  by_cases hne : ∃ x0, x0 ∈ mixedProfiles A
  · obtain ⟨x0, hx0⟩ := hne
    refine ⟨pl2 (pgrad h x0) + |L| * (2 * Fintype.card ι),
      add_nonneg (pl2_nonneg _) (mul_nonneg (abs_nonneg _) (by positivity)), fun x hx => ?_⟩
    have h1 : pgrad h x = pgrad h x0 + (pgrad h x - pgrad h x0) := by abel
    rw [h1]
    refine (pl2_add_le _ _).trans (add_le_add le_rfl ?_)
    calc pl2 (pgrad h x - pgrad h x0) ≤ L * pl2 (x - x0) := hlip.2 x hx x0 hx0
      _ ≤ |L| * pl2 (x - x0) := mul_le_mul_of_nonneg_right (le_abs_self _) (pl2_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pl2_diam hx hx0) (abs_nonneg _)
  · push Not at hne
    exact ⟨0, le_rfl, fun x hx => absurd hx (hne x)⟩

lemma rate_eq (u : ι → (∀ i, A i) → ℝ) (h : Profile A → ℝ) (x : Profile A) :
    rate u h x = pdot (pgrad h x) (UG u x) := rfl

lemma pdot_split (a b c d : Profile A) : pdot a c - pdot b d = pdot (a - b) c + pdot b (c - d) := by
  simp only [pdot, Pi.sub_apply, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma rate_lip (u : ι → (∀ i, A i) → ℝ) (h : Profile A → ℝ) (L : ℝ) (hlip : IsLipDiffP h L) :
    ∃ W, 0 ≤ W ∧ ∀ x ∈ mixedProfiles A, ∀ y ∈ mixedProfiles A,
      |rate u h x - rate u h y| ≤ W * pl2 (x - y) := by
  obtain ⟨B, hB0, hB⟩ := grad_bound h L hlip
  refine ⟨|L| * Gu u + B * LU u, add_nonneg (mul_nonneg (abs_nonneg _) (Gu_nonneg u))
    (mul_nonneg hB0 (LU_nonneg u)), fun x hx y hy => ?_⟩
  rw [rate_eq, rate_eq, pdot_split]
  have hd := pl2_nonneg (x - y)
  have h1 : pl2 (pgrad h x - pgrad h y) ≤ |L| * pl2 (x - y) :=
    (hlip.2 x hx y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hd)
  have h2 := UG_bound u hx
  have h3 := hB y hy
  have h4 := UG_lip u hx hy
  calc |pdot (pgrad h x - pgrad h y) (UG u x) + pdot (pgrad h y) (UG u x - UG u y)|
      ≤ |pdot (pgrad h x - pgrad h y) (UG u x)| + |pdot (pgrad h y) (UG u x - UG u y)| :=
        abs_add_le _ _
    _ ≤ pl2 (pgrad h x - pgrad h y) * pl2 (UG u x) + pl2 (pgrad h y) * pl2 (UG u x - UG u y) :=
        add_le_add (abs_pdot_le _ _) (abs_pdot_le _ _)
    _ ≤ (|L| * pl2 (x - y)) * Gu u + B * (LU u * pl2 (x - y)) :=
        add_le_add (mul_le_mul h1 h2 (pl2_nonneg _) (by positivity))
          (mul_le_mul h3 h4 (pl2_nonneg _) hB0)
    _ = (|L| * Gu u + B * LU u) * pl2 (x - y) := by ring

/-! ### The weights `ε_l = (1 + λ)^{K-1-l}` -/

lemma geom (lam : ℝ) (K : ℕ) : ∀ k m : ℕ, m + 1 + k = K →
    ∑ l ∈ Ico (m + 1) K, lam * (1 + lam) ^ (K - 1 - l) = (1 + lam) ^ k - 1 := by
  intro k
  induction k with
  | zero => intro m hm; subst hm; simp
  | succ k ih =>
    intro m hm
    rw [sum_eq_sum_Ico_succ_bot (by omega), ih (m + 1) (by omega)]
    have : K - 1 - (m + 1) = k := by omega
    rw [this, pow_succ]; ring

lemma S_anti (S E : ℕ → ∀ i, Finset (A i)) (K : ℕ)
    (hSucc : ∀ l < K, ∀ i, S (l + 1) i = S l i \ E l i) :
    ∀ l ≤ K, ∀ i, S K i ⊆ S l i := by
  have : ∀ n l, l + n ≤ K → ∀ i, S (l + n) i ⊆ S l i := by
    intro n
    induction n with
    | zero => intro l _ i; exact subset_rfl
    | succ n ih =>
      intro l hl i
      have := hSucc (l + n) (by omega) i
      rw [← add_assoc, this]
      exact sdiff_subset.trans (ih l (by omega) i)
  intro l hl i
  have := this (K - l) l (by omega) i
  rwa [show l + (K - l) = K by omega] at this

lemma outcome (K : ℕ) (S E : ℕ → ∀ i, Finset (A i)) (hS0 : ∀ i, S 0 i = univ)
    (hSucc : ∀ l < K, ∀ i, S (l + 1) i = S l i \ E l i)
    (W : ℕ → ℝ) (hW0 : ∀ l, 0 ≤ W l) (lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam : ∀ l < K, 2 * W l * Fintype.card ι ≤ lam) (a : ∀ j, A j) :
    (if ∃ i, a i ∈ univ \ S K i then (1:ℝ) else 0) ≤
      ∑ l ∈ range K, (1 + lam) ^ (K - 1 - l) * ((if ∃ i, a i ∈ E l i then 1 else 0) -
        ∑ i, 2 * W l * (if a i ∉ S l i then 1 else 0)) := by
  classical
  have hI0 : ∀ l, 0 ≤ (if ∃ i, a i ∈ E l i then (1:ℝ) else 0) := fun l => by
    split_ifs <;> norm_num
  have hpen_le : ∀ l < K, ∑ i, 2 * W l * (if a i ∉ S l i then (1:ℝ) else 0) ≤ lam := by
    intro l hl
    refine le_trans ?_ (hlam l hl)
    calc ∑ i, 2 * W l * (if a i ∉ S l i then (1:ℝ) else 0) ≤ ∑ _i : ι, 2 * W l :=
          sum_le_sum fun i _ => by
            have := hW0 l
            split_ifs <;> nlinarith
      _ = 2 * W l * Fintype.card ι := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  have hpen0 : ∀ l, (∀ i, a i ∈ S l i) →
      ∑ i, 2 * W l * (if a i ∉ S l i then (1:ℝ) else 0) = 0 := by
    intro l hl
    exact sum_eq_zero fun i _ => by simp [hl i]
  have hε : ∀ l, 0 < (1 + lam) ^ (K - 1 - l) := fun l => pow_pos (by linarith) _
  split_ifs with hK
  · obtain ⟨i0, hi0⟩ := hK
    have hKpos : 0 < K := by
      rcases Nat.eq_zero_or_pos K with h0 | h0
      · subst h0; simp [hS0] at hi0
      · exact h0
    have hPK : ∃ l, ∃ i, a i ∉ S (l + 1) i :=
      ⟨K - 1, i0, by rw [show K - 1 + 1 = K by omega]; exact (mem_sdiff.1 hi0).2⟩
    set m := Nat.find hPK with hmdef
    have hm_spec := Nat.find_spec hPK
    have hm_min : ∀ l < m, ¬ ∃ i, a i ∉ S (l + 1) i := fun l hl => Nat.find_min hPK hl
    have hmK : m < K := by
      have := Nat.find_min' hPK (⟨i0, by rw [show K - 1 + 1 = K by omega]; exact (mem_sdiff.1 hi0).2⟩ :
        ∃ i, a i ∉ S (K - 1 + 1) i)
      omega
    have hin : ∀ l ≤ m, ∀ i, a i ∈ S l i := by
      intro l hl i
      cases l with
      | zero => rw [hS0]; exact mem_univ _
      | succ l =>
        have := hm_min l (by omega)
        push Not at this
        exact this i
    have hIm : (if ∃ i, a i ∈ E m i then (1:ℝ) else 0) = 1 := by
      rw [if_pos]
      obtain ⟨i, hi⟩ := hm_spec
      refine ⟨i, ?_⟩
      rw [hSucc m hmK i] at hi
      by_contra hE
      exact hi (mem_sdiff.2 ⟨hin m le_rfl i, hE⟩)
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le m) hmK.le,
      sum_eq_sum_Ico_succ_bot hmK, hIm, hpen0 m (hin m le_rfl)]
    have hlow : 0 ≤ ∑ l ∈ Ico 0 m, (1 + lam) ^ (K - 1 - l) *
        ((if ∃ i, a i ∈ E l i then (1:ℝ) else 0) - ∑ i, 2 * W l * (if a i ∉ S l i then 1 else 0)) := by
      refine sum_nonneg fun l hl => ?_
      rw [hpen0 l (hin l (mem_Ico.1 hl).2.le), sub_zero]
      exact mul_nonneg (hε l).le (hI0 l)
    have hhigh : ∑ l ∈ Ico (m + 1) K, -(lam * (1 + lam) ^ (K - 1 - l)) ≤
        ∑ l ∈ Ico (m + 1) K, (1 + lam) ^ (K - 1 - l) *
        ((if ∃ i, a i ∈ E l i then (1:ℝ) else 0) - ∑ i, 2 * W l * (if a i ∉ S l i then 1 else 0)) := by
      refine sum_le_sum fun l hl => ?_
      have h1 := hpen_le l (mem_Ico.1 hl).2
      have h2 := hI0 l
      have h3 := (hε l).le
      nlinarith
    rw [sum_neg_distrib, geom lam K (K - 1 - m) m (by omega)] at hhigh
    linarith
  · push Not at hK
    refine sum_nonneg fun l hl => ?_
    have hl' : l ≤ K := (mem_range.1 hl).le
    rw [hpen0 l (fun i => S_anti S E K hSucc l hl' i (by simpa using hK i)), sub_zero]
    exact mul_nonneg (hε l).le (hI0 l)

lemma mixedProfiles_eq : mixedProfiles A = Set.univ.pi (fun i => stdSimplex ℝ (A i)) := by
  ext x; simp [mixedProfiles]

lemma isCompact_mixed : IsCompact (mixedProfiles A) := by
  rw [mixedProfiles_eq]; exact isCompact_univ_pi fun i => isCompact_stdSimplex ℝ (A i)

end T32

open T32 in
theorem solution {ι : Type u} [Fintype ι] [DecidableEq ι] {A : ι → Type v}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ i, A i) → ℝ)
    (K : ℕ) (S E : ℕ → ∀ i, Finset (A i))
    (h : (l : ℕ) → Profile (fun i => {a // a ∈ S l i}) → ℝ)
    (hh : ℕ → Profile A → ℝ)
    (hS0 : ∀ i, S 0 i = univ)
    (hES : ∀ l < K, ∀ i, E l i ⊆ S l i)
    (hSucc : ∀ l < K, ∀ i, S (l + 1) i = S l i \ E l i)
    (helim : ∀ l < K, EliminatesViaPotential (subUtil u (S l))
      (fun i => univ.filter (fun b : {a // a ∈ S l i} => b.1 ∈ E l i)) (h l))
    (hext : ∀ l < K, ∀ y ∈ mixedProfiles (fun i => {a // a ∈ S l i}),
      hh l (pad (S l) y) = h l y)
    (htan : ∀ l < K, IsTangentialP (hh l))
    (hlip : ∀ l < K, LipschitzDifferentiableP (hh l))
    (hzero : ∀ l < K, ∀ x ∈ mixedProfiles A, (∀ i, ∀ a ∉ S l i, x i a = 0) →
      ∀ i, ∀ a ∉ S l i, pgrad (hh l) x i a = 0) :
    (∃ ε : ℕ → ℝ, (∀ l < K, 0 < ε l) ∧ ∀ x ∈ mixedProfiles A,
      elimMass (fun i => univ \ S K i) x ≤
        ∑ l ∈ range K, ∑ i, ∑ a, (ε l * pgrad (hh l) x i a) * utilGrad u i x a) ∧
    (∃ C : ℝ, ∀ T : ℕ, 1 ≤ T → ∀ (η : Unit → ℕ → ℝ) (x : ℕ → Profile A),
      IsOGARun u (fun _ => some ()) η T x →
        ∑ a : (∀ j, A j), timeAvg x T a * (if ∃ i, a i ∉ S K i then 1 else 0) ≤
          C * (1 / ((T : ℝ) * η () T) + (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T, η () t)) := by
  classical
  -- Lipschitz moduli of the potentials and of their rates
  have hLex : ∀ l, ∃ L : ℝ, l < K → IsLipDiffP (hh l) L := by
    intro l
    by_cases hl : l < K
    · obtain ⟨L, hL⟩ := hlip l hl; exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h' => absurd h' hl⟩
  choose L hL using hLex
  have hWex : ∀ l, ∃ W : ℝ, 0 ≤ W ∧ (l < K → ∀ x ∈ mixedProfiles A, ∀ y ∈ mixedProfiles A,
      |rate u (hh l) x - rate u (hh l) y| ≤ W * pl2 (x - y)) := by
    intro l
    by_cases hl : l < K
    · obtain ⟨W, hW0, hW⟩ := rate_lip u (hh l) (L l) (hL l hl); exact ⟨W, hW0, fun _ => hW⟩
    · exact ⟨0, le_rfl, fun h' => absurd h' hl⟩
  choose W hW0 hW using hWex
  set lam : ℝ := 2 * Fintype.card ι * ∑ l ∈ range K, W l with hlamdef
  have hlam0 : 0 ≤ lam := by
    rw [hlamdef]; exact mul_nonneg (by positivity) (sum_nonneg fun l _ => hW0 l)
  have hlam : ∀ l < K, 2 * W l * Fintype.card ι ≤ lam := by
    intro l hl
    have := single_le_sum (f := W) (fun l _ => hW0 l) (mem_range.2 hl)
    rw [hlamdef]
    have hc : (0:ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    nlinarith
  set ε : ℕ → ℝ := fun l => (1 + lam) ^ (K - 1 - l) with hεdef
  have hεpos : ∀ l, 0 < ε l := fun l => pow_pos (by linarith) _
  -- Part 1 in the form `elimMass ≤ ∑ ε_l rate_l`
  have hpart1 : ∀ x ∈ mixedProfiles A,
      elimMass (fun i => univ \ S K i) x ≤ ∑ l ∈ range K, ε l * rate u (hh l) x := by
    intro x hx
    have hD2 : ∀ l ∈ range K, ∑ a : (∀ j, A j), (∏ j, x j (a j)) *
        ((if ∃ i, a i ∈ E l i then 1 else 0) - ∑ i, 2 * W l * (if a i ∉ S l i then 1 else 0)) ≤
          rate u (hh l) x := fun l hl =>
      lemma_D_2 u (S l) (E l) (h l) (hh l) (hES l (mem_range.1 hl)) (helim l (mem_range.1 hl))
        (hext l (mem_range.1 hl)) (hlip l (mem_range.1 hl)) (htan l (mem_range.1 hl))
        (hzero l (mem_range.1 hl)) (W l) (hW0 l) (hW l (mem_range.1 hl)) x hx
    calc elimMass (fun i => univ \ S K i) x
        ≤ ∑ a : (∀ j, A j), (∏ j, x j (a j)) * ∑ l ∈ range K, ε l *
            ((if ∃ i, a i ∈ E l i then 1 else 0) - ∑ i, 2 * W l * (if a i ∉ S l i then 1 else 0)) := by
          unfold elimMass
          refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (outcome K S E hS0 hSucc W hW0 lam hlam0 hlam a)
            (prod_nonneg fun j _ => (hx j).1 _)
      _ = ∑ l ∈ range K, ε l * ∑ a : (∀ j, A j), (∏ j, x j (a j)) *
            ((if ∃ i, a i ∈ E l i then 1 else 0) - ∑ i, 2 * W l * (if a i ∉ S l i then 1 else 0)) := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun l _ => sum_congr rfl fun a _ => by ring
      _ ≤ _ := sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hD2 l hl) (hεpos l).le
  have hrate_form : ∀ x : Profile A, ∑ l ∈ range K, ε l * rate u (hh l) x =
      ∑ l ∈ range K, ∑ i, ∑ a, (ε l * pgrad (hh l) x i a) * utilGrad u i x a := by
    intro x
    unfold rate
    simp only [mul_sum]
    exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring
  refine ⟨⟨ε, fun l _ => hεpos l, fun x hx => (hpart1 x hx).trans (le_of_eq (hrate_form x))⟩, ?_⟩
  -- Part 2: the aggregate potential `H = ∑ ε_l ĥ_l`
  set H : Profile A → ℝ := fun z => ∑ l ∈ range K, ε l * hh l z with hHdef
  have hdiffH : ∀ x ∈ mixedProfiles A,
      HasFDerivAt H (∑ l ∈ range K, ε l • fderiv ℝ (hh l) x) x := by
    intro x hx
    exact HasFDerivAt.fun_sum fun l hl =>
      ((htan l (mem_range.1 hl) x hx).1.hasFDerivAt.const_mul (ε l))
  have hpgH : ∀ x ∈ mixedProfiles A, ∀ i a,
      pgrad H x i a = ∑ l ∈ range K, ε l * pgrad (hh l) x i a := by
    intro x hx i a
    unfold pgrad
    rw [(hdiffH x hx).fderiv]
    simp
  have htanH : IsTangentialP H := by
    intro x hx
    refine ⟨(hdiffH x hx).differentiableAt, tc_crit x _ hx (fun i => ?_) (fun i a hxa => ?_)⟩
    · rw [sum_congr rfl (fun a _ => hpgH x hx i a), sum_comm]
      refine sum_eq_zero fun l hl => ?_
      rw [← mul_sum, tc_sum_zero (htan l (mem_range.1 hl) x hx).2 hx i, mul_zero]
    · rw [hpgH x hx i a]
      exact sum_nonneg fun l hl => mul_nonneg (hεpos l).le
        (tc_nonneg (htan l (mem_range.1 hl) x hx).2 i a hxa)
  set LH : ℝ := ∑ l ∈ range K, ε l * |L l| with hLHdef
  have hLH0 : 0 ≤ LH := sum_nonneg fun l _ => mul_nonneg (hεpos l).le (abs_nonneg _)
  have hlipH : IsLipDiffP H LH := by
    refine ⟨fun x hx => (hdiffH x hx).differentiableAt, fun x hx y hy => ?_⟩
    have heq : pgrad H x - pgrad H y =
        ∑ l ∈ range K, ε l • (pgrad (hh l) x - pgrad (hh l) y) := by
      funext i a
      simp only [Pi.sub_apply, hpgH x hx, hpgH y hy, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_sub, sum_sub_distrib]
    rw [heq, hLHdef, sum_mul]
    refine (pl2_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
    rw [pl2_smul, abs_of_pos (hεpos l), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hεpos l).le
    exact ((hL l (mem_range.1 hl)).2 x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (pl2_nonneg _))
  -- oscillation of `H` on the compact set `X`
  have hcont : ContinuousOn H (mixedProfiles A) := fun x hx =>
    (hdiffH x hx).continuousAt.continuousWithinAt
  obtain ⟨Bd, hBd⟩ := isCompact_mixed.exists_bound_of_continuousOn hcont
  set M : ℝ := 2 * |Bd| with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hM : ∀ y ∈ mixedProfiles A, ∀ z ∈ mixedProfiles A, H y - H z ≤ M := by
    intro y hy z hz
    have h1 := hBd y hy; have h2 := hBd z hz
    rw [Real.norm_eq_abs] at h1 h2
    have := le_abs_self Bd
    linarith [le_abs_self (H y), neg_abs_le (H z)]
  set G : ℝ := Gu u
  refine ⟨M + 2 * LH * G ^ 2, fun T hT η x hrun => ?_⟩
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  have hTmem : T ∈ Icc 1 T := mem_Icc.2 ⟨hT, le_rfl⟩
  have hηT : 0 < η () T := hrun.2.1 () T hTmem
  have hreg := oga_aggregate_regret H LH M G hLH0 htanH hlipH hM T hT (η ()) (fun t => UG u (x t)) x
    (hrun.1 1 (mem_Icc.2 ⟨le_rfl, hT⟩)) (hrun.2.1 ()) (hrun.2.2.1 ())
    (fun t ht => UG_bound u (hrun.1 t ht)) (fun t ht i => hrun.2.2.2 i () rfl t ht)
  -- the regret sum dominates the elimination probabilities
  have hstep : ∀ t ∈ Icc 1 T, elimMass (fun i => univ \ S K i) (x t) ≤
      ∑ i, ∑ a, pgrad H (x t) i a * UG u (x t) i a := by
    intro t ht
    have hxt := hrun.1 t ht
    refine (hpart1 _ hxt).trans (le_of_eq ?_)
    unfold rate
    simp only [hpgH _ hxt, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun l _ => by simp only [UG]; ring
  have hsum : ∑ t ∈ Icc 1 T, elimMass (fun i => univ \ S K i) (x t) ≤
      M / η () T + 2 * LH * G ^ 2 * ∑ t ∈ Icc 1 T, η () t :=
    (sum_le_sum hstep).trans hreg
  have havg : ∑ a : (∀ j, A j), timeAvg x T a * (if ∃ i, a i ∉ S K i then 1 else 0) =
      (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T, elimMass (fun i => univ \ S K i) (x t) := by
    unfold timeAvg elimMass
    have hind : ∀ a : (∀ j, A j), (if ∃ i, a i ∈ univ \ S K i then (1:ℝ) else 0) =
        (if ∃ i, a i ∉ S K i then 1 else 0) := fun a => by simp [mem_sdiff]
    simp only [hind, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun a _ => by ring
  rw [havg]
  have hηsum : 0 ≤ ∑ t ∈ Icc 1 T, η () t :=
    sum_nonneg fun t ht => (hrun.2.1 () t ht).le
  have hG2 : 0 ≤ 2 * LH * G ^ 2 := by positivity
  have hA : 0 ≤ 1 / ((T : ℝ) * η () T) := by positivity
  have hB : 0 ≤ (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T, η () t := by positivity
  calc (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T, elimMass (fun i => univ \ S K i) (x t)
      ≤ (1 / (T : ℝ)) * (M / η () T + 2 * LH * G ^ 2 * ∑ t ∈ Icc 1 T, η () t) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = M * (1 / ((T : ℝ) * η () T)) + 2 * LH * G ^ 2 * ((1 / (T : ℝ)) * ∑ t ∈ Icc 1 T, η () t) := by
        field_simp
    _ ≤ (M + 2 * LH * G ^ 2) * (1 / ((T : ℝ) * η () T) + (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T, η () t) := by
        nlinarith [mul_nonneg hM0 hB, mul_nonneg hG2 hA]
