-- Prove2me | solution 1 for ThinningSprinkling306.ToughCycles.sprinkling_short_connections
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:13.042613+00:00
-- url     : https://prove2.me/submissions/0a26e1e9-40cb-4b55-aabf-d7ca3695570f

import Definitions.hex_46.hex_26.Def_ThinningSprinkling306_ToughCycles_Paths
import Definitions.hex_5f.hex_31.Def_ThinningSprinkling306_ToughCycles_Sprinkling
import Mathlib
import Theorems.hex_98.hex_23.Thm_ThinningSprinkling306_ToughCycles_Aux_independentProbability_eq_sum
import Theorems.hex_8e.hex_ee.Thm_ThinningSprinkling306_ToughCycles_seed_doubling_vertex
import Theorems.hex_70.hex_87.Thm_ThinningSprinkling306_ToughCycles_short_or_escape_paths

-- ===== module PW

open Classical

namespace C1PW

variable {ι : Type*} [Fintype ι]

noncomputable def wt (a : ι → ℝ) (ω : ι → Bool) : ℝ := ∏ c, if ω c then a c else 1 - a c

noncomputable def prob (a : ι → ℝ) (A : (ι → Bool) → Prop) : ℝ :=
  ∑ ω, if A ω then wt a ω else 0

def Valid (a : ι → ℝ) : Prop := ∀ c, 0 ≤ a c ∧ a c ≤ 1

lemma wt_nonneg {a : ι → ℝ} (ha : Valid a) (ω : ι → Bool) : 0 ≤ wt a ω := by
  unfold wt
  apply Finset.prod_nonneg
  intro c _
  split_ifs
  · exact (ha c).1
  · linarith [(ha c).2]

lemma sum_wt (a : ι → ℝ) : ∑ ω, wt a ω = 1 := by
  unfold wt
  rw [← Fintype.prod_sum (fun c (b : Bool) => if b then a c else 1 - a c)]
  apply Finset.prod_eq_one
  intro c _
  simp

lemma prob_nonneg {a : ι → ℝ} (ha : Valid a) (A : (ι → Bool) → Prop) : 0 ≤ prob a A := by
  unfold prob
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact wt_nonneg ha ω
  · exact le_rfl

lemma prob_le_one {a : ι → ℝ} (ha : Valid a) (A : (ι → Bool) → Prop) : prob a A ≤ 1 := by
  rw [← sum_wt a]
  unfold prob
  apply Finset.sum_le_sum
  intro ω _
  split_ifs
  · exact le_rfl
  · exact wt_nonneg ha ω

lemma prob_mono {a : ι → ℝ} (ha : Valid a) {A B : (ι → Bool) → Prop} (h : ∀ ω, A ω → B ω) :
    prob a A ≤ prob a B := by
  unfold prob
  apply Finset.sum_le_sum
  intro ω _
  by_cases hA : A ω
  · simp [hA, h ω hA]
  · simp only [hA, if_false]
    split_ifs
    · exact wt_nonneg ha ω
    · exact le_rfl

lemma prob_true (a : ι → ℝ) : prob a (fun _ => True) = 1 := by
  simp [prob, sum_wt]

lemma prob_compl (a : ι → ℝ) (A : (ι → Bool) → Prop) :
    prob a (fun ω => ¬ A ω) = 1 - prob a A := by
  rw [← sum_wt a]
  unfold prob
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : A ω <;> simp [h]

/-- union bound -/
lemma prob_exists_le {a : ι → ℝ} (ha : Valid a) {κ : Type*} (s : Finset κ)
    (A : κ → (ι → Bool) → Prop) :
    prob a (fun ω => ∃ x ∈ s, A x ω) ≤ ∑ x ∈ s, prob a (A x) := by
  induction s using Finset.induction_on with
  | empty => simp [prob]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    calc prob a (fun ω => ∃ y ∈ insert x s, A y ω)
        ≤ prob a (A x) + prob a (fun ω => ∃ y ∈ s, A y ω) := by
          unfold prob
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro ω _
          have hw := wt_nonneg ha ω
          by_cases h1 : A x ω
          · have : ∃ y ∈ insert x s, A y ω := ⟨x, Finset.mem_insert_self _ _, h1⟩
            simp only [this, h1, if_true]
            split_ifs <;> linarith
          · by_cases h2 : ∃ y ∈ s, A y ω
            · have : ∃ y ∈ insert x s, A y ω := by
                obtain ⟨y, hy, h⟩ := h2; exact ⟨y, Finset.mem_insert_of_mem hy, h⟩
              simp [this, h1, h2]
            · have : ¬ ∃ y ∈ insert x s, A y ω := by
                rintro ⟨y, hy, h⟩
                rcases Finset.mem_insert.1 hy with rfl | hy
                · exact h1 h
                · exact h2 ⟨y, hy, h⟩
              simp [this, h1, h2]
      _ ≤ prob a (A x) + ∑ y ∈ s, prob a (A y) := by linarith

def DependsOn (D : Set ι) (A : (ι → Bool) → Prop) : Prop :=
  ∀ ω ω', (∀ c ∈ D, ω c = ω' c) → (A ω ↔ A ω')

noncomputable def mix (D : Set ι) (ω ω' : ι → Bool) : ι → Bool :=
  fun c => if c ∈ D then ω c else ω' c

lemma wt_mix (a : ι → ℝ) (D : Set ι) (ω ω' : ι → Bool) :
    wt a (mix D ω ω') * wt a (mix D ω' ω) = wt a ω * wt a ω' := by
  unfold wt
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro c _
  unfold mix
  split_ifs <;> ring

lemma indep2 (a : ι → ℝ) (D : Set ι) (A B : (ι → Bool) → Prop)
    (hA : DependsOn D A) (hB : DependsOn Dᶜ B) :
    prob a (fun ω => A ω ∧ B ω) = prob a A * prob a B := by
  have hinv : Function.Involutive (fun x : (ι → Bool) × (ι → Bool) =>
      (mix D x.1 x.2, mix D x.2 x.1)) := by
    intro x
    ext c <;> simp [mix] <;> split_ifs <;> rfl
  let e := hinv.toPerm
  set F : (ι → Bool) × (ι → Bool) → ℝ := fun x =>
    (if A x.1 ∧ B x.1 then wt a x.1 else 0) * wt a x.2 with hF
  have h1 : ∑ x, F x = prob a (fun ω => A ω ∧ B ω) := by
    rw [hF, Fintype.sum_prod_type]
    simp only
    unfold prob
    apply Finset.sum_congr rfl
    intro ω _
    rw [← Finset.mul_sum, sum_wt, mul_one]
    congr
  have h2 : ∑ x, F (e x) = prob a A * prob a B := by
    rw [Fintype.sum_prod_type]
    unfold prob
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    apply Finset.sum_congr rfl
    intro ω' _
    have hAm : A (mix D ω ω') ↔ A ω := by
      apply hA; intro c hc; simp [mix, hc]
    have hBm : B (mix D ω ω') ↔ B ω' := by
      apply hB; intro c hc; simp [mix, (Set.mem_compl_iff _ _).1 hc]
    simp only [e, Function.Involutive.coe_toPerm, hF]
    have hw := wt_mix a D ω ω'
    by_cases ha1 : A ω <;> by_cases hb1 : B ω' <;> simp [hAm, hBm, ha1, hb1, hw]
  rw [← h1, ← h2]
  exact (Equiv.sum_comp e F).symm

lemma indep_family (a : ι → ℝ) {κ : Type*} (s : Finset κ) (D : κ → Set ι)
    (A : κ → (ι → Bool) → Prop)
    (hdisj : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (D x) (D y))
    (hA : ∀ x ∈ s, DependsOn (D x) (A x)) :
    prob a (fun ω => ∀ x ∈ s, A x ω) = ∏ x ∈ s, prob a (A x) := by
  induction s using Finset.induction_on with
  | empty => simp [prob, sum_wt]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have ih' := ih (fun y hy z hz hyz => hdisj y (Finset.mem_insert_of_mem hy) z
      (Finset.mem_insert_of_mem hz) hyz) (fun y hy => hA y (Finset.mem_insert_of_mem hy))
    rw [← ih']
    have : (fun ω => ∀ y ∈ insert x s, A y ω) = (fun ω => A x ω ∧ ∀ y ∈ s, A y ω) := by
      funext ω; simp
    rw [this]
    apply indep2 a (D x)
    · exact hA x (Finset.mem_insert_self _ _)
    · intro ω ω' h
      have key : ∀ y ∈ s, (A y ω ↔ A y ω') := by
        intro y hy
        apply hA y (Finset.mem_insert_of_mem hy)
        intro c hc
        apply h
        intro hcx
        have hne : x ≠ y := fun hxy => hx (hxy ▸ hy)
        exact Set.disjoint_left.1 (hdisj x (Finset.mem_insert_self _ _) y
          (Finset.mem_insert_of_mem hy) hne) hcx hc
      constructor
      · intro h1 y hy; exact (key y hy).1 (h1 y hy)
      · intro h1 y hy; exact (key y hy).2 (h1 y hy)

lemma prob_coord (a : ι → ℝ) (c : ι) : prob a (fun ω => ω c = true) = a c := by
  unfold prob wt
  set f : ι → Bool → ℝ := fun c' b =>
    if c' = c then (if b then a c' else 0) else (if b then a c' else 1 - a c') with hf
  have hpt : ∀ ω : ι → Bool, (if ω c = true then ∏ c', (if ω c' then a c' else 1 - a c') else 0) =
      ∏ c', f c' (ω c') := by
    intro ω
    by_cases h : ω c = true
    · simp only [h, if_true]
      apply Finset.prod_congr rfl
      intro c' _
      by_cases hc : c' = c
      · subst hc; simp [hf, h]
      · simp [hf, hc]
    · rw [if_neg h]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ c)
      have h' : ω c = false := by simpa using h
      simp [hf, h']
  trans ∑ ω : ι → Bool, ∏ c', f c' (ω c')
  · exact Finset.sum_congr rfl (fun ω _ => by rw [← hpt ω]; congr)
  rw [← Fintype.prod_sum f]
  rw [Finset.prod_eq_single c]
  · simp [hf]
  · intro c' _ hc
    simp [hf, hc]
  · simp

lemma prob_coord2 (a : ι → ℝ) {c c' : ι} (h : c ≠ c') :
    prob a (fun ω => ω c = true ∧ ω c' = true) = a c * a c' := by
  rw [indep2 a {c} _ _ (by intro ω ω' hw; simp [hw c rfl])
    (by intro ω ω' hw; show ω c' = true ↔ ω' c' = true; rw [hw c' (by simpa using h.symm)])]
  rw [prob_coord, prob_coord]

end C1PW

-- ===== module Dom

open Classical

namespace C1Dom

variable {Ω : Type*} [Fintype Ω]

/-- A nonnegative-per-class quantity is nonnegative on every union of classes. -/
lemma union_classes (R : Ω → Ω → Prop) (hR : Equivalence R) (g : Ω → ℝ)
    (hK : ∀ ω₀, 0 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => R ω₀ ω), g ω) :
    ∀ B : Finset Ω, (∀ ω ∈ B, ∀ ω', R ω ω' → ω' ∈ B) → 0 ≤ ∑ ω ∈ B, g ω := by
  intro B
  induction B using Finset.strongInduction with
  | H B ih =>
    intro hB
    rcases B.eq_empty_or_nonempty with h | ⟨ω₀, h0⟩
    · simp [h]
    set K := Finset.univ.filter (fun ω => R ω₀ ω) with hKdef
    have hKB : K ⊆ B := by
      intro ω hω
      rw [hKdef, Finset.mem_filter] at hω
      exact hB ω₀ h0 ω hω.2
    have hsplit : ∑ ω ∈ B, g ω = ∑ ω ∈ K, g ω + ∑ ω ∈ B \ K, g ω := by
      rw [add_comm, Finset.sum_sdiff hKB]
    rw [hsplit]
    have h1 := hK ω₀
    have h2 : 0 ≤ ∑ ω ∈ B \ K, g ω := by
      apply ih (B \ K)
      · apply Finset.sdiff_ssubset hKB
        exact ⟨ω₀, by rw [hKdef, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hR.refl _⟩⟩
      · intro ω hω ω' hωω'
        rw [Finset.mem_sdiff] at hω ⊢
        refine ⟨hB ω hω.1 ω' hωω', ?_⟩
        intro hω'K
        apply hω.2
        rw [hKdef, Finset.mem_filter] at hω'K ⊢
        exact ⟨Finset.mem_univ _, hR.trans hω'K.2 (hR.symm hωω')⟩
    linarith

noncomputable def fails (s : ℕ → Ω → Prop) (j m : ℕ) (ω : Ω) : ℕ :=
  ((Finset.Ico j m).filter (fun i => ¬ s (i + 1) ω)).card

lemma fails_succ (s : ℕ → Ω → Prop) {j m : ℕ} (hj : j < m) (ω : Ω) :
    fails s j m ω = (if s (j + 1) ω then 0 else 1) + fails s (j + 1) m ω := by
  unfold fails
  have : Finset.Ico j m = insert j (Finset.Ico (j + 1) m) := by
    ext i; simp; omega
  rw [this, Finset.filter_insert]
  by_cases h : s (j + 1) ω
  · simp [h]
  · simp only [h, not_false_eq_true, if_true]
    rw [Finset.card_insert_of_notMem (by simp)]
    simp only [if_false]
    ring

theorem dom_main (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (m : ℕ) (R : ℕ → Ω → Ω → Prop)
    (hR : ∀ i, Equivalence (R i))
    (hrefine : ∀ i ω ω', R (i + 1) ω ω' → R i ω ω')
    (s : ℕ → Ω → Prop)
    (hs : ∀ i < m, ∀ ω ω', R (i + 1) ω ω' → (s (i + 1) ω ↔ s (i + 1) ω'))
    (ρ : ℝ) (hρ1 : ρ ≤ 1)
    (hprob : ∀ i < m, ∀ ω₀, ρ * ∑ ω ∈ Finset.univ.filter (fun ω => R i ω₀ ω), w ω ≤
      ∑ ω ∈ Finset.univ.filter (fun ω => R i ω₀ ω ∧ s (i + 1) ω), w ω)
    (θ : ℝ) (hθ : 1 ≤ θ) :
    ∀ d, d ≤ m → ∀ B : Finset Ω, (∀ ω ∈ B, ∀ ω', R (m - d) ω ω' → ω' ∈ B) →
      ∑ ω ∈ B, w ω * θ ^ fails s (m - d) m ω ≤ (ρ + (1 - ρ) * θ) ^ d * ∑ ω ∈ B, w ω := by
  have hc : 0 ≤ ρ + (1 - ρ) * θ := by nlinarith
  intro d
  induction d with
  | zero =>
    intro _ B _
    simp [fails]
  | succ d ih =>
    intro hd B hB
    set j := m - (d + 1) with hjdef
    have hj : j < m := by omega
    have hj1 : m - d = j + 1 := by omega
    have ih' := ih (by omega)
    rw [hj1] at ih'
    -- B is a union of level-(j+1) classes, so are B ∩ s and B ∩ ¬s
    have hBs : ∀ ω ∈ B.filter (fun ω => s (j + 1) ω), ∀ ω', R (j + 1) ω ω' →
        ω' ∈ B.filter (fun ω => s (j + 1) ω) := by
      intro ω hω ω' h
      rw [Finset.mem_filter] at hω ⊢
      exact ⟨hB ω hω.1 ω' (hrefine j ω ω' h), (hs j hj ω ω' h).1 hω.2⟩
    have hBn : ∀ ω ∈ B.filter (fun ω => ¬ s (j + 1) ω), ∀ ω', R (j + 1) ω ω' →
        ω' ∈ B.filter (fun ω => ¬ s (j + 1) ω) := by
      intro ω hω ω' h
      rw [Finset.mem_filter] at hω ⊢
      exact ⟨hB ω hω.1 ω' (hrefine j ω ω' h), fun h' => hω.2 ((hs j hj ω ω' h).2 h')⟩
    have e1 := ih' _ hBs
    have e2 := ih' _ hBn
    -- probability bound on B
    have hρB : ρ * ∑ ω ∈ B, w ω ≤ ∑ ω ∈ B.filter (fun ω => s (j + 1) ω), w ω := by
      have := union_classes (R j) (hR j)
        (fun ω => (if s (j + 1) ω then w ω else 0) - ρ * w ω) (by
          intro ω₀
          have h := hprob j hj ω₀
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero,
            add_zero, Finset.filter_filter]
          linarith) B hB
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero,
        add_zero] at this
      linarith
    have hsplitw : ∑ ω ∈ B, w ω = ∑ ω ∈ B.filter (fun ω => s (j + 1) ω), w ω +
        ∑ ω ∈ B.filter (fun ω => ¬ s (j + 1) ω), w ω := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hsplitF : ∑ ω ∈ B, w ω * θ ^ fails s j m ω =
        ∑ ω ∈ B.filter (fun ω => s (j + 1) ω), w ω * θ ^ fails s (j + 1) m ω +
        θ * ∑ ω ∈ B.filter (fun ω => ¬ s (j + 1) ω), w ω * θ ^ fails s (j + 1) m ω := by
      rw [← Finset.sum_filter_add_sum_filter_not B (fun ω => s (j + 1) ω), Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro ω hω
        rw [Finset.mem_filter] at hω
        rw [fails_succ s hj, if_pos hω.2, zero_add]
      · apply Finset.sum_congr rfl
        intro ω hω
        rw [Finset.mem_filter] at hω
        rw [fails_succ s hj, if_neg hω.2, pow_add, pow_one]
        ring
    rw [hsplitF]
    set a := ∑ ω ∈ B.filter (fun ω => s (j + 1) ω), w ω
    set b := ∑ ω ∈ B.filter (fun ω => ¬ s (j + 1) ω), w ω
    have hb : 0 ≤ b := Finset.sum_nonneg (fun ω _ => hw ω)
    have hcd : 0 ≤ (ρ + (1 - ρ) * θ) ^ d := pow_nonneg hc d
    rw [hsplitw]
    calc _ ≤ (ρ + (1 - ρ) * θ) ^ d * a + θ * ((ρ + (1 - ρ) * θ) ^ d * b) := by
          have := mul_le_mul_of_nonneg_left e2 (by linarith : (0:ℝ) ≤ θ)
          linarith
      _ = (ρ + (1 - ρ) * θ) ^ d * (θ * (a + b) - (θ - 1) * a) := by ring
      _ ≤ (ρ + (1 - ρ) * θ) ^ d * (θ * (a + b) - (θ - 1) * (ρ * (a + b))) := by
          apply mul_le_mul_of_nonneg_left _ hcd
          have : (θ - 1) * (ρ * (a + b)) ≤ (θ - 1) * a := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            rw [hsplitw] at hρB; exact hρB
          linarith
      _ = (ρ + (1 - ρ) * θ) ^ (d + 1) * (a + b) := by ring

/-- Binomial-domination tail bound. -/
theorem dom_tail (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (m : ℕ) (R : ℕ → Ω → Ω → Prop)
    (hR : ∀ i, Equivalence (R i))
    (hrefine : ∀ i ω ω', R (i + 1) ω ω' → R i ω ω')
    (s : ℕ → Ω → Prop)
    (hs : ∀ i < m, ∀ ω ω', R (i + 1) ω ω' → (s (i + 1) ω ↔ s (i + 1) ω'))
    (ρ : ℝ) (hρ1 : ρ ≤ 1)
    (hprob : ∀ i < m, ∀ ω₀, ρ * ∑ ω ∈ Finset.univ.filter (fun ω => R i ω₀ ω), w ω ≤
      ∑ ω ∈ Finset.univ.filter (fun ω => R i ω₀ ω ∧ s (i + 1) ω), w ω)
    (θ : ℝ) (hθ : 1 ≤ θ) (L : ℕ) :
    (∑ ω ∈ Finset.univ.filter
        (fun ω => ((Finset.range m).filter (fun i => s (i + 1) ω)).card ≤ L), w ω) * θ ^ m ≤
      θ ^ L * (ρ + (1 - ρ) * θ) ^ m * ∑ ω, w ω := by
  have hmain := dom_main w hw m R hR hrefine s hs ρ hρ1 hprob θ hθ m le_rfl Finset.univ
    (by simp)
  simp only [Nat.sub_self] at hmain
  have hθ0 : 0 ≤ θ := by linarith
  calc (∑ ω ∈ Finset.univ.filter
        (fun ω => ((Finset.range m).filter (fun i => s (i + 1) ω)).card ≤ L), w ω) * θ ^ m
      = ∑ ω ∈ Finset.univ.filter
        (fun ω => ((Finset.range m).filter (fun i => s (i + 1) ω)).card ≤ L), w ω * θ ^ m := by
        rw [Finset.sum_mul]
    _ ≤ ∑ ω ∈ Finset.univ.filter
        (fun ω => ((Finset.range m).filter (fun i => s (i + 1) ω)).card ≤ L),
          θ ^ L * (w ω * θ ^ fails s 0 m ω) := by
        apply Finset.sum_le_sum
        intro ω hω
        rw [Finset.mem_filter] at hω
        have hsum : ((Finset.range m).filter (fun i => s (i + 1) ω)).card + fails s 0 m ω = m := by
          unfold fails
          rw [Finset.range_eq_Ico]
          exact Finset.card_filter_add_card_filter_not _ |>.trans (by simp)
        have : θ ^ m ≤ θ ^ L * θ ^ fails s 0 m ω := by
          rw [← pow_add]
          apply pow_le_pow_right₀ hθ
          omega
        have := mul_le_mul_of_nonneg_left this (hw ω)
        nlinarith
    _ ≤ ∑ ω, θ ^ L * (w ω * θ ^ fails s 0 m ω) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro ω _ _
        have := hw ω
        positivity
    _ = θ ^ L * ∑ ω, w ω * θ ^ fails s 0 m ω := by rw [Finset.mul_sum]
    _ ≤ θ ^ L * ((ρ + (1 - ρ) * θ) ^ m * ∑ ω, w ω) := by
        apply mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by ring

end C1Dom

-- ===== module Comp

open ThinningSprinkling306.ToughCycles

namespace C1C

variable {n : ℕ} {G : SimpleGraph (Fin n)}

lemma reach_iff {s : Set (Fin n)} {a b : Fin n} (ha : a ∈ s) (hb : b ∈ s) :
    (G.induce s).Reachable ⟨a, ha⟩ ⟨b, hb⟩ ↔ ∃ w : G.Walk a b, ∀ x ∈ w.support, x ∈ s := by
  constructor
  · rintro ⟨p⟩
    let q := p.map (SimpleGraph.Embedding.induce s).toHom
    have hq : ∀ x ∈ q.support, x ∈ s := by
      intro x hx
      simp only [q, SimpleGraph.Walk.support_map, List.mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact y.2
    exact ⟨q, hq⟩
  · rintro ⟨w, hw⟩
    exact ⟨w.induce s hw⟩

lemma mem_component {W : Finset (Fin n)} {v u : Fin n} :
    u ∈ component G W v ↔ ∃ (hv : v ∈ W) (hu : u ∈ W),
      (G.induce (W : Set (Fin n))).Reachable ⟨v, hv⟩ ⟨u, hu⟩ := by
  unfold component
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨hv, hu, h⟩; exact ⟨hu, hv, hu, h⟩

lemma mem_component_iff_walk {W : Finset (Fin n)} {v u : Fin n} :
    u ∈ component G W v ↔ v ∈ W ∧ ∃ w : G.Walk v u, ∀ x ∈ w.support, x ∈ W := by
  rw [mem_component]
  constructor
  · rintro ⟨hv, hu, h⟩
    exact ⟨hv, (reach_iff (s := (W : Set (Fin n))) hv hu).1 h⟩
  · rintro ⟨hv, w, hw⟩
    have hu : u ∈ W := hw u w.end_mem_support
    exact ⟨hv, hu, (reach_iff (s := (W : Set (Fin n))) hv hu).2 ⟨w, hw⟩⟩

lemma self_mem_component {W : Finset (Fin n)} {v : Fin n} (hv : v ∈ W) :
    v ∈ component G W v :=
  mem_component.2 ⟨hv, hv, SimpleGraph.Reachable.refl _⟩

lemma component_subset (W : Finset (Fin n)) (v : Fin n) : component G W v ⊆ W := by
  intro u hu
  obtain ⟨_, hu, _⟩ := mem_component.1 hu
  exact hu

lemma mem_component_symm {W : Finset (Fin n)} {v u : Fin n} (h : u ∈ component G W v) :
    v ∈ component G W u := by
  obtain ⟨hv, hu, hr⟩ := mem_component.1 h
  exact mem_component.2 ⟨hu, hv, hr.symm⟩

lemma mem_component_trans {W : Finset (Fin n)} {v u x : Fin n} (h : u ∈ component G W v)
    (h' : x ∈ component G W u) : x ∈ component G W v := by
  obtain ⟨hv, hu, hr⟩ := mem_component.1 h
  obtain ⟨hu', hx, hr'⟩ := mem_component.1 h'
  exact mem_component.2 ⟨hv, hx, hr.trans hr'⟩

lemma component_eq_of_mem {W : Finset (Fin n)} {v u : Fin n} (h : u ∈ component G W v) :
    component G W u = component G W v := by
  ext x
  constructor
  · intro hx; exact mem_component_trans h hx
  · intro hx; exact mem_component_trans (mem_component_symm h) hx

lemma component_mono {W W' : Finset (Fin n)} (hWW : W ⊆ W') (v : Fin n) :
    component G W v ⊆ component G W' v := by
  intro u hu
  rw [mem_component_iff_walk] at hu ⊢
  obtain ⟨hv, w, hw⟩ := hu
  exact ⟨hWW hv, w, fun x hx => hWW (hw x hx)⟩

lemma component_eq_of_common {W : Finset (Fin n)} {u w x : Fin n} (hu : x ∈ component G W u)
    (hw : x ∈ component G W w) : component G W u = component G W w := by
  rw [← component_eq_of_mem hu, ← component_eq_of_mem hw]



lemma mem_of_adj {W : Finset (Fin n)} {v x y : Fin n} (hx : x ∈ component G W v) (hy : y ∈ W)
    (hxy : G.Adj x y) : y ∈ component G W v := by
  rw [mem_component_iff_walk] at hx ⊢
  obtain ⟨hv, w, hw⟩ := hx
  refine ⟨hv, w.concat hxy, ?_⟩
  intro z hz
  rw [SimpleGraph.Walk.support_concat, List.mem_append,
    List.mem_singleton] at hz
  rcases hz with hz | rfl
  · exact hw z hz
  · exact hy

lemma comp_disjoint {W : Finset (Fin n)} {u w : Fin n}
    (hne : component G W u ≠ component G W w) : Disjoint (component G W u) (component G W w) := by
  rw [Finset.disjoint_left]
  intro x hu hw
  exact hne (component_eq_of_common hu hw)

lemma comp_noadj {W : Finset (Fin n)} {u w x y : Fin n}
    (hne : component G W u ≠ component G W w) (hx : x ∈ component G W u)
    (hy : y ∈ component G W w) (hxy : G.Adj x y) : False := by
  have hyW : y ∈ W := component_subset W w hy
  have := mem_of_adj hx hyW hxy
  exact hne (component_eq_of_common this hy)

/-- walk from inside C staying in W' stays in C, when W' agrees with W on C ∪ N(C) -/
lemma walk_stays {W W' : Finset (Fin n)} {v : Fin n}
    (hagree : ∀ x, x ∈ component G W v ∨ x ∈ externalNeighbors G (component G W v) →
      (x ∈ W ↔ x ∈ W')) :
    ∀ {a b : Fin n} (w : G.Walk a b), a ∈ component G W v → (∀ x ∈ w.support, x ∈ W') →
      b ∈ component G W v := by
  intro a b w
  induction w with
  | nil => intro h _; exact h
  | @cons a c b hac p ih =>
    intro ha hW'
    apply ih _ (fun x hx => hW' x (List.mem_cons_of_mem _ hx))
    have hcW' : c ∈ W' := hW' c (by simp)
    by_cases hc : c ∈ component G W v
    · exact hc
    · have hN : c ∈ externalNeighbors G (component G W v) := by
        unfold externalNeighbors
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hc, a, ha, hac⟩
      have hcW : c ∈ W := (hagree c (Or.inr hN)).2 hcW'
      exact mem_of_adj ha hcW hac

/-- Determination: the component of v is unchanged if W is changed outside {v} ∪ C ∪ N(C). -/
lemma component_determined {W W' : Finset (Fin n)} {v : Fin n}
    (hagree : ∀ x, x = v ∨ x ∈ component G W v ∨ x ∈ externalNeighbors G (component G W v) →
      (x ∈ W ↔ x ∈ W')) :
    component G W' v = component G W v := by
  by_cases hv : v ∈ W
  · have hv' : v ∈ W' := (hagree v (Or.inl rfl)).1 hv
    ext u
    constructor
    · intro hu
      rw [mem_component_iff_walk] at hu
      obtain ⟨_, w, hw⟩ := hu
      exact walk_stays (fun x hx => hagree x (Or.inr hx)) w (self_mem_component hv) hw
    · intro hu
      rw [mem_component_iff_walk] at hu ⊢
      obtain ⟨_, w, hw⟩ := hu
      refine ⟨hv', w, ?_⟩
      intro x hx
      -- x is in the component (prefix walk)
      have hxC : x ∈ component G W v := by
        rw [mem_component_iff_walk]
        refine ⟨hv, w.takeUntil x hx, ?_⟩
        intro y hy
        exact hw y (w.support_takeUntil_subset hx hy)
      exact (hagree x (Or.inr (Or.inl hxC))).1 (component_subset W v hxC)
  · have hv' : v ∉ W' := fun h => hv ((hagree v (Or.inl rfl)).2 h)
    have h1 : component G W v = ∅ := by
      ext u; simp only [Finset.notMem_empty, iff_false]
      intro hu; exact hv (mem_component_iff_walk.1 hu).1
    have h2 : component G W' v = ∅ := by
      ext u; simp only [Finset.notMem_empty, iff_false]
      intro hu; exact hv' (mem_component_iff_walk.1 hu).1
    rw [h1, h2]

/-- Restricting the graph to W. -/
def restrictG (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj a b := G.Adj a b ∧ a ∈ W ∧ b ∈ W
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

lemma restrictG_adj {W : Finset (Fin n)} {a b : Fin n} :
    (restrictG G W).Adj a b ↔ G.Adj a b ∧ a ∈ W ∧ b ∈ W := Iff.rfl

lemma restrict_walk_iff {W X : Finset (Fin n)} (hX : X ⊆ W) {a b : Fin n} :
    (∃ w : (restrictG G W).Walk a b, ∀ x ∈ w.support, x ∈ X) ↔
      (∃ w : G.Walk a b, ∀ x ∈ w.support, x ∈ X) := by
  constructor
  · rintro ⟨w, hw⟩
    let f : restrictG G W →g G := ⟨id, fun h => (restrictG_adj.1 h).1⟩
    refine ⟨w.map f, ?_⟩
    intro x hx
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hw y hy
  · rintro ⟨w, hw⟩
    induction w with
    | nil => exact ⟨SimpleGraph.Walk.nil, by simpa using hw⟩
    | @cons a c b hac p ih =>
      obtain ⟨w', hw'⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      have ha : a ∈ X := hw a (by simp)
      have hc : c ∈ X := hw c (by simp)
      refine ⟨SimpleGraph.Walk.cons (restrictG_adj.2 ⟨hac, hX ha, hX hc⟩) w', ?_⟩
      intro x hx
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ha
      · exact hw' x hx

lemma restrict_component {W X : Finset (Fin n)} (hX : X ⊆ W) (v : Fin n) :
    component (restrictG G W) X v = component G X v := by
  ext u
  rw [mem_component_iff_walk, mem_component_iff_walk, restrict_walk_iff hX]

lemma restrict_component_univ {W : Finset (Fin n)} {v : Fin n} (hv : v ∈ W) :
    component (restrictG G W) Finset.univ v = component G W v := by
  ext u
  rw [mem_component_iff_walk, mem_component_iff_walk]
  constructor
  · rintro ⟨-, w, -⟩
    -- every walk in the restricted graph from v stays in W
    have : ∀ {a b : Fin n} (w : (restrictG G W).Walk a b), a ∈ W → ∀ x ∈ w.support, x ∈ W := by
      intro a b w
      induction w with
      | nil => intro h x hx; simp at hx; rw [hx]; exact h
      | @cons a c b hac p ih =>
        intro ha x hx
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ha
        · exact ih (restrictG_adj.1 hac).2.2 x hx
    have hw := this w hv
    refine ⟨hv, ?_⟩
    exact (restrict_walk_iff (le_refl W)).1 ⟨w, hw⟩
  · rintro ⟨hv, w, hw⟩
    obtain ⟨w', _⟩ := (restrict_walk_iff (G := G) (le_refl W)).2 ⟨w, hw⟩
    exact ⟨Finset.mem_univ _, w', fun x _ => Finset.mem_univ x⟩

end C1C

-- ===== module Short

open ThinningSprinkling306.ToughCycles
open Classical

namespace C1S

variable {n k : ℕ} {G : SimpleGraph (Fin n)}

lemma shorten (D : Fin k → Finset (Fin n)) (P : Path G) (hP : JoinsParts D P) :
    ∃ Q : Path G, Q.walk.length ≤ P.walk.length ∧ JoinsParts D Q ∧
      Disjoint Q.interior (unionParts D) ∧ Q.vertices ⊆ P.vertices := by
  have hex : ∃ ℓ, ∃ Q : Path G, Q.walk.length = ℓ ∧ JoinsParts D Q ∧ Q.vertices ⊆ P.vertices :=
    ⟨_, P, rfl, hP, le_refl _⟩
  obtain ⟨Q, hQl, hQJ, hQV⟩ := Nat.find_spec hex
  refine ⟨Q, ?_, hQJ, ?_, hQV⟩
  · rw [hQl]; exact Nat.find_min' hex ⟨P, rfl, hP, le_refl _⟩
  · rw [Finset.disjoint_left]
    intro z hzI hzU
    unfold Path.interior at hzI
    have hzl : z ≠ Q.last := Finset.ne_of_mem_erase hzI
    have hzI' := Finset.mem_of_mem_erase hzI
    have hzf : z ≠ Q.first := Finset.ne_of_mem_erase hzI'
    have hzV : z ∈ Q.vertices := Finset.mem_of_mem_erase hzI'
    have hz : z ∈ Q.walk.support := by
      unfold Path.vertices at hzV; exact List.mem_toFinset.1 hzV
    unfold unionParts at hzU
    obtain ⟨c, -, hzc⟩ := Finset.mem_biUnion.1 hzU
    obtain ⟨a, b, hab, ha, hb⟩ := hQJ
    let Q1 : Path G := ⟨Q.first, z, Q.walk.takeUntil z hz, Q.isPath.takeUntil hz⟩
    let Q2 : Path G := ⟨z, Q.last, Q.walk.dropUntil z hz, Q.isPath.dropUntil hz⟩
    have hsum : Q1.walk.length + Q2.walk.length = Q.walk.length := by
      have := congrArg SimpleGraph.Walk.length (Q.walk.take_spec hz)
      rw [SimpleGraph.Walk.length_append] at this
      exact this
    have h1pos : 0 < Q1.walk.length := by
      rcases Nat.eq_zero_or_pos Q1.walk.length with h | h
      · exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero h) (Ne.symm hzf)
      · exact h
    have h2pos : 0 < Q2.walk.length := by
      rcases Nat.eq_zero_or_pos Q2.walk.length with h | h
      · exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero h) hzl
      · exact h
    have hV1 : Q1.vertices ⊆ P.vertices := by
      intro x hx
      apply hQV
      unfold Path.vertices at hx ⊢
      rw [List.mem_toFinset] at hx ⊢
      exact Q.walk.support_takeUntil_subset hz hx
    have hV2 : Q2.vertices ⊆ P.vertices := by
      intro x hx
      apply hQV
      unfold Path.vertices at hx ⊢
      rw [List.mem_toFinset] at hx ⊢
      exact Q.walk.support_dropUntil_subset hz hx
    by_cases hca : c = a
    · subst hca
      have := Nat.find_min hex (m := Q2.walk.length) (by omega)
      exact this ⟨Q2, rfl, ⟨c, b, hab, hzc, hb⟩, hV2⟩
    · have := Nat.find_min hex (m := Q1.walk.length) (by omega)
      exact this ⟨Q1, rfl, ⟨a, c, Ne.symm hca, ha, hzc⟩, hV1⟩

end C1S

-- ===== module Bridge

open ThinningSprinkling306.ToughCycles
open Classical

namespace C1B

def sets {r n : ℕ} (ω : Fin r × Fin n → Bool) : Fin r → Finset (Fin n) :=
  fun i => Finset.univ.filter (fun x => ω (i, x) = true)

def setsEquiv (r n : ℕ) : (Fin r × Fin n → Bool) ≃ (Fin r → Finset (Fin n)) where
  toFun := sets
  invFun U := fun c => decide (c.2 ∈ U c.1)
  left_inv ω := by ext c; simp [sets]
  right_inv U := by ext i x; simp [sets]

lemma prod_bool (n : ℕ) (ρ : ℝ) (f : Fin n → Bool) :
    ∏ x, (if f x = true then ρ else 1 - ρ) =
      ρ ^ (Finset.univ.filter (fun x => f x = true)).card *
        (1 - ρ) ^ (n - (Finset.univ.filter (fun x => f x = true)).card) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun x => f x = true)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  omega

theorem indep_bridge {n r : ℕ} (p : Fin r → ℝ) (E : (Fin r → Finset (Fin n)) → Prop) :
    independentProbability p E =
      C1PW.prob (fun c : Fin r × Fin n => (probabilityParameter (p c.1) : ℝ))
        (fun ω => E (sets ω)) := by
  rw [Aux.independentProbability_eq_sum]
  unfold C1PW.prob C1PW.wt
  rw [Finset.sum_filter]
  rw [← (setsEquiv r n).sum_comp]
  apply Finset.sum_congr (Finset.ext (fun _ => by simp))
  intro ω _
  show (if E (sets ω) then _ else _) = _
  by_cases hE : E (sets ω)
  · rw [if_pos hE, if_pos hE]
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    have := prod_bool n (probabilityParameter (p i) : ℝ) (fun x => ω (i, x))
    simp only at this ⊢
    rw [this]
    rfl
  · rw [if_neg hE, if_neg hE]

end C1B

-- ===== module Round

open ThinningSprinkling306.ToughCycles
open Classical

namespace C1R

open C1C

variable {n : ℕ} (G : SimpleGraph (Fin n)) (m k : ℕ) (v : Fin k → Fin n)

abbrev Om (m n : ℕ) := Fin (m + 1) × Fin n → Bool

noncomputable def Wt (ω : Om m n) (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => ∃ j : Fin (m + 1), j.val ≤ i ∧ ω (j, x) = true)

noncomputable def U0 (ω : Om m n) : Finset (Fin n) :=
  Finset.univ.filter (fun x => ω (0, x) = true)

noncomputable def Cc (ω : Om m n) (i : ℕ) (j : Fin k) : Finset (Fin n) :=
  component G (Wt m ω i) (v j)

noncomputable def Reg (ω : Om m n) (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => ∃ j, x = v j ∨ x ∈ Cc G m k v ω i j ∨
    x ∈ externalNeighbors G (Cc G m k v ω i j))

def Hist (i : ℕ) (ω ω' : Om m n) : Prop :=
  ∀ c : Fin (m + 1) × Fin n, c.1.val ≤ i → c.2 ∈ Reg G m k v ω i → ω c = ω' c

def WJ (t : ℝ) (D : Fin k → Finset (Fin n)) : Prop :=
  ∃ r : ℕ, ∃ P : Fin r → Path G, (k : ℝ) * t / 4 ≤ (r : ℝ) ∧
    (∀ l, (P l).walk.length ≤ 3 ∧ JoinsParts D (P l)) ∧ DisjointOutside (unionParts D) P

def Succ (t : ℝ) (i : ℕ) (ω : Om m n) : Prop :=
  (∃ j, ω (0, v j) = false) ∨ (∃ a b, a ≠ b ∧ Cc G m k v ω i a = Cc G m k v ω i b) ∨
    WJ G k t (Cc G m k v ω i) ∨
    (∃ j, Cc G m k v ω i j ∩ U0 m ω ≠ Cc G m k v ω (i + 1) j ∩ U0 m ω)

variable {G m k v}

lemma Wt_mono (ω : Om m n) {i i' : ℕ} (h : i ≤ i') : Wt m ω i ⊆ Wt m ω i' := by
  intro x hx
  unfold Wt at hx ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨j, hj, h'⟩ := hx
  exact ⟨j, by omega, h'⟩

lemma U0_sub_Wt (ω : Om m n) (i : ℕ) : U0 m ω ⊆ Wt m ω i := by
  intro x hx
  unfold U0 at hx; unfold Wt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact ⟨0, by simp, hx⟩

lemma mem_Reg_v (ω : Om m n) (i : ℕ) (j : Fin k) : v j ∈ Reg G m k v ω i := by
  unfold Reg; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨j, Or.inl rfl⟩

lemma mem_Reg_C (ω : Om m n) (i : ℕ) (j : Fin k) {x : Fin n} (hx : x ∈ Cc G m k v ω i j) :
    x ∈ Reg G m k v ω i := by
  unfold Reg; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨j, Or.inr (Or.inl hx)⟩

lemma hist_Wt {i : ℕ} {ω ω' : Om m n} (h : Hist G m k v i ω ω') {x : Fin n}
    (hx : x ∈ Reg G m k v ω i) : (x ∈ Wt m ω i ↔ x ∈ Wt m ω' i) := by
  unfold Wt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, h'⟩; exact ⟨j, hj, by rw [← h (j, x) hj hx]; exact h'⟩
  · rintro ⟨j, hj, h'⟩; exact ⟨j, hj, by rw [h (j, x) hj hx]; exact h'⟩

lemma hist_Cc {i : ℕ} {ω ω' : Om m n} (h : Hist G m k v i ω ω') (j : Fin k) :
    Cc G m k v ω' i j = Cc G m k v ω i j := by
  unfold Cc
  apply component_determined
  intro x hx
  apply hist_Wt h
  unfold Reg; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨j, hx⟩

lemma hist_Reg {i : ℕ} {ω ω' : Om m n} (h : Hist G m k v i ω ω') :
    Reg G m k v ω' i = Reg G m k v ω i := by
  unfold Reg
  simp only [hist_Cc h]

lemma hist_equiv (i : ℕ) : Equivalence (Hist G m k v i) := by
  refine ⟨fun ω c _ _ => rfl, ?_, ?_⟩
  · intro ω ω' h c hc hR
    rw [hist_Reg h] at hR
    exact (h c hc hR).symm
  · intro ω ω' ω'' h1 h2 c hc hR
    rw [h1 c hc hR]
    apply h2 c hc
    rw [hist_Reg h1]; exact hR

lemma Cc_mono (ω : Om m n) {i i' : ℕ} (h : i ≤ i') (j : Fin k) :
    Cc G m k v ω i j ⊆ Cc G m k v ω i' j :=
  component_mono (Wt_mono ω h) (v j)

lemma Reg_mono (ω : Om m n) (i : ℕ) : Reg G m k v ω i ⊆ Reg G m k v ω (i + 1) := by
  intro x hx
  unfold Reg at hx ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨j, hj⟩ := hx
  refine ⟨j, ?_⟩
  rcases hj with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (Cc_mono ω (Nat.le_succ i) j h))
  · by_cases hx : x ∈ Cc G m k v ω (i + 1) j
    · exact Or.inr (Or.inl hx)
    · right; right
      unfold externalNeighbors at h ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      obtain ⟨-, u, hu, hux⟩ := h
      exact ⟨hx, u, Cc_mono ω (Nat.le_succ i) j hu, hux⟩

lemma hist_refine (i : ℕ) (ω ω' : Om m n) (h : Hist G m k v (i + 1) ω ω') :
    Hist G m k v i ω ω' := by
  -- first, agreement on rounds ≤ i over Reg ω i
  intro c hc hR
  exact h c (by omega) (Reg_mono ω i hR)

lemma hist_U0 {i : ℕ} {ω ω' : Om m n} (h : Hist G m k v i ω ω') {X : Finset (Fin n)}
    (hX : X ⊆ Reg G m k v ω i) : X ∩ U0 m ω' = X ∩ U0 m ω := by
  ext x
  simp only [Finset.mem_inter, U0, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hx, h'⟩; exact ⟨hx, by rw [h (0, x) (by simp) (hX hx)]; exact h'⟩
  · rintro ⟨hx, h'⟩; exact ⟨hx, by rw [← h (0, x) (by simp) (hX hx)]; exact h'⟩

lemma succ_det (t : ℝ) (i : ℕ) (ω ω' : Om m n) (h : Hist G m k v (i + 1) ω ω') :
    Succ G m k v t i ω ↔ Succ G m k v t i ω' := by
  have hi := hist_refine i ω ω' h
  have h0 : ∀ j, ω (0, v j) = ω' (0, v j) := fun j => h (0, v j) (by simp) (mem_Reg_v ω _ j)
  have hC : ∀ j, Cc G m k v ω' i j = Cc G m k v ω i j := hist_Cc hi
  have hC1 : ∀ j, Cc G m k v ω' (i + 1) j = Cc G m k v ω (i + 1) j := hist_Cc h
  have hCfun : Cc G m k v ω' i = Cc G m k v ω i := funext hC
  have hU : ∀ j, Cc G m k v ω i j ∩ U0 m ω' = Cc G m k v ω i j ∩ U0 m ω := by
    intro j; apply hist_U0 h
    intro x hx; exact mem_Reg_C ω _ j (Cc_mono ω (Nat.le_succ i) j hx)
  have hU1 : ∀ j, Cc G m k v ω (i + 1) j ∩ U0 m ω' = Cc G m k v ω (i + 1) j ∩ U0 m ω := by
    intro j; apply hist_U0 h
    intro x hx; exact mem_Reg_C ω _ j hx
  unfold Succ
  rw [hCfun]
  simp only [hC1, hU, hU1, h0]

end C1R

-- ===== module Round2

open ThinningSprinkling306.ToughCycles
open Classical

namespace C1R

open C1C C1PW

lemma prob_eq_filter {ι : Type*} [Fintype ι] (a : ι → ℝ) (A : (ι → Bool) → Prop) :
    prob a A = ∑ ω ∈ Finset.univ.filter A, wt a ω := by
  unfold prob; rw [Finset.sum_filter]

lemma one_sub_pow_le_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {N : ℕ} (hN : 1 ≤ u * N) :
    (1 - u) ^ N ≤ 1 / 2 := by
  have h1 : (1 - u) ^ N ≤ Real.exp (-u) ^ N := by
    apply pow_le_pow_left₀ (by linarith)
    have := Real.add_one_le_exp (-u); linarith
  rw [← Real.exp_nat_mul] at h1
  have h2 : Real.exp (N * -u) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by nlinarith)
  have h3 : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.add_one_le_exp 1
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  linarith

variable {n m : ℕ}

lemma escape_prob (a : Fin (m + 1) × Fin n → ℝ) (hval : Valid a) (p0 q : ℝ)
    (h0 : ∀ y, a (0, y) = p0) (h1 : ∀ i' : Fin (m + 1), i' ≠ 0 → ∀ x, a (i', x) = q)
    (i1 : Fin (m + 1)) (hi1 : i1 ≠ 0) {L : Type} (T : Finset L) (x y : L → Fin n)
    (hx : ∀ l ∈ T, ∀ l' ∈ T, l ≠ l' → x l ≠ x l') (hy : ∀ l ∈ T, ∀ l' ∈ T, l ≠ l' → y l ≠ y l')
    (hqp : q * p0 ≤ 1) (hN : 1 ≤ q * p0 * T.card) :
    1 / 2 ≤ prob a (fun ω => ∃ l ∈ T, ω (i1, x l) = true ∧ ω (0, y l) = true) := by
  have hcard : (0 : ℝ) ≤ T.card := by positivity
  have hq0 : 0 ≤ q * p0 := by
    by_contra hneg; push Not at hneg; nlinarith
  have hcompl := prob_compl a (fun ω => ∃ l ∈ T, ω (i1, x l) = true ∧ ω (0, y l) = true)
  have hforall : (fun ω : Fin (m + 1) × Fin n → Bool =>
      ¬ ∃ l ∈ T, ω (i1, x l) = true ∧ ω (0, y l) = true) =
      (fun ω => ∀ l ∈ T, ¬ (ω (i1, x l) = true ∧ ω (0, y l) = true)) := by
    funext ω; simp
  rw [hforall] at hcompl
  have hfam := indep_family a T (fun l => ({(i1, x l), (0, y l)} : Set (Fin (m + 1) × Fin n)))
    (fun l ω => ¬ (ω (i1, x l) = true ∧ ω (0, y l) = true)) ?_ ?_
  · rw [hfam] at hcompl
    have hone : ∀ l ∈ T, prob a (fun ω => ¬ (ω (i1, x l) = true ∧ ω (0, y l) = true)) =
        1 - q * p0 := by
      intro l _
      rw [prob_compl, prob_coord2 a (c := (i1, x l)) (c' := (0, y l))
        (by intro h; exact hi1 (congrArg Prod.fst h)), h1 i1 hi1, h0]
    rw [Finset.prod_congr rfl hone, Finset.prod_const] at hcompl
    have := one_sub_pow_le_half hq0 hqp (N := T.card) hN
    linarith
  · intro l hl l' hl' hne
    rw [Set.disjoint_left]
    intro c hc hc'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc hc'
    rcases hc with rfl | rfl <;> rcases hc' with h | h
    · exact hx l hl l' hl' hne (congrArg Prod.snd h)
    · exact hi1 (congrArg Prod.fst h)
    · exact hi1 (congrArg Prod.fst h).symm
    · exact hy l hl l' hl' hne (congrArg Prod.snd h)
  · intro l _ ω ω' hag
    simp only
    rw [hag (i1, x l) (by simp), hag (0, y l) (by simp)]

end C1R

-- ===== module Round3

open ThinningSprinkling306.ToughCycles
open Classical

namespace C1R

open C1C C1PW

variable {n m k : ℕ} {G : SimpleGraph (Fin n)} {v : Fin k → Fin n}

lemma round_prob (t : ℝ) (hG : Tough G t) (hk : 2 ≤ k) (hkt : 4 ≤ (k : ℝ) * t)
    (a : Fin (m + 1) × Fin n → ℝ) (hval : Valid a) (p0 q : ℝ)
    (h0 : ∀ y, a (0, y) = p0) (h1 : ∀ i' : Fin (m + 1), i' ≠ 0 → ∀ x, a (i', x) = q)
    (hpq : q * p0 = 4 / ((k : ℝ) * t))
    (i : ℕ) (hi : i < m) (ω₀ : Om m n) :
    (1 / 2) * prob a (fun ω => Hist G m k v i ω₀ ω) ≤
      prob a (fun ω => Hist G m k v i ω₀ ω ∧ Succ G m k v t i ω) := by
  have hS0 : 0 ≤ prob a (fun ω => Hist G m k v i ω₀ ω) := prob_nonneg hval _
  by_cases hA : (∃ j, ω₀ (0, v j) = false) ∨
      (∃ a b, a ≠ b ∧ Cc G m k v ω₀ i a = Cc G m k v ω₀ i b) ∨ WJ G k t (Cc G m k v ω₀ i)
  · have hall : ∀ ω, Hist G m k v i ω₀ ω → Succ G m k v t i ω := by
      intro ω hω
      have hC : Cc G m k v ω i = Cc G m k v ω₀ i := funext (hist_Cc hω)
      unfold Succ
      rw [hC]
      rcases hA with ⟨j, hj⟩ | h | h
      · left; refine ⟨j, ?_⟩
        rw [← hω (0, v j) (by simp) (mem_Reg_v ω₀ i j)]; exact hj
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    have : (fun ω => Hist G m k v i ω₀ ω ∧ Succ G m k v t i ω) =
        (fun ω => Hist G m k v i ω₀ ω) := by
      funext ω
      exact propext ⟨fun h => h.1, fun h => ⟨h, hall ω h⟩⟩
    rw [this]; linarith
  push Not at hA
  obtain ⟨hv0, hinj, hnWJ⟩ := hA
  have hv0' : ∀ j, ω₀ (0, v j) = true := fun j => by
    have := hv0 j; simpa using this
  set C := Cc G m k v ω₀ i with hCdef
  have hvC : ∀ j, v j ∈ C j := by
    intro j
    apply self_mem_component
    apply U0_sub_Wt ω₀ i
    unfold U0; simp [hv0' j]
  have hne : ∀ j, (C j).Nonempty := fun j => ⟨v j, hvC j⟩
  have hdisj : ∀ a b, a ≠ b → Disjoint (C a) (C b) := fun a b hab => comp_disjoint (hinj a b hab)
  have hnoedges : ∀ a b, a ≠ b → ∀ u ∈ C a, ∀ w ∈ C b, ¬ G.Adj u w :=
    fun a b hab u hu w hw hadj => comp_noadj (hinj a b hab) hu hw hadj
  obtain ⟨r, P, hr, hDO, htype⟩ := short_or_escape_paths G t C hk hG hne hdisj hnoedges
  set T1 := Finset.univ.filter (fun l => (P l).walk.length ≤ 3 ∧ JoinsParts C (P l)) with hT1
  set T2 := Finset.univ.filter (fun l => ¬ ((P l).walk.length ≤ 3 ∧ JoinsParts C (P l))) with hT2
  have hT1c : (T1.card : ℝ) < (k : ℝ) * t / 4 := by
    by_contra hcon
    push Not at hcon
    apply hnWJ
    refine ⟨T1.card, fun l => P (T1.equivFin.symm l), hcon, ?_, ?_⟩
    · intro l
      have := (T1.equivFin.symm l).2
      exact (Finset.mem_filter.1 this).2
    · intro l l' hll'
      apply hDO
      intro h
      apply hll'
      exact T1.equivFin.symm.injective (Subtype.ext h)
  have hsum : T1.card + T2.card = r := by
    rw [hT1, hT2, Finset.card_filter_add_card_filter_not]; simp
  have hT2c : (k : ℝ) * t / 4 ≤ T2.card := by
    have : (r : ℝ) = T1.card + T2.card := by exact_mod_cast hsum.symm
    linarith
  -- type-2 data
  have hty2 : ∀ l ∈ T2, (P l).walk.length = 2 ∧ (∃ j, (P l).first ∈ C j) ∧
      (P l).last ∉ unionParts C ∪ externalNeighbors G (unionParts C) := by
    intro l hl
    rw [hT2, Finset.mem_filter] at hl
    rcases htype l with h | h
    · exact absurd h hl.2
    · exact h
  set x : Fin r → Fin n := fun l => (P l).walk.getVert 1 with hxdef
  set y : Fin r → Fin n := fun l => (P l).last with hydef
  have hadj1 : ∀ l ∈ T2, G.Adj (P l).first (x l) := by
    intro l hl
    have h := (P l).walk.adj_getVert_succ (i := 0) (by rw [(hty2 l hl).1]; norm_num)
    rw [SimpleGraph.Walk.getVert_zero] at h
    exact h
  have hadj2 : ∀ l ∈ T2, G.Adj (x l) (y l) := by
    intro l hl
    have h := (P l).walk.adj_getVert_succ (i := 1) (by rw [(hty2 l hl).1]; norm_num)
    have h2 : (P l).walk.getVert 2 = (P l).last := by
      rw [← (hty2 l hl).1]; exact SimpleGraph.Walk.getVert_length _
    rw [h2] at h
    exact h
  have hxV : ∀ l, x l ∈ (P l).vertices := by
    intro l; unfold Path.vertices; rw [List.mem_toFinset]
    exact SimpleGraph.Walk.getVert_mem_support _ _
  have hyV : ∀ l, y l ∈ (P l).vertices := by
    intro l; unfold Path.vertices; rw [List.mem_toFinset]
    exact SimpleGraph.Walk.end_mem_support _
  have hyU : ∀ l ∈ T2, y l ∉ unionParts C := by
    intro l hl h; exact (hty2 l hl).2.2 (Finset.mem_union_left _ h)
  have hyN : ∀ l ∈ T2, y l ∉ externalNeighbors G (unionParts C) := by
    intro l hl h; exact (hty2 l hl).2.2 (Finset.mem_union_right _ h)
  have hxU : ∀ l ∈ T2, x l ∉ unionParts C := by
    intro l hl hxu
    apply hyN l hl
    unfold externalNeighbors
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hyU l hl, x l, hxu, hadj2 l hl⟩
  have hmemU : ∀ j, ∀ z ∈ C j, z ∈ unionParts C := by
    intro j z hz; unfold unionParts; exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hz⟩
  have hyReg : ∀ l ∈ T2, y l ∉ Reg G m k v ω₀ i := by
    intro l hl hR
    unfold Reg at hR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
    obtain ⟨j, hj⟩ := hR
    rcases hj with h | h | h
    · exact hyU l hl (h ▸ hmemU j _ (hvC j))
    · exact hyU l hl (hmemU j _ h)
    · unfold externalNeighbors at h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      obtain ⟨-, u, hu, hadj⟩ := h
      apply hyN l hl
      unfold externalNeighbors
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hyU l hl, u, hmemU j u hu, hadj⟩
  have hdistinct : ∀ l ∈ T2, ∀ l' ∈ T2, l ≠ l' → ∀ z z', z ∈ (P l).vertices →
      z ∉ unionParts C → z' ∈ (P l').vertices → z' ∉ unionParts C → z ≠ z' := by
    intro l _ l' _ hll' z z' hz hzU hz' hz'U hzz
    have := hDO l l' hll'
    rw [Finset.disjoint_left] at this
    exact this (Finset.mem_sdiff.2 ⟨hz, hzU⟩) (hzz ▸ Finset.mem_sdiff.2 ⟨hz', hz'U⟩)
  set i1 : Fin (m + 1) := ⟨i + 1, by omega⟩ with hi1def
  have hi1 : i1 ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp [hi1def] at this
  set E : Om m n → Prop := fun ω => ∃ l ∈ T2, ω (i1, x l) = true ∧ ω (0, y l) = true with hEdef
  have hkt0 : 0 < (k : ℝ) * t := by linarith
  have hE : 1 / 2 ≤ prob a E := by
    apply escape_prob a hval p0 q h0 h1 i1 hi1 T2 x y
    · intro l hl l' hl' hne
      exact hdistinct l hl l' hl' hne _ _ (hxV l) (hxU l hl) (hxV l') (hxU l' hl')
    · intro l hl l' hl' hne
      exact hdistinct l hl l' hl' hne _ _ (hyV l) (hyU l hl) (hyV l') (hyU l' hl')
    · rw [hpq, div_le_one hkt0]; exact hkt
    · rw [hpq, div_mul_eq_mul_div, le_div_iff₀ hkt0]; linarith
  -- E together with the history forces success
  have hES : ∀ ω, Hist G m k v i ω₀ ω → E ω → Succ G m k v t i ω := by
    intro ω hω hEω
    obtain ⟨l, hl, hxl, hyl⟩ := hEω
    obtain ⟨j, hj⟩ := (hty2 l hl).2.1
    have hC : Cc G m k v ω i j = C j := hist_Cc hω j
    right; right; right
    refine ⟨j, ?_⟩
    intro heq
    have hfirst : (P l).first ∈ Cc G m k v ω (i + 1) j := by
      apply Cc_mono ω (Nat.le_succ i) j; rw [hC]; exact hj
    have hxW : x l ∈ Wt m ω (i + 1) := by
      unfold Wt; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i1, le_rfl, hxl⟩
    have hyW : y l ∈ Wt m ω (i + 1) := by
      unfold Wt; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨0, by simp, hyl⟩
    have hxC := mem_of_adj hfirst hxW (hadj1 l hl)
    have hyC := mem_of_adj hxC hyW (hadj2 l hl)
    have hyU0 : y l ∈ U0 m ω := by unfold U0; simp [hyl]
    have : y l ∈ Cc G m k v ω i j ∩ U0 m ω := by
      rw [heq]; exact Finset.mem_inter.2 ⟨hyC, hyU0⟩
    rw [hC] at this
    exact hyU l hl (hmemU j _ (Finset.mem_inter.1 this).1)
  -- independence of the cylinder and E
  have hind := indep2 a {c | c.1.val ≤ i ∧ c.2 ∈ Reg G m k v ω₀ i}
    (fun ω => Hist G m k v i ω₀ ω) E
    (by
      intro ω ω' hag
      simp only [Hist]
      constructor
      · intro h c hc hR; rw [← hag c ⟨hc, hR⟩]; exact h c hc hR
      · intro h c hc hR; rw [hag c ⟨hc, hR⟩]; exact h c hc hR)
    (by
      intro ω ω' hag
      simp only [hEdef]
      have hx' : ∀ l ∈ T2, ω (i1, x l) = ω' (i1, x l) := by
        intro l _; apply hag; simp [hi1def]
      have hy' : ∀ l ∈ T2, ω (0, y l) = ω' (0, y l) := by
        intro l hl; apply hag
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_and]
        intro _; exact hyReg l hl
      constructor
      · rintro ⟨l, hl, h1, h2⟩; exact ⟨l, hl, (hx' l hl) ▸ h1, (hy' l hl) ▸ h2⟩
      · rintro ⟨l, hl, h1, h2⟩; exact ⟨l, hl, (hx' l hl).symm ▸ h1, (hy' l hl).symm ▸ h2⟩)
  have hmono : prob a (fun ω => Hist G m k v i ω₀ ω ∧ E ω) ≤
      prob a (fun ω => Hist G m k v i ω₀ ω ∧ Succ G m k v t i ω) :=
    prob_mono hval (fun ω h => ⟨h.1, hES ω h.1 h.2⟩)
  have hm2 := mul_le_mul_of_nonneg_left hE hS0
  have hind' : prob a (fun ω => Hist G m k v i ω₀ ω ∧ E ω) =
      prob a (fun ω => Hist G m k v i ω₀ ω) * prob a E := hind
  linarith

end C1R

-- ===== module End

open ThinningSprinkling306.ToughCycles
open Classical

namespace C1R

open C1C C1PW

lemma sum_filter_eq_prob {ι : Type*} [Fintype ι] (a : ι → ℝ) (A : (ι → Bool) → Prop)
    [inst : DecidablePred A] : ∑ ω ∈ Finset.univ.filter A, wt a ω = prob a A := by
  rw [prob_eq_filter]; congr

variable {n m k : ℕ} {G : SimpleGraph (Fin n)}

lemma WJ_mono {t : ℝ} {D D' : Fin k → Finset (Fin n)} (h : ∀ j, D j ⊆ D' j) (hW : WJ G k t D) :
    WJ G k t D' := by
  obtain ⟨r, P, hr, hP, hDO⟩ := hW
  refine ⟨r, P, hr, fun l => ⟨(hP l).1, ?_⟩, ?_⟩
  · obtain ⟨a, b, hab, ha, hb⟩ := (hP l).2
    exact ⟨a, b, hab, h a ha, h b hb⟩
  · intro l l' hll'
    have hsub : unionParts D ⊆ unionParts D' := by
      intro x hx; unfold unionParts at hx ⊢
      obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.1 hx
      exact Finset.mem_biUnion.2 ⟨j, hj, h j hx⟩
    exact Disjoint.mono (Finset.sdiff_subset_sdiff le_rfl hsub)
      (Finset.sdiff_subset_sdiff le_rfl hsub) (hDO l l' hll')

def Bad (v : Fin k → Fin n) (t : ℝ) (ω : Om m n) : Prop :=
  (∀ j, ω (0, v j) = true) ∧ (∀ a b, a ≠ b → Cc G m k v ω m a ≠ Cc G m k v ω m b) ∧
    ¬ WJ G k t (Cc G m k v ω m) ∧
    (∀ j, ∀ i < m, Cc G m k v ω i j ∩ U0 m ω = Cc G m k v ω (i + 1) j ∩ U0 m ω ∨
      2 * (Cc G m k v ω i j ∩ U0 m ω).card ≤ (Cc G m k v ω (i + 1) j ∩ U0 m ω).card)

/-- U' indexing for Lemma 2.1 -/
noncomputable def Useq (ω : Om m n) : ℕ → Finset (Fin n) :=
  fun i => if h : i < m + 1 then Finset.univ.filter (fun x => ω (⟨i, h⟩, x) = true) else ∅

lemma exposed_Useq (ω : Om m n) (i : ℕ) : exposed (Useq ω) i = Wt m ω i := by
  ext x
  unfold exposed Useq Wt
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, hx⟩
    split_ifs at hx with h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨⟨j, h⟩, by simp; omega, hx⟩
    · simp at hx
  · rintro ⟨j, hj, hx⟩
    refine ⟨j.val, by omega, ?_⟩
    rw [dif_pos j.2]
    simpa using hx

lemma Useq_zero (ω : Om m n) : Useq ω 0 = U0 m ω := by
  unfold Useq U0; rw [dif_pos (by omega)]; rfl

lemma bad_cover (t : ℝ) (ω : Om m n)
    (hnot : ¬ WellJoined G (Wt m ω m) (U0 m ω) k t) : ∃ v : Fin k → Fin n, Bad (G := G) v t ω := by
  unfold WellJoined at hnot
  push Not at hnot
  obtain ⟨C, hCinj, hCseed, hfail⟩ := hnot
  set W := Wt m ω m with hW
  have hpick : ∀ j, ∃ x, x ∈ C j ∩ U0 m ω ∧ C j = component G W x ∧ ∀ i < m,
      component G (Wt m ω i) x ∩ U0 m ω = component G (Wt m ω (i + 1)) x ∩ U0 m ω ∨
      2 * (component G (Wt m ω i) x ∩ U0 m ω).card ≤
        (component G (Wt m ω (i + 1)) x ∩ U0 m ω).card := by
    intro j
    have hs := hCseed j
    unfold seededComponents components at hs
    rw [Finset.mem_filter, Finset.mem_image] at hs
    obtain ⟨⟨a0, ha0W, ha0⟩, hne⟩ := hs
    have hcomp : C j ∈ components (restrictG G W) Finset.univ := by
      unfold components
      rw [Finset.mem_image]
      exact ⟨a0, Finset.mem_univ _, by rw [restrict_component_univ ha0W, ha0]⟩
    have hseed : (C j ∩ Useq ω 0).Nonempty := by rw [Useq_zero]; exact hne
    obtain ⟨x, hx, hdbl⟩ := seed_doubling_vertex (restrictG G W) m (Useq ω) (C j) hcomp hseed
    rw [Useq_zero] at hx
    refine ⟨x, hx, ?_, ?_⟩
    · rw [← ha0]
      exact (component_eq_of_mem (ha0 ▸ (Finset.mem_inter.1 hx).1)).symm
    · intro i hi
      have h := hdbl i hi
      rw [exposed_Useq, exposed_Useq, Useq_zero,
        restrict_component (Wt_mono ω (by omega)), restrict_component (Wt_mono ω (by omega))] at h
      exact h
  choose v hvC hvcomp hvdbl using hpick
  have hCc : ∀ j, Cc G m k v ω m j = C j := fun j => (hvcomp j).symm
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · intro j; have := (Finset.mem_inter.1 (hvC j)).2; unfold U0 at this; simpa using this
  · intro a b hab; rw [hCc, hCc]; exact fun h => hab (hCinj h)
  · intro hWJ
    have hCfun : Cc G m k v ω m = C := funext hCc
    rw [hCfun] at hWJ
    obtain ⟨r, P, hr, hP, hDO⟩ := hWJ
    choose Q hQl hQJ hQI hQV using fun l => C1S.shorten C (P l) (hP l).2
    apply hfail r Q hr
    · intro l; exact ⟨le_trans (hQl l) (hP l).1, hQJ l, hQI l⟩
    · intro l l' hll'
      exact Disjoint.mono (Finset.sdiff_subset_sdiff (hQV l) le_rfl)
        (Finset.sdiff_subset_sdiff (hQV l') le_rfl) (hDO l l' hll')
  · intro j i hi
    exact hvdbl j i hi

lemma count_doubling (a : ℕ → ℕ) (S : ℕ → Prop) [DecidablePred S] (m : ℕ) (h0 : 1 ≤ a 0)
    (hmono : ∀ i < m, a i ≤ a (i + 1)) (hdbl : ∀ i < m, S i → 2 * a i ≤ a (i + 1)) :
    ∀ i ≤ m, 2 ^ ((Finset.range i).filter S).card ≤ a i := by
  intro i
  induction i with
  | zero => intro _; simpa using h0
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hS : S i
    · rw [if_pos hS, Finset.card_insert_of_notMem (by simp), pow_succ]
      have := hdbl i (by omega) hS
      omega
    · rw [if_neg hS]
      have := hmono i (by omega)
      omega

lemma bad_count (v : Fin k → Fin n) (t : ℝ) (ω : Om m n) (hB : Bad (G := G) v t ω) :
    ((Finset.range m).filter (fun i => Succ G m k v t i ω)).card ≤ k * Nat.log 2 n := by
  obtain ⟨hv0, hdist, hnWJ, hdbl⟩ := hB
  set ch : Fin k → ℕ → Prop := fun j i =>
    Cc G m k v ω i j ∩ U0 m ω ≠ Cc G m k v ω (i + 1) j ∩ U0 m ω with hch
  have hvW : ∀ j i, v j ∈ Wt m ω i := by
    intro j i; apply U0_sub_Wt; unfold U0; simp [hv0 j]
  have hsub : (Finset.range m).filter (fun i => Succ G m k v t i ω) ⊆
      Finset.univ.biUnion (fun j => (Finset.range m).filter (fun i => ch j i)) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨him, hS⟩ := hi
    rw [Finset.mem_biUnion]
    unfold Succ at hS
    rcases hS with ⟨j, hj⟩ | ⟨a, b, hab, he⟩ | hW | ⟨j, hj⟩
    · exact absurd (hv0 j) (by simp [hj])
    · exfalso
      apply hdist a b hab
      have hb : v b ∈ Cc G m k v ω i a := by rw [he]; exact self_mem_component (hvW b i)
      have hb' : v b ∈ Cc G m k v ω m a := Cc_mono ω (by omega) a hb
      exact (component_eq_of_mem hb').symm
    · exact absurd (WJ_mono (fun j => Cc_mono ω (by omega) j) hW) hnWJ
    · exact ⟨j, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_range.2 him, hj⟩⟩
  have hper : ∀ j, ((Finset.range m).filter (fun i => ch j i)).card ≤ Nat.log 2 n := by
    intro j
    have hc := count_doubling (fun i => (Cc G m k v ω i j ∩ U0 m ω).card) (fun i => ch j i) m
      (by
        apply Finset.card_pos.2
        exact ⟨v j, Finset.mem_inter.2 ⟨self_mem_component (hvW j 0), by unfold U0; simp [hv0 j]⟩⟩)
      (by
        intro i _
        apply Finset.card_le_card
        exact Finset.inter_subset_inter (Cc_mono ω (Nat.le_succ i) j) le_rfl)
      (by
        intro i hi hS
        rcases hdbl j i hi with h | h
        · exact absurd h hS
        · exact h) m le_rfl
    apply Nat.le_log_of_pow_le (by norm_num)
    refine le_trans hc ?_
    calc (Cc G m k v ω m j ∩ U0 m ω).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  calc _ ≤ (Finset.univ.biUnion (fun j => (Finset.range m).filter (fun i => ch j i))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j, ((Finset.range m).filter (fun i => ch j i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin k, Nat.log 2 n := Finset.sum_le_sum (fun j _ => hper j)
    _ = k * Nat.log 2 n := by simp

end C1R

-- ===== module Final

open ThinningSprinkling306.ToughCycles
open Classical

namespace C1R

open C1C C1PW

lemma sum_filter_eq_prob' {ι : Type*} [Fintype ι] (a : ι → ℝ) (A : (ι → Bool) → Prop)
    [DecidablePred A] [inst : Fintype (ι → Bool)] :
    ∑ ω ∈ (@Finset.univ _ inst).filter A, wt a ω = prob a A := by
  rw [← sum_filter_eq_prob]
  congr 2
  ext; simp

lemma sum_wt' {ι : Type*} [Fintype ι] (a : ι → ℝ) [inst : Fintype (ι → Bool)] :
    ∑ ω ∈ (@Finset.univ _ inst), wt a ω = 1 := by
  rw [← sum_wt a]
  congr 1
  ext; simp

variable {n m k : ℕ} {G : SimpleGraph (Fin n)}

lemma claim_fixed (t : ℝ) (hG : Tough G t) (hk : 2 ≤ k) (hkt : 4 ≤ (k : ℝ) * t)
    (a : Fin (m + 1) × Fin n → ℝ) (hval : Valid a) (p0 q : ℝ)
    (h0 : ∀ y, a (0, y) = p0) (h1 : ∀ i' : Fin (m + 1), i' ≠ 0 → ∀ x, a (i', x) = q)
    (hpq : q * p0 = 4 / ((k : ℝ) * t)) :
    prob a (fun ω => ¬ WellJoined G (Wt m ω m) (U0 m ω) k t) * 3 ^ m ≤
      (n : ℝ) ^ k * 3 ^ (k * Nat.log 2 n) * 2 ^ m := by
  have hv : ∀ v : Fin k → Fin n, prob a (Bad (G := G) v t) * 3 ^ m ≤
      3 ^ (k * Nat.log 2 n) * 2 ^ m := by
    intro v
    have hd := C1Dom.dom_tail (wt a) (wt_nonneg hval) m (Hist G m k v) hist_equiv
      hist_refine (fun i' ω => Succ G m k v t (i' - 1) ω)
      (fun i _ ω ω' h => succ_det t i ω ω' h) (1 / 2) (by norm_num)
      (by
        intro i hi ω₀
        rw [sum_filter_eq_prob', sum_filter_eq_prob']
        exact round_prob t hG hk hkt a hval p0 q h0 h1 hpq i hi ω₀)
      3 (by norm_num) (k * Nat.log 2 n)
    rw [sum_filter_eq_prob', sum_wt'] at hd
    have h3 : (0 : ℝ) ≤ 3 ^ m := by positivity
    norm_num at hd
    refine le_trans (mul_le_mul_of_nonneg_right (prob_mono hval ?_) h3) hd
    intro ω hB
    have := bad_count v t ω hB
    convert this using 3
  have hcov : prob a (fun ω => ¬ WellJoined G (Wt m ω m) (U0 m ω) k t) ≤
      ∑ v : Fin k → Fin n, prob a (Bad (G := G) v t) := by
    calc _ ≤ prob a (fun ω => ∃ v ∈ (Finset.univ : Finset (Fin k → Fin n)), Bad (G := G) v t ω) := by
          apply prob_mono hval
          intro ω h
          obtain ⟨v, hv⟩ := bad_cover t ω h
          exact ⟨v, Finset.mem_univ _, hv⟩
      _ ≤ _ := prob_exists_le hval _ _
  calc _ ≤ (∑ v : Fin k → Fin n, prob a (Bad (G := G) v t)) * 3 ^ m :=
        mul_le_mul_of_nonneg_right hcov (by positivity)
    _ = ∑ v : Fin k → Fin n, prob a (Bad (G := G) v t) * 3 ^ m := Finset.sum_mul _ _ _
    _ ≤ ∑ _v : Fin k → Fin n, (3 : ℝ) ^ (k * Nat.log 2 n) * 2 ^ m :=
        Finset.sum_le_sum (fun v _ => hv v)
    _ = _ := by simp; ring

end C1R

-- ===== module Main

open ThinningSprinkling306.ToughCycles
open Classical
open Filter

namespace C1R

open C1C C1PW

lemma sets_zero {n m : ℕ} (ω : Om m n) : C1B.sets ω 0 = U0 m ω := rfl

lemma sets_union {n m : ℕ} (ω : Om m n) : sprinklingUnion (C1B.sets ω) = Wt m ω m := by
  ext x
  unfold sprinklingUnion C1B.sets Wt
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨j, hj⟩; exact ⟨j, by omega, hj⟩
  · rintro ⟨j, _, hj⟩; exact ⟨j, hj⟩

lemma pp_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (probabilityParameter x : ℝ) = x := by
  unfold probabilityParameter
  simp [h0, h1]

/-- the per-(j,k) estimate -/
lemma fixed_bound {n k : ℕ} (G : SimpleGraph (Fin n)) (p t : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hG : Tough G t) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hX : 2000 * Real.log n + 300 ≤ p ^ 2 * t) :
    1 - Real.exp (-(k : ℝ) * (1 / 1000) * p ^ 2 * t) ≤
      sprinklingProbability k p t (fun U => WellJoined G (sprinklingUnion U) (U 0) k t) := by
  obtain ⟨hp0, hp1⟩ := hp
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  set X := p ^ 2 * t with hXdef
  have hX300 : 300 ≤ X := by linarith
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hppos : 0 < p := by
    rcases hp0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hXdef; simp at hXdef; linarith
  have ht : X ≤ t := by
    have : 0 ≤ t := by
      by_contra hneg; push Not at hneg; nlinarith [sq_nonneg p]
    nlinarith
  have hpt : X ≤ p * t := by
    have : 0 ≤ t := by linarith
    have : p ^ 2 * t ≤ p * t := by nlinarith
    linarith
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set m := roundCount k p t with hm
  set q := roundProbability k p t with hq
  have hkpt : 16 ≤ (k : ℝ) * p * t := by nlinarith
  have hq0 : 0 ≤ q := by rw [hq]; unfold roundProbability; positivity
  have hq1 : q ≤ 1 := by
    rw [hq]; unfold roundProbability
    rw [div_le_one (by linarith)]; linarith
  set a : Fin (m + 1) × Fin n → ℝ := fun c =>
    (probabilityParameter ((fun i : Fin (roundCount k p t + 1) =>
      if i.val = 0 then p / 4 else roundProbability k p t) c.1) : ℝ) with ha
  have hval : Valid a := fun c => ⟨(probabilityParameter _).2.1, (probabilityParameter _).2.2⟩
  have h0 : ∀ y, a (0, y) = p / 4 := by
    intro y; simp only [ha, Fin.val_zero, if_true]; exact pp_eq (by linarith) (by linarith)
  have h1 : ∀ i' : Fin (m + 1), i' ≠ 0 → ∀ x, a (i', x) = q := by
    intro i' hi' x
    have hv : (i'.val = 0) = False := propext ⟨fun h => hi' (Fin.ext h), False.elim⟩
    simp only [ha, hv, if_false]
    exact pp_eq hq0 hq1
  have hkt : 4 ≤ (k : ℝ) * t := by nlinarith
  have hpq : q * (p / 4) = 4 / ((k : ℝ) * t) := by
    rw [hq]; unfold roundProbability
    field_simp
    ring
  have hclaim := claim_fixed (G := G) t hG hk hkt a hval (p / 4) q h0 h1 hpq
  -- rewrite the target probability
  have hbr : sprinklingProbability k p t (fun U => WellJoined G (sprinklingUnion U) (U 0) k t) =
      prob a (fun ω => WellJoined G (Wt m ω m) (U0 m ω) k t) := by
    unfold sprinklingProbability
    rw [C1B.indep_bridge]
    congr 1
    funext ω
    rw [sets_union, sets_zero]
  rw [hbr]
  have hc := prob_compl a (fun ω => WellJoined G (Wt m ω m) (U0 m ω) k t)
  -- bound the failure probability
  set F := prob a (fun ω => ¬ WellJoined G (Wt m ω m) (U0 m ω) k t) with hF
  have hF0 : 0 ≤ F := prob_nonneg hval _
  -- numeric: n^k 3^(k log n) ≤ n^(3k)
  have hnat : n ^ k * 3 ^ (k * Nat.log 2 n) ≤ n ^ (3 * k) := by
    have h3 : 3 ^ Nat.log 2 n ≤ n ^ 2 := by
      calc 3 ^ Nat.log 2 n ≤ 4 ^ Nat.log 2 n := Nat.pow_le_pow_left (by norm_num) _
        _ = (2 ^ Nat.log 2 n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
    calc n ^ k * 3 ^ (k * Nat.log 2 n) = n ^ k * (3 ^ Nat.log 2 n) ^ k := by rw [← pow_mul, mul_comm k]
      _ ≤ n ^ k * (n ^ 2) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
      _ = n ^ (3 * k) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hnatR : (n : ℝ) ^ k * 3 ^ (k * Nat.log 2 n) ≤ Real.exp (3 * k * Real.log n) := by
    have : (n : ℝ) ^ (3 * k) = Real.exp (3 * k * Real.log n) := by
      rw [← Real.exp_log (by exact_mod_cast hn : (0 : ℝ) < n)]
      rw [← Real.exp_nat_mul, Real.log_exp]
      push_cast; ring_nf
    rw [← this]; exact_mod_cast hnat
  -- (2/3)^m ≤ exp(-m/3)
  have h23 : (2 / 3 : ℝ) ^ m ≤ Real.exp (-(m : ℝ) / 3) := by
    have : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by
      have := Real.add_one_le_exp (-1 / 3); linarith
    calc (2 / 3 : ℝ) ^ m ≤ Real.exp (-1 / 3) ^ m := pow_le_pow_left₀ (by norm_num) this _
      _ = Real.exp (-(m : ℝ) / 3) := by rw [← Real.exp_nat_mul]; ring_nf
  have hmlow : (k : ℝ) * X / 128 - 1 ≤ m := by
    rw [hm]; unfold roundCount
    have := Nat.lt_floor_add_one ((k : ℝ) * p ^ 2 * t / 128)
    rw [hXdef]; nlinarith
  have hFb : F ≤ Real.exp (3 * k * Real.log n) * Real.exp (-(m : ℝ) / 3) := by
    have h3m : (0 : ℝ) < 3 ^ m := by positivity
    have : F * 3 ^ m ≤ Real.exp (3 * k * Real.log n) * 2 ^ m := by
      calc F * 3 ^ m ≤ (n : ℝ) ^ k * 3 ^ (k * Nat.log 2 n) * 2 ^ m := hclaim
        _ ≤ _ := mul_le_mul_of_nonneg_right hnatR (by positivity)
    have hdiv : F ≤ Real.exp (3 * k * Real.log n) * (2 / 3) ^ m := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ h3m]; exact this
    calc F ≤ _ := hdiv
      _ ≤ _ := mul_le_mul_of_nonneg_left h23 (Real.exp_pos _).le
  rw [← Real.exp_add] at hFb
  have hexp : 3 * k * Real.log n + -(m : ℝ) / 3 ≤ -(k : ℝ) * (1 / 1000) * p ^ 2 * t := by
    have hXe : -(k : ℝ) * (1 / 1000) * p ^ 2 * t = -(k : ℝ) * (1 / 1000) * X := by
      rw [hXdef]; ring
    rw [hXe]
    have hk0 : (0 : ℝ) ≤ k := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hX hk0, mul_nonneg hk0 hlog]
  have := Real.exp_le_exp.2 hexp
  linarith

end C1R

theorem solution :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (n : ℕ → ℕ) (G : (j : ℕ) → SimpleGraph (Fin (n j))) (p t : ℕ → ℝ),
        Tendsto n atTop atTop →
        (∀ j, p j ∈ Set.Icc (0 : ℝ) 1) →
        (∀ᶠ j in atTop, Tough (G j) (t j)) →
        Tendsto (fun j => p j ^ 2 * t j / Real.log (n j : ℝ)) atTop atTop →
        ∀ᶠ j in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ n j →
          1 - Real.exp (-(k : ℝ) * c₁ * p j ^ 2 * t j) ≤
            sprinklingProbability k (p j) (t j)
              (fun U => WellJoined (G j) (sprinklingUnion U) (U 0) k (t j)) := by
  refine ⟨1 / 1000, by norm_num, ?_⟩
  intro n G p t hn hp hG hpt
  have hlog : ∀ᶠ j in atTop, (1 : ℝ) ≤ Real.log (n j : ℝ) := by
    have : Tendsto (fun j => Real.log (n j : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
    exact this.eventually_ge_atTop 1
  have hn1 : ∀ᶠ j in atTop, 1 ≤ n j := hn.eventually_ge_atTop 1
  filter_upwards [hG, hlog, hn1, hpt.eventually_ge_atTop 2300] with j hGj hlj hnj hXj
  intro k hk _
  apply C1R.fixed_bound (G j) (p j) (t j) (hp j) hGj hk hnj
  have hl : 0 < Real.log (n j : ℝ) := by linarith
  rw [le_div_iff₀ hl] at hXj
  linarith
