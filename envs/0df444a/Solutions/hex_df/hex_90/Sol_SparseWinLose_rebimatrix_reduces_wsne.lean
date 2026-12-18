-- Prove2me | solution 1 for SparseWinLose.rebimatrix_reduces_wsne
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:24:52.304435+00:00
-- url     : https://prove2.me/submissions/9ed8bdf7-dd43-451e-b601-3b8f0084f9dc

import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_ec.hex_24.Def_SparseWinLose_SearchProblems
import Definitions.hex_9f.hex_ba.Def_SparseWinLose_Chain
import Definitions.hex_6c.hex_05.Def_SparseWinLose_TypeOneSim
import Definitions.hex_8e.hex_3a.Def_SparseWinLose_DualSim
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans
import Theorems.hex_07.hex_0d.Thm_SparseWinLose_Chain_start
import Theorems.hex_6a.hex_e6.Thm_SparseWinLose_Chain_swap
import Theorems.hex_cb.hex_b5.Thm_SparseWinLose_Chain_finish
import Theorems.hex_b5.hex_33.Thm_SparseWinLose_Chain_sortK
import Theorems.hex_22.hex_ab.Thm_SparseWinLose_Chain_sim81
import Theorems.hex_23.hex_6a.Thm_SparseWinLose_Chain_sim41
import Theorems.hex_b0.hex_7c.Thm_SparseWinLose_Chain_sim2
import Theorems.hex_fa.hex_45.Thm_SparseWinLose_Chain_sortD
import Theorems.hex_95.hex_83.Thm_SparseWinLose_Chain_simD

set_option autoImplicit false




namespace SparseWinLose.CL
open Chain

/-! ## Counting toolkit -/

lemma cnt_eq_of_bij {N M : ℕ} (v : Fin N → ℝ) (w : Fin M → ℝ) (S S' : Set ℝ)
    (f : Fin M → Fin N) (hf : ∀ i, w i ∈ S' → v (f i) ∈ S)
    (hinj : ∀ i i', w i ∈ S' → w i' ∈ S' → f i = f i' → i = i')
    (hsurj : ∀ c, v c ∈ S → ∃ i, w i ∈ S' ∧ f i = c) : cnt v S = cnt w S' := by
  classical
  unfold cnt
  rw [← Finset.card_image_of_injOn (f := f) (fun c hc c' hc' e => hinj c c'
    (by simpa using hc) (by simpa using hc') e)]
  congr 1
  ext c
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hc; exact hsurj c hc
  · rintro ⟨i, hi, rfl⟩; exact hf i hi

lemma cnt_congr {N : ℕ} (v : Fin N → ℝ) (S S' : Set ℝ) (h : ∀ i, v i ∈ S ↔ v i ∈ S') :
    cnt v S = cnt v S' :=
  cnt_eq_of_bij v v S S' id (fun i hi => (h i).2 hi) (fun i i' _ _ e => e)
    (fun c hc => ⟨c, (h c).1 hc, rfl⟩)

lemma cnt_eq_zero {N : ℕ} (v : Fin N → ℝ) (S : Set ℝ) (h : ∀ i, v i ∉ S) : cnt v S = 0 := by
  classical
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _; exact h i

lemma exists_of_cnt_pos {N : ℕ} (v : Fin N → ℝ) (S : Set ℝ) (h : 0 < cnt v S) :
    ∃ i, v i ∈ S := by
  classical
  unfold cnt at h
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h
  exact ⟨i, by simpa using hi⟩

lemma cnt_one_of {N : ℕ} (v : Fin N → ℝ) (S : Set ℝ) (x : Fin N) (h : ∀ c, v c ∈ S ↔ c = x) :
    cnt v S = 1 := by
  classical
  unfold cnt
  rw [Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact h c

lemma cnt_two_of {N : ℕ} (v : Fin N → ℝ) (S : Set ℝ) (x y : Fin N) (hxy : x ≠ y)
    (h : ∀ c, v c ∈ S ↔ c = x ∨ c = y) : cnt v S = 2 := by
  classical
  unfold cnt
  rw [Finset.card_eq_two]
  refine ⟨x, y, hxy, ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  exact h c

/-! ## Padding and new lines -/

/-- `v'` is `v` padded with zeros along the injection `ρ` -/
def Pad {n n' : ℕ} (ρ : Fin n → Fin n') (v : Fin n → ℝ) (v' : Fin n' → ℝ) : Prop :=
  Function.Injective ρ ∧ (∀ i, v' (ρ i) = v i) ∧ ∀ r, r ∉ Set.range ρ → v' r = 0

/-- a new line: `{0,1}`-valued with one or two `1`s -/
def NewL {n : ℕ} (v : Fin n → ℝ) : Prop :=
  (∀ r, v r = 0 ∨ v r = 1) ∧ 1 ≤ cnt v {1} ∧ cnt v {1} ≤ 2

section pad
variable {n n' : ℕ} {ρ : Fin n → Fin n'} {v : Fin n → ℝ} {v' : Fin n' → ℝ}

lemma cnt_pad (hp : Pad ρ v v') (S : Set ℝ) (h0 : (0:ℝ) ∉ S) : cnt v' S = cnt v S := by
  refine cnt_eq_of_bij v' v S S ρ (fun i hi => by rw [hp.2.1]; exact hi)
    (fun i i' _ _ e => hp.1 e) (fun c hc => ?_)
  by_cases hr : c ∈ Set.range ρ
  · obtain ⟨i, rfl⟩ := hr
    exact ⟨i, by rw [← hp.2.1]; exact hc, rfl⟩
  · rw [hp.2.2 c hr] at hc; exact absurd hc h0

lemma all_pad (hp : Pad ρ v v') (Q : ℝ → Prop) (h0 : Q 0) (h : ∀ i, Q (v i)) :
    ∀ r, Q (v' r) := by
  intro r
  by_cases hr : r ∈ Set.range ρ
  · obtain ⟨i, rfl⟩ := hr; rw [hp.2.1]; exact h i
  · rw [hp.2.2 r hr]; exact h0

lemma nz_pad (hp : Pad ρ v v') (h : ∃ i, v i ≠ 0) : ∃ r, v' r ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  exact ⟨ρ i, by rw [hp.2.1]; exact hi⟩

end pad

section newl
variable {n : ℕ} {v : Fin n → ℝ}

lemma cnt_new_eq (hv : NewL v) (S : Set ℝ) (h0 : (0:ℝ) ∉ S) (h1 : (1:ℝ) ∈ S) :
    cnt v S = cnt v {1} := by
  refine cnt_congr v S {1} fun i => ?_
  rcases hv.1 i with e | e <;> rw [e]
  · simp only [Set.mem_singleton_iff, zero_ne_one, iff_false]; exact h0
  · simp only [Set.mem_singleton_iff, iff_true]; exact h1

lemma cnt_new_zero (hv : NewL v) (S : Set ℝ) (h0 : (0:ℝ) ∉ S) (h1 : (1:ℝ) ∉ S) :
    cnt v S = 0 :=
  cnt_eq_zero v S fun i => by rcases hv.1 i with e | e <;> rw [e] <;> assumption

lemma nz_new (hv : NewL v) : ∃ i, v i ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_of_cnt_pos v {1} (by have := hv.2.1; omega)
  exact ⟨i, by rw [Set.mem_singleton_iff] at hi; rw [hi]; norm_num⟩

end newl

/-! ## Vector patterns: preserved by padding, satisfied by new lines -/

/-- a length-polymorphic vector predicate that is stable -/
def Stable (P : (N : ℕ) → (Fin N → ℝ) → Prop) : Prop :=
  (∀ (N N' : ℕ) (ρ : Fin N → Fin N') (v : Fin N → ℝ) (v' : Fin N' → ℝ),
    Pad ρ v v' → P N v → P N' v') ∧ ∀ (N : ℕ) (v : Fin N → ℝ), NewL v → P N v

lemma st_and {P Q : (N : ℕ) → (Fin N → ℝ) → Prop} (hP : Stable P) (hQ : Stable Q) :
    Stable (fun N v => P N v ∧ Q N v) :=
  ⟨fun N N' ρ v v' hp h => ⟨hP.1 N N' ρ v v' hp h.1, hQ.1 N N' ρ v v' hp h.2⟩,
    fun N v hv => ⟨hP.2 N v hv, hQ.2 N v hv⟩⟩

lemma st_vals (T : Set ℝ) (h0 : (0:ℝ) ∈ T) (h1 : (1:ℝ) ∈ T) :
    Stable (fun _ v => ∀ i, v i ∈ T) :=
  ⟨fun _ _ _ _ _ hp h => all_pad hp (· ∈ T) h0 h,
    fun _ _ hv i => by rcases hv.1 i with e | e <;> rw [e] <;> assumption⟩

lemma st_sparse : Stable (fun _ v => cnt v {a | a ≠ 0} ≤ 3) :=
  ⟨fun _ _ _ _ _ hp h => by beta_reduce at h ⊢; rw [cnt_pad hp _ (by simp)]; exact h,
    fun _ _ hv => by
      beta_reduce; rw [cnt_new_eq hv _ (by simp) (by simp)]; have := hv.2.2; omega⟩

lemma st_ones3 : Stable (fun _ v => cnt v {1} ≤ 3) :=
  ⟨fun _ _ _ _ _ hp h => by beta_reduce at h ⊢; rw [cnt_pad hp _ (by simp)]; exact h,
    fun _ _ hv => by beta_reduce; have := hv.2.2; omega⟩

lemma st_nz : Stable (fun _ v => ∃ i, v i ≠ 0) :=
  ⟨fun _ _ _ _ _ hp h => nz_pad hp h, fun _ _ hv => nz_new hv⟩

lemma st_re52col : Stable (fun _ v => Re52Col v) := by
  refine ⟨fun _ _ _ _ _ hp h => ?_, fun _ _ hv => ?_⟩
  all_goals beta_reduce at *
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · left; exact ⟨all_pad hp (fun x => x = 0 ∨ x = 1) (Or.inl rfl) h1,
        by rw [cnt_pad hp _ (by simp)]; exact h2⟩
    · right; exact ⟨all_pad hp (· ∈ ({0, 1, 2, 8} : Set ℝ)) (by simp) h1,
        by rw [cnt_pad hp _ (by simp)]; exact h2, by rw [cnt_pad hp _ (by simp)]; exact h3⟩
  · left; refine ⟨hv.1, ?_⟩; have := hv.2.1; have := hv.2.2; omega

lemma st_re52row : Stable (fun _ v => Re52Row v) := by
  refine ⟨fun _ _ _ _ _ hp h => ?_, fun _ _ hv => ?_⟩
  all_goals beta_reduce at *
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨all_pad hp (· ∈ ({0, 1, 2} : Set ℝ)) (by simp) h1,
        by rw [cnt_pad hp _ (by simp)]; exact h2⟩
    · right; exact ⟨all_pad hp (fun x => x = 0 ∨ x = 8) (Or.inl rfl) h1,
        by rw [cnt_pad hp _ (by simp)]; exact h2⟩
  · left
    refine ⟨fun i => by rcases hv.1 i with e | e <;> rw [e] <;> simp, ?_⟩
    rw [cnt_new_eq hv _ (by simp) (by simp)]; have := hv.2.2; omega

lemma st_s1col : Stable (fun _ v => Stage1Col v) := by
  refine ⟨fun _ _ _ _ _ hp h => ?_, fun _ _ hv => ?_⟩
  all_goals beta_reduce at *
  · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left; exact ⟨all_pad hp (· ∈ ({0, 1, 2} : Set ℝ)) (by simp) h1,
        by rw [cnt_pad hp _ (by simp)]; exact h2, by rw [cnt_pad hp _ (by simp)]; exact h3⟩
    · right; exact ⟨all_pad hp (· ∈ ({0, 1, 4} : Set ℝ)) (by simp) h1,
        by rw [cnt_pad hp _ (by simp)]; exact h2, by rw [cnt_pad hp _ (by simp)]; exact h3⟩
  · left
    refine ⟨fun i => by rcases hv.1 i with e | e <;> rw [e] <;> simp, ?_, ?_⟩
    · rw [cnt_new_eq hv _ (by simp) (by simp)]; have := hv.2.2; omega
    · rw [cnt_new_zero hv _ (by simp) (by simp)]; omega

lemma st_s1row : Stable (fun _ v => Stage1Row v) := by
  refine ⟨fun _ _ _ _ _ hp h => ?_, fun _ _ hv => ?_⟩
  all_goals beta_reduce at *
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · left; exact ⟨all_pad hp (fun x => x = 0 ∨ x = 1) (Or.inl rfl) h1,
        by rw [cnt_pad hp _ (by simp)]; exact h2⟩
    · right; left; exact ⟨all_pad hp (· ∈ ({0, 1, 2} : Set ℝ)) (by simp) h1,
        by rw [cnt_pad hp _ (by simp)]; exact h2, by rw [cnt_pad hp _ (by simp)]; exact h3⟩
    · right; right; exact ⟨all_pad hp (fun x => x = 0 ∨ x = 4) (Or.inl rfl) h1,
        by rw [cnt_pad hp _ (by simp)]; exact h2⟩
  · left; refine ⟨hv.1, ?_⟩; have := hv.2.2; omega

lemma st_s2col : Stable (fun _ v => Stage2Col v) := by
  refine ⟨fun _ _ _ _ _ hp h => ?_, fun _ _ hv => ?_⟩
  all_goals beta_reduce at *
  · obtain ⟨h1, h2, h3⟩ := h
    exact ⟨all_pad hp (· ∈ ({0, 1, 2} : Set ℝ)) (by simp) h1,
        by rw [cnt_pad hp _ (by simp)]; exact h2, by rw [cnt_pad hp _ (by simp)]; exact h3⟩
  · refine ⟨fun i => by rcases hv.1 i with e | e <;> rw [e] <;> simp, ?_, ?_⟩
    · rw [cnt_new_eq hv _ (by simp) (by simp)]; have := hv.2.2; omega
    · rw [cnt_new_zero hv _ (by simp) (by simp)]; omega

lemma st_s3row : Stable (fun _ v => Stage3Row v) := by
  refine ⟨fun _ _ _ _ _ hp h => ?_, fun _ _ hv => ?_⟩
  all_goals beta_reduce at *
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · left; exact ⟨all_pad hp (fun x => x = 0 ∨ x = 1) (Or.inl rfl) h1,
        by rw [cnt_pad hp _ (by simp)]; exact h2⟩
    · right; exact ⟨all_pad hp (· ∈ ({0, 1, 2} : Set ℝ)) (by simp) h1,
        by rw [cnt_pad hp _ (by simp)]; exact h2, by rw [cnt_pad hp _ (by simp)]; exact h3⟩
  · left; refine ⟨hv.1, ?_⟩; have := hv.2.2; omega

lemma st_s2row : Stable (fun _ v => Stage2Row v) := by
  refine ⟨fun N N' ρ v v' hp h => ?_, fun N v hv => Or.inl (st_s3row.2 N v hv)⟩
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (st_s3row.1 N N' ρ v v' hp h)
  · right; exact ⟨all_pad hp (fun x => x = 0 ∨ x = 2) (Or.inl rfl) h1,
      by rw [cnt_pad hp _ (by simp)]; exact h2⟩

/-! ## Extensions of matrices -/

/-- `M'` extends `M`: old rows and columns embedded injectively, zeros where an old line meets a
new line, and new lines `{0,1}`-valued with one or two `1`s -/
def ExtZ {n m n' m' : ℕ} (M : Fin n → Fin m → ℝ) (M' : Fin n' → Fin m' → ℝ) : Prop :=
  ∃ (ρ : Fin n → Fin n') (γ : Fin m → Fin m'), Function.Injective ρ ∧ Function.Injective γ ∧
    (∀ i j, M' (ρ i) (γ j) = M i j) ∧
    (∀ i c, c ∉ Set.range γ → M' (ρ i) c = 0) ∧
    (∀ r j, r ∉ Set.range ρ → M' r (γ j) = 0) ∧
    (∀ r, r ∉ Set.range ρ → NewL (M' r)) ∧
    (∀ c, c ∉ Set.range γ → NewL (fun r => M' r c))

section ext
variable {n m n' m' : ℕ} {M : Fin n → Fin m → ℝ} {M' : Fin n' → Fin m' → ℝ}

lemma rows_ext (hE : ExtZ M M') (P : (N : ℕ) → (Fin N → ℝ) → Prop) (hP : Stable P)
    (h : ∀ i, P m (M i)) : ∀ r, P m' (M' r) := by
  obtain ⟨ρ, γ, hρ, hγ, h1, h2, h3, h4, h5⟩ := hE
  intro r
  by_cases hr : r ∈ Set.range ρ
  · obtain ⟨i, rfl⟩ := hr
    exact hP.1 m m' γ (M i) (M' (ρ i)) ⟨hγ, fun j => h1 i j, fun c hc => h2 i c hc⟩ (h i)
  · exact hP.2 m' _ (h4 r hr)

lemma cols_ext (hE : ExtZ M M') (P : (N : ℕ) → (Fin N → ℝ) → Prop) (hP : Stable P)
    (h : ∀ j, P n (fun i => M i j)) : ∀ c, P n' (fun r => M' r c) := by
  obtain ⟨ρ, γ, hρ, hγ, h1, h2, h3, h4, h5⟩ := hE
  intro c
  by_cases hc : c ∈ Set.range γ
  · obtain ⟨j, rfl⟩ := hc
    exact hP.1 n n' ρ (fun i => M i j) (fun r => M' r (γ j))
      ⟨hρ, fun i => h1 i j, fun r hr => h3 r j hr⟩ (h j)
  · exact hP.2 n' _ (h5 c hc)

lemma side0_ext (hE : ExtZ M M') (h : Side0 n m M) : Side0 n' m' M' := by
  obtain ⟨hv, ⟨hr, hc⟩, hcol, hrow⟩ := h
  refine ⟨fun r => rows_ext hE _ (st_vals {0, 1, 2, 8} (by simp) (by simp)) (fun i => hv i) r,
    ⟨rows_ext hE _ st_sparse hr, cols_ext hE _ st_sparse hc⟩,
    cols_ext hE _ st_re52col hcol, rows_ext hE _ st_re52row hrow⟩

lemma nzc_ext (hE : ExtZ M M') (h : NZCols M) : NZCols M' :=
  cols_ext hE _ st_nz h

lemma ones3_ext (hE : ExtZ M M') (h : ColOnes3 M) : ColOnes3 M' :=
  cols_ext hE _ st_ones3 h

lemma side1_ext (hE : ExtZ M M') (h : Side1 n m M) : Side1 n' m' M' :=
  ⟨⟨cols_ext hE _ st_s1col h.1.1, rows_ext hE _ st_s1row h.1.2⟩, nzc_ext hE h.2⟩

lemma s2extra_ext (hE : ExtZ M M')
    (h : ∀ i, cnt (M i) {2} = 2 → ∀ j, M i j = 2 → cnt (fun i' => M i' j) {1} = 1) :
    ∀ r, cnt (M' r) {2} = 2 → ∀ c, M' r c = 2 → cnt (fun r' => M' r' c) {1} = 1 := by
  obtain ⟨ρ, γ, hρ, hγ, h1, h2, h3, h4, h5⟩ := hE
  intro r hr c hc
  by_cases hrr : r ∈ Set.range ρ
  · obtain ⟨i, rfl⟩ := hrr
    have hpi : Pad γ (M i) (M' (ρ i)) := ⟨hγ, fun j => h1 i j, fun c hc => h2 i c hc⟩
    rw [cnt_pad hpi _ (by simp)] at hr
    by_cases hcc : c ∈ Set.range γ
    · obtain ⟨j, rfl⟩ := hcc
      rw [h1] at hc
      have hpj : Pad ρ (fun i => M i j) (fun r => M' r (γ j)) :=
        ⟨hρ, fun i => h1 i j, fun r hr => h3 r j hr⟩
      rw [cnt_pad hpj _ (by simp)]
      exact h i hr j hc
    · rw [h2 i c hcc] at hc; norm_num at hc
  · rw [cnt_new_zero (h4 r hrr) _ (by simp) (by simp)] at hr; omega

lemma side2_ext (hE : ExtZ M M') (h : Side2 n m M) : Side2 n' m' M' :=
  ⟨⟨cols_ext hE _ st_s2col h.1.1, rows_ext hE _ st_s2row h.1.2.1, s2extra_ext hE h.1.2.2⟩,
    nzc_ext hE h.2.1, ones3_ext hE h.2.2⟩

lemma side3_ext (hE : ExtZ M M') (h : Side3 n m M) : Side3 n' m' M' :=
  ⟨⟨cols_ext hE _ st_s2col h.1.1, rows_ext hE _ st_s3row h.1.2⟩,
    nzc_ext hE h.2.1, ones3_ext hE h.2.2⟩

lemma side4_ext (hE : ExtZ M M') (h : Side4 n m M) : Side4 n' m' M' := by
  obtain ⟨hv, ⟨hr, hc⟩, hnz⟩ := h
  exact ⟨fun r => rows_ext hE _ (st_vals {0, 1} (by simp) (by simp)) (fun i => hv i) r,
    ⟨rows_ext hE _ st_sparse hr, cols_ext hE _ st_sparse hc⟩, nzc_ext hE hnz⟩

end ext

/-- permuting rows and columns is an extension -/
lemma ext_perm {n m : ℕ} (σ : Fin n ≃ Fin n) (τ : Fin m ≃ Fin m) (M : Fin n → Fin m → ℝ) :
    ExtZ M (fun r c => M (σ r) (τ c)) := by
  refine ⟨σ.symm, τ.symm, σ.symm.injective, τ.symm.injective, fun i j => by simp,
    fun i c hc => absurd ⟨τ c, by simp⟩ hc, fun r j hr => absurd ⟨σ r, by simp⟩ hr,
    fun r hr => absurd ⟨σ r, by simp⟩ hr, fun c hc => absurd ⟨τ c, by simp⟩ hc⟩

end SparseWinLose.CL




namespace SparseWinLose.RRWPf
open SparseWinLose.Chain SparseWinLose.CL

/-- a class closed under extensions -/
def Ext (p : (n m : ℕ) → (Fin n → Fin m → ℝ) → Prop) : Prop :=
  ∀ {n m n' m' : ℕ} (M : Fin n → Fin m → ℝ) (M' : Fin n' → Fin m' → ℝ), ExtZ M M' → p n m M →
    p n' m' M'

theorem ext0 : Ext Side0 := fun _ _ hE h => side0_ext hE h
theorem ext1 : Ext Side1 := fun _ _ hE h => side1_ext hE h
theorem ext2 : Ext Side2 := fun _ _ hE h => side2_ext hE h
theorem ext3 : Ext Side3 := fun _ _ hE h => side3_ext hE h
theorem ext4 : Ext Side4 := fun _ _ hE h => side4_ext hE h

theorem colP {p : (n m : ℕ) → (Fin n → Fin m → ℝ) → Prop} (hp : Ext p) :
    ∀ (n m : ℕ) (M : Fin n → Fin m → ℝ) (τ : Fin m ≃ Fin m), p n m M →
      p n m (fun i j => M i (τ j)) :=
  fun _ _ M τ h => hp _ _ (ext_perm (Equiv.refl _) τ M) h

theorem rowP {p : (n m : ℕ) → (Fin n → Fin m → ℝ) → Prop} (hp : Ext p) :
    ∀ (n m : ℕ) (M : Fin n → Fin m → ℝ) (τ : Fin n ≃ Fin n), p n m M →
      p n m (fun i j => M (τ i) j) :=
  fun _ _ M τ h => hp _ _ (ext_perm τ (Equiv.refl _) M) h

theorem bothP {p : (n m : ℕ) → (Fin n → Fin m → ℝ) → Prop} (hp : Ext p) :
    ∀ (n m : ℕ) (M : Fin n → Fin m → ℝ) (σ : Fin n ≃ Fin n) (τ : Fin m ≃ Fin m), p n m M →
      p n m (fun i j => M (σ i) (τ j)) :=
  fun _ _ M σ τ h => hp _ _ (ext_perm σ τ M) h

theorem main (a : ℕ) (ha : 0 < a) :
    ∃ c : ℕ, CardinalMatching.SearchReduces (ReBimatrix (fun m => 1 / ((a : ℝ) * m)))
      (SparseWinLoseWSNE c) := by
  have T := ConstrSOSP.searchReduces_trans
  obtain ⟨a1, c1, ha1, h1⟩ := sim81 Side0 (Or.inl rfl) a 1 ha
  obtain ⟨a2, c2, ha2, h2⟩ := sim81 Side1 (Or.inr rfl) a1 c1 ha1
  obtain ⟨a3, c3, ha3, h3⟩ := sim41 Side1 (Or.inl rfl) a2 c2 ha2
  obtain ⟨a4, c4, ha4, h4⟩ := sim41 Side2 (Or.inr rfl) a3 c3 ha3
  obtain ⟨a5, c5, ha5, h5⟩ := simD Side2 (Or.inl rfl) a4 c4 ha4
  obtain ⟨a6, c6, ha6, h6⟩ := simD Side3 (Or.inr rfl) a5 c5 ha5
  obtain ⟨a7, c7, ha7, h7⟩ := sim2 Side3 (Or.inl rfl) a6 c6 ha6
  obtain ⟨a8, c8, ha8, h8⟩ := sim2 Side4 (Or.inr rfl) a7 c7 ha7
  obtain ⟨c', hf⟩ := finish a8 c8 ha8
  refine ⟨c', ?_⟩
  -- stage 0 → stage 1 (row player, then column player)
  refine T _ _ _ (start a ha) ?_
  refine T _ _ _ (sortK 8 Side0 Side0 (colP ext0) (rowP ext0) _) ?_
  refine T _ _ _ h1 ?_
  refine T _ _ _ (swap Side1 Side0 _) ?_
  refine T _ _ _ (sortK 8 Side0 Side1 (colP ext0) (rowP ext1) _) ?_
  refine T _ _ _ h2 ?_
  -- stage 1 → stage 2
  refine T _ _ _ (sortK 4 Side1 Side1 (colP ext1) (rowP ext1) _) ?_
  refine T _ _ _ h3 ?_
  refine T _ _ _ (swap Side2 Side1 _) ?_
  refine T _ _ _ (sortK 4 Side1 Side2 (colP ext1) (rowP ext2) _) ?_
  refine T _ _ _ h4 ?_
  -- stage 2 → stage 3
  refine T _ _ _ (sortD Side2 (bothP ext2) _) ?_
  refine T _ _ _ h5 ?_
  refine T _ _ _ (swap Side3 Side2 _) ?_
  refine T _ _ _ (sortD Side3 (bothP ext3) _) ?_
  refine T _ _ _ h6 ?_
  -- stage 3 → sparse win-lose
  refine T _ _ _ (sortK 2 Side3 Side3 (colP ext3) (rowP ext3) _) ?_
  refine T _ _ _ h7 ?_
  refine T _ _ _ (swap Side4 Side3 _) ?_
  refine T _ _ _ (sortK 2 Side3 Side4 (colP ext3) (rowP ext4) _) ?_
  refine T _ _ _ h8 ?_
  exact hf

end SparseWinLose.RRWPf


theorem solution (a : ℕ) (ha : 0 < a) :
    ∃ c : ℕ, CardinalMatching.SearchReduces
      (SparseWinLose.ReBimatrix (fun m => 1 / ((a : ℝ) * m)))
      (SparseWinLose.SparseWinLoseWSNE c) :=
  SparseWinLose.RRWPf.main a ha
