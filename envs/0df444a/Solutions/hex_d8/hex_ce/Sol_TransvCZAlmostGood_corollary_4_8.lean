-- Prove2me | solution 1 for TransvCZAlmostGood.corollary_4_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:53:17.394226+00:00
-- url     : https://prove2.me/submissions/a2eded5e-ee36-45e5-a6c2-e49b4a629f0d

import Mathlib
import Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid
import Theorems.hex_e5.hex_13.Thm_RandProdExp_TwoSided_lemma_4_5
import Theorems.hex_79.hex_12.Thm_TransvCZAlmostGood_lemma_4_7

set_option autoImplicit false

open Classical

namespace W3A17D

open Finset RandProdExp.TwoSided TransvCZAlmostGood

section Gen

variable {n : ℕ}

lemma axisLine_congr' {t : ℕ} (j : Fin t) {y z : Fin t → Fin n} (h : ∀ i, i ≠ j → y i = z i) :
    axisLine j y = axisLine j z := by
  ext w
  simp only [axisLine, Set.mem_setOf_eq]
  constructor
  · intro hw i hi; rw [hw i hi, h i hi]
  · intro hw i hi; rw [hw i hi, h i hi]


end Gen

section KP

variable {K : Type} [Field K]

/-- a word of `Σ_{ℓ ⊆ M} C_ℓ` splits into directional parts supported on full lines of `M`. -/
lemma decomp_of_mem_lineSum {D n : ℕ} (M : Set (Fin D → Fin n))
    (C : Fin D → Submodule K (Fin n → K)) (w : (Fin D → Fin n) → K) (hw : w ∈ lineSum M C) :
    ∃ a : Fin D → ((Fin D → Fin n) → K), (∀ i, a i ∈ axisCode (C i) i) ∧
      (∀ i y, a i y ≠ 0 → axisLine i y ⊆ M) ∧ w = ∑ i, a i := by
  let P : ((Fin D → Fin n) → K) → Prop := fun v => ∃ a : Fin D → ((Fin D → Fin n) → K),
    (∀ i, a i ∈ axisCode (C i) i) ∧ (∀ i y, a i y ≠ 0 → axisLine i y ⊆ M) ∧ v = ∑ i, a i
  have hzero : P 0 := ⟨0, fun i => Submodule.zero_mem _, fun i y h => absurd rfl h, by simp⟩
  have hadd : ∀ u v, P u → P v → P (u + v) := by
    rintro u v ⟨a, ha1, ha2, rfl⟩ ⟨b, hb1, hb2, rfl⟩
    refine ⟨a + b, fun i => Submodule.add_mem _ (ha1 i) (hb1 i), fun i y h => ?_, ?_⟩
    · simp only [Pi.add_apply] at h
      by_cases hay : a i y = 0
      · rw [hay, zero_add] at h; exact hb2 i y h
      · exact ha2 i y hay
    · rw [← Finset.sum_add_distrib]; rfl
  have hbase : ∀ (i : Fin D) (z : Fin D → Fin n), axisLine i z ⊆ M →
      ∀ v ∈ lineCode (C i) i z, P v := by
    intro i z hz v hv
    refine ⟨Pi.single i v, fun j => ?_, fun j y h => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj; simp only [Pi.single_eq_same]; exact lineCode_le_axisCode _ _ _ hv
      · rw [Pi.single_eq_of_ne hj]; exact Submodule.zero_mem _
    · by_cases hj : j = i
      · subst hj
        simp only [Pi.single_eq_same] at h
        have hyz : y ∈ axisLine j z := by
          by_contra hc; exact h (hv.1 y hc)
        rw [axisLine_congr' j (fun k hk => hyz k hk)]; exact hz
      · rw [Pi.single_eq_of_ne hj] at h; exact absurd rfl h
    · rw [Finset.sum_pi_single']; simp
  show P w
  unfold lineSum at hw
  refine Submodule.iSup_induction (motive := P) _ hw (fun i v hv => ?_) hzero hadd
  refine Submodule.iSup_induction (motive := P) _ hv (fun z v hv => ?_) hzero hadd
  refine Submodule.iSup_induction (motive := P) _ hv (fun hz v hv => ?_) hzero hadd
  exact hbase i z hz v hv



end KP

section Three

variable {n : ℕ}

lemma f3c (j i : Fin 3) : i = j ∨ i = j + 1 ∨ i = j + 2 := by revert i j; decide
lemma f3n1 (j : Fin 3) : j + 1 ≠ j := by revert j; decide
lemma f3n2 (j : Fin 3) : j + 2 ≠ j := by revert j; decide
lemma f3n12 (j : Fin 3) : j + 1 ≠ j + 2 := by revert j; decide
lemma f3a1 (j : Fin 3) : j + 1 + 1 = j + 2 := by revert j; decide
lemma f3a2 (j : Fin 3) : j + 1 + 2 = j := by revert j; decide
lemma f3b1 (j : Fin 3) : j + 2 + 1 = j := by revert j; decide
lemma f3b2 (j : Fin 3) : j + 2 + 2 = j + 1 := by revert j; decide

/-- the point with coordinates `a, u, v` in positions `j, j+1, j+2`. -/
def mk3 (j : Fin 3) (a u v : Fin n) : Fin 3 → Fin n :=
  fun i => if i = j then a else if i = j + 1 then u else v

lemma mk3_j (j : Fin 3) (a u v : Fin n) : mk3 j a u v j = a := by simp [mk3]
lemma mk3_k (j : Fin 3) (a u v : Fin n) : mk3 j a u v (j + 1) = u := by
  simp [mk3, f3n1 j]
lemma mk3_l (j : Fin 3) (a u v : Fin n) : mk3 j a u v (j + 2) = v := by
  simp [mk3, f3n2 j, (f3n12 j).symm]
lemma mk3_eta (j : Fin 3) (y : Fin 3 → Fin n) : mk3 j (y j) (y (j + 1)) (y (j + 2)) = y := by
  funext i
  rcases f3c j i with rfl | rfl | rfl
  · exact mk3_j _ _ _ _
  · exact mk3_k _ _ _ _
  · exact mk3_l _ _ _ _

lemma eq_of_three (j : Fin 3) {y z : Fin 3 → Fin n} (h0 : y j = z j) (h1 : y (j + 1) = z (j + 1))
    (h2 : y (j + 2) = z (j + 2)) : y = z := by
  rw [← mk3_eta j y, ← mk3_eta j z, h0, h1, h2]

/-- a line fiber has `n` points. -/
lemma card_lineFiber (j : Fin 3) (u v : Fin n) :
    (univ.filter (fun y : Fin 3 → Fin n => y (j + 1) = u ∧ y (j + 2) = v)).card = n := by
  have h : (univ.filter (fun y : Fin 3 → Fin n => y (j + 1) = u ∧ y (j + 2) = v)).card =
      (univ : Finset (Fin n)).card := by
    refine Finset.card_bij' (fun y _ => y j) (fun a _ => mk3 j a u v)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨mk3_k _ _ _ _, mk3_l _ _ _ _⟩
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [← hy.1, ← hy.2]; exact mk3_eta j y
    · intro a _; exact mk3_j _ _ _ _
  rw [h, Finset.card_univ, Fintype.card_fin]

/-- a plane fiber has `n²` points. -/
lemma card_planeFiber (j : Fin 3) (a : Fin n) :
    (univ.filter (fun y : Fin 3 → Fin n => y j = a)).card = n * n := by
  have h : (univ.filter (fun y : Fin 3 → Fin n => y j = a)).card =
      (univ : Finset (Fin n × Fin n)).card := by
    refine Finset.card_bij' (fun y _ => (y (j + 1), y (j + 2))) (fun uv _ => mk3 j a uv.1 uv.2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro uv _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mk3_j _ _ _ _
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [← hy]; exact mk3_eta j y
    · intro uv _; simp [mk3_k, mk3_l]
  rw [h, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

lemma mem_axisLine3 (j : Fin 3) {y w : Fin 3 → Fin n} :
    w ∈ axisLine j y ↔ w (j + 1) = y (j + 1) ∧ w (j + 2) = y (j + 2) := by
  constructor
  · intro h; exact ⟨h _ (f3n1 j), h _ (f3n2 j)⟩
  · intro h i hi
    rcases f3c j i with rfl | rfl | rfl
    · exact absurd rfl hi
    · exact h.1
    · exact h.2


lemma lineWeight_mul_le3 {K : Type} [Field K] (M : Set (Fin 3 → Fin n)) (w : (Fin 3 → Fin n) → K)
    (i : Fin 3) (hw : ∀ y, w y ≠ 0 → axisLine i y ⊆ M) : lineWeight w i * n ≤ M.ncard := by
  set V := univ.filter (fun uv : Fin n × Fin n =>
    ∃ y : Fin 3 → Fin n, y (i + 1) = uv.1 ∧ y (i + 2) = uv.2 ∧ w y ≠ 0) with hV
  have h1 : lineWeight w i ≤ V.card := by
    unfold lineWeight
    have hsub : {ℓ : Set (Fin 3 → Fin n) | ∃ x, ℓ = axisLine i x ∧ ∃ y ∈ ℓ, w y ≠ 0} ⊆
        (fun uv : Fin n × Fin n => {w' : Fin 3 → Fin n | w' (i + 1) = uv.1 ∧ w' (i + 2) = uv.2}) ''
          (↑V : Set (Fin n × Fin n)) := by
      rintro ℓ ⟨x, rfl, y, hy, hwy⟩
      refine ⟨(y (i + 1), y (i + 2)), ?_, ?_⟩
      · simp only [hV, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        exact ⟨y, rfl, rfl, hwy⟩
      · ext w'
        simp only [Set.mem_setOf_eq]
        rw [mem_axisLine3 i]
        have hy' := (mem_axisLine3 i).1 hy
        rw [hy'.1, hy'.2]
    calc _ ≤ ((fun uv : Fin n × Fin n => {w' : Fin 3 → Fin n | w' (i + 1) = uv.1 ∧
          w' (i + 2) = uv.2}) '' (↑V : Set (Fin n × Fin n))).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (↑V : Set (Fin n × Fin n)).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = V.card := Set.ncard_coe_finset _
  set T := univ.filter (fun y : Fin 3 → Fin n => (y (i + 1), y (i + 2)) ∈ V) with hT
  have h2 : V.card * n = T.card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := T) (f := fun y => (y (i + 1), y (i + 2))) (t := V)
      (fun y hy => by simpa [hT] using hy)]
    rw [Finset.sum_const_nat]
    intro uv huv
    have : T.filter (fun y => (y (i + 1), y (i + 2)) = uv) =
        univ.filter (fun y : Fin 3 → Fin n => y (i + 1) = uv.1 ∧ y (i + 2) = uv.2) := by
      ext y
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩; rw [← h]; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        have e : (y (i + 1), y (i + 2)) = uv := by rw [h1, h2]
        exact ⟨e ▸ huv, e⟩
    rw [this, card_lineFiber]
  have h3 : (↑T : Set (Fin 3 → Fin n)) ⊆ M := by
    intro y hy
    simp only [hT, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, hV,
      Finset.mem_filter] at hy
    obtain ⟨y0, hy01, hy02, hwy0⟩ := hy
    apply hw y0 hwy0
    rw [mem_axisLine3 i]
    exact ⟨hy01.symm, hy02.symm⟩
  have h4 : T.card ≤ M.ncard := by
    rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard h3 (Set.toFinite _)
  calc lineWeight w i * n ≤ V.card * n := Nat.mul_le_mul_right _ h1
    _ = T.card := h2
    _ ≤ M.ncard := h4


/-- `S`-count on the direction-`j` line through `y`. -/
noncomputable def lc (S : Finset (Fin 3 → Fin n)) (j : Fin 3) (y : Fin 3 → Fin n) : ℕ :=
  (S.filter (fun z => z (j + 1) = y (j + 1) ∧ z (j + 2) = y (j + 2))).card

/-- `S`-count on the plane normal to `j` through `y`. -/
noncomputable def pc (S : Finset (Fin 3 → Fin n)) (j : Fin 3) (y : Fin 3 → Fin n) : ℕ :=
  (S.filter (fun z => z j = y j)).card

/-- the closure of `S` from the proof of [KP25, Lemma 18], `D = 3`. -/
def clo3 (S : Finset (Fin 3 → Fin n)) (e : ℝ) : Set (Fin 3 → Fin n) :=
  {y | y ∈ S ∨ (∃ j, e ≤ (lc S j y : ℝ)) ∨ (∃ j, e ^ 2 ≤ (pc S j y : ℝ)) ∨ e ^ 3 ≤ (S.card : ℝ)}

lemma sum_fiber_le3 (S' : Finset (Fin 3 → Fin n)) (j : Fin 3) (Q : Finset (Fin 3 → Fin n))
    (hQ : Set.InjOn (fun y : Fin 3 → Fin n => y j) (↑Q : Set (Fin 3 → Fin n))) :
    ∑ y ∈ Q, (S'.filter (fun w => w j = y j)).card ≤ S'.card := by
  rw [← Finset.sum_image (f := fun v : Fin n =>
    (S'.filter (fun w : Fin 3 → Fin n => w j = v)).card) hQ]
  calc _ ≤ ∑ v : Fin n, (S'.filter (fun w : Fin 3 → Fin n => w j = v)).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = S'.card := (Finset.card_eq_sum_card_fiberwise (s := S')
        (f := fun w : Fin 3 → Fin n => w j) (t := univ)
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))).symm

/-- a count bound: points `Q` with distinct `j`-coordinates whose fibers in `S'` are heavy. -/
lemma card_lt_of_heavy (S' : Finset (Fin 3 → Fin n)) (j : Fin 3) (Q : Finset (Fin 3 → Fin n))
    (hQ : Set.InjOn (fun y : Fin 3 → Fin n => y j) (↑Q : Set (Fin 3 → Fin n))) (e t : ℝ)
    (he : 0 < e) (hheavy : ∀ y ∈ Q, t ≤ ((S'.filter (fun w => w j = y j)).card : ℝ))
    (hS' : (S'.card : ℝ) < e * t) : (Q.card : ℝ) < e := by
  have h1 := sum_fiber_le3 S' j Q hQ
  have h2 : (Q.card : ℝ) * t ≤ S'.card := by
    calc (Q.card : ℝ) * t = ∑ _y ∈ Q, t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ Q, ((S'.filter (fun w => w j = y j)).card : ℝ) := Finset.sum_le_sum hheavy
      _ ≤ S'.card := by exact_mod_cast h1
  by_contra hc; push Not at hc
  have ht : 0 < t := by
    by_contra ht; push Not at ht
    have : (S'.card : ℝ) < 0 := lt_of_lt_of_le hS' (mul_nonpos_of_nonneg_of_nonpos he.le ht)
    linarith [(Nat.cast_nonneg S'.card : (0 : ℝ) ≤ S'.card)]
  nlinarith


lemma clo3_epsClosed (S : Finset (Fin 3 → Fin n)) (ε : ℝ) (hε : 0 < ε) (hn : 0 < n) :
    EpsClosed ε (clo3 S (ε * n / 8)) := by
  set e := ε * n / 8 with he
  have he0 : 0 < e := by positivity
  intro j z
  by_cases hsub : axisLine j z ⊆ clo3 S e
  · left; exact hsub
  right
  have hline : ∀ y, y ∈ axisLine j z ↔ y (j + 1) = z (j + 1) ∧ y (j + 2) = z (j + 2) :=
    fun y => mem_axisLine3 j
  have hS3 : (S.card : ℝ) < e ^ 3 := by
    by_contra h; push Not at h; exact hsub fun y _ => Or.inr (Or.inr (Or.inr h))
  have hlcj : ∀ y ∈ axisLine j z, lc S j y = lc S j z := by
    intro y hy; obtain ⟨h1, h2⟩ := (hline y).1 hy; unfold lc; rw [h1, h2]
  have hR : (lc S j z : ℝ) < e := by
    by_contra h; push Not at h
    exact hsub fun y hy => Or.inr (Or.inl ⟨j, by rw [hlcj y hy]; exact h⟩)
  have hpck : ∀ y ∈ axisLine j z, pc S (j + 1) y = pc S (j + 1) z := by
    intro y hy; unfold pc; rw [((hline y).1 hy).1]
  have hpcl : ∀ y ∈ axisLine j z, pc S (j + 2) y = pc S (j + 2) z := by
    intro y hy; unfold pc; rw [((hline y).1 hy).2]
  have hPk : (pc S (j + 1) z : ℝ) < e ^ 2 := by
    by_contra h; push Not at h
    exact hsub fun y hy => Or.inr (Or.inr (Or.inl ⟨j + 1, by rw [hpck y hy]; exact h⟩))
  have hPl : (pc S (j + 2) z : ℝ) < e ^ 2 := by
    by_contra h; push Not at h
    exact hsub fun y hy => Or.inr (Or.inr (Or.inl ⟨j + 2, by rw [hpcl y hy]; exact h⟩))
  have hinjl : ∀ Q : Finset (Fin 3 → Fin n), (∀ y ∈ Q, y ∈ axisLine j z) →
      Set.InjOn (fun y : Fin 3 → Fin n => y j) (↑Q : Set (Fin 3 → Fin n)) := by
    intro Q hQ y hy y' hy' h
    obtain ⟨a1, a2⟩ := (hline y).1 (hQ y hy)
    obtain ⟨b1, b2⟩ := (hline y').1 (hQ y' hy')
    exact eq_of_three j h (a1.trans b1.symm) (a2.trans b2.symm)
  set Qk := univ.filter (fun y : Fin 3 → Fin n => y ∈ axisLine j z ∧ e ≤ (lc S (j + 1) y : ℝ))
    with hQkdef
  set Ql := univ.filter (fun y : Fin 3 → Fin n => y ∈ axisLine j z ∧ e ≤ (lc S (j + 2) y : ℝ))
    with hQldef
  set Pj := univ.filter (fun y : Fin 3 → Fin n => y ∈ axisLine j z ∧ e ^ 2 ≤ (pc S j y : ℝ))
    with hPjdef
  have hQk : (Qk.card : ℝ) < e := by
    refine card_lt_of_heavy (S.filter (fun w => w (j + 2) = z (j + 2))) j Qk
      (hinjl Qk (fun y hy => (Finset.mem_filter.1 hy).2.1)) e e he0 ?_ ?_
    · intro y hy
      obtain ⟨hyl, hyh⟩ := (Finset.mem_filter.1 hy).2
      have hc : lc S (j + 1) y =
          ((S.filter (fun w => w (j + 2) = z (j + 2))).filter (fun w => w j = y j)).card := by
        unfold lc
        rw [Finset.filter_filter, f3a1, f3a2, ((hline y).1 hyl).2]
      rw [← hc]; exact hyh
    · have : ((S.filter (fun w => w (j + 2) = z (j + 2))).card : ℝ) = pc S (j + 2) z := rfl
      rw [this]; nlinarith
  have hQl : (Ql.card : ℝ) < e := by
    refine card_lt_of_heavy (S.filter (fun w => w (j + 1) = z (j + 1))) j Ql
      (hinjl Ql (fun y hy => (Finset.mem_filter.1 hy).2.1)) e e he0 ?_ ?_
    · intro y hy
      obtain ⟨hyl, hyh⟩ := (Finset.mem_filter.1 hy).2
      have hc : lc S (j + 2) y =
          ((S.filter (fun w => w (j + 1) = z (j + 1))).filter (fun w => w j = y j)).card := by
        unfold lc
        rw [Finset.filter_filter, f3b1, f3b2, ((hline y).1 hyl).1]
        congr 1
        apply Finset.filter_congr
        intro w _
        exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      rw [← hc]; exact hyh
    · have : ((S.filter (fun w => w (j + 1) = z (j + 1))).card : ℝ) = pc S (j + 1) z := rfl
      rw [this]; nlinarith
  have hPj : (Pj.card : ℝ) < e := by
    refine card_lt_of_heavy S j Pj (hinjl Pj (fun y hy => (Finset.mem_filter.1 hy).2.1)) e (e ^ 2)
      he0 ?_ ?_
    · intro y hy
      exact (Finset.mem_filter.1 hy).2.2
    · nlinarith
  set U := ((S.filter (fun w => w (j + 1) = z (j + 1) ∧ w (j + 2) = z (j + 2))) ∪ Qk) ∪ Ql ∪ Pj
    with hU
  have hsubU : clo3 S e ∩ axisLine j z ⊆ ↑U := by
    rintro y ⟨hyc, hyl⟩
    simp only [hU, Finset.coe_union, Set.mem_union, Finset.mem_coe]
    rcases hyc with hyS | ⟨i, hi⟩ | ⟨i, hi⟩ | hb
    · left; left; left
      exact Finset.mem_filter.2 ⟨hyS, (hline y).1 hyl⟩
    · rcases f3c j i with rfl | rfl | rfl
      · exfalso; rw [hlcj y hyl] at hi; linarith
      · left; left; right; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hyl, hi⟩
      · left; right; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hyl, hi⟩
    · rcases f3c j i with rfl | rfl | rfl
      · right; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hyl, hi⟩
      · exfalso; rw [hpck y hyl] at hi; linarith
      · exfalso; rw [hpcl y hyl] at hi; linarith
    · exfalso; linarith
  have hUc : (U.card : ℝ) < 4 * e := by
    have h1 : U.card ≤ (S.filter (fun w => w (j + 1) = z (j + 1) ∧ w (j + 2) = z (j + 2))).card +
        Qk.card + Ql.card + Pj.card := by
      calc U.card ≤ (((S.filter (fun w => w (j + 1) = z (j + 1) ∧ w (j + 2) = z (j + 2))) ∪ Qk) ∪
            Ql).card + Pj.card := Finset.card_union_le _ _
        _ ≤ ((S.filter (fun w => w (j + 1) = z (j + 1) ∧ w (j + 2) = z (j + 2))) ∪ Qk).card +
            Ql.card + Pj.card := by gcongr; exact Finset.card_union_le _ _
        _ ≤ _ := by gcongr; exact Finset.card_union_le _ _
    have h2 : ((S.filter (fun w => w (j + 1) = z (j + 1) ∧ w (j + 2) = z (j + 2))).card : ℝ) =
        lc S j z := rfl
    have h3 : (U.card : ℝ) ≤ ((S.filter (fun w => w (j + 1) = z (j + 1) ∧
        w (j + 2) = z (j + 2))).card : ℝ) + Qk.card + Ql.card + Pj.card := by exact_mod_cast h1
    rw [h2] at h3
    linarith
  calc ((clo3 S e ∩ axisLine j z).ncard : ℝ) ≤ (U.card : ℝ) := by
        have := Set.ncard_le_ncard hsubU (Set.toFinite _)
        rw [Set.ncard_coe_finset] at this
        exact_mod_cast this
    _ < 4 * e := hUc
    _ ≤ ε * n := by rw [he]; nlinarith


lemma card_filter_pair_mem (j : Fin 3) (B : Finset (Fin n × Fin n)) :
    (univ.filter (fun y : Fin 3 → Fin n => (y (j + 1), y (j + 2)) ∈ B)).card = B.card * n := by
  rw [Finset.card_eq_sum_card_fiberwise
    (s := univ.filter (fun y : Fin 3 → Fin n => (y (j + 1), y (j + 2)) ∈ B))
    (f := fun y => (y (j + 1), y (j + 2))) (t := B) (fun y hy => by simpa using hy)]
  rw [Finset.sum_const_nat]
  intro uv huv
  have : (univ.filter (fun y : Fin 3 → Fin n => (y (j + 1), y (j + 2)) ∈ B)).filter
      (fun y => (y (j + 1), y (j + 2)) = uv) =
      univ.filter (fun y : Fin 3 → Fin n => y (j + 1) = uv.1 ∧ y (j + 2) = uv.2) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩; rw [← h]; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      have e : (y (j + 1), y (j + 2)) = uv := by rw [h1, h2]
      exact ⟨e ▸ huv, e⟩
  rw [this, card_lineFiber]

lemma card_filter_coord_mem (j : Fin 3) (C : Finset (Fin n)) :
    (univ.filter (fun y : Fin 3 → Fin n => y j ∈ C)).card = C.card * (n * n) := by
  rw [Finset.card_eq_sum_card_fiberwise (s := univ.filter (fun y : Fin 3 → Fin n => y j ∈ C))
    (f := fun y => y j) (t := C) (fun y hy => by simpa using hy)]
  rw [Finset.sum_const_nat]
  intro v hv
  have : (univ.filter (fun y : Fin 3 → Fin n => y j ∈ C)).filter (fun y => y j = v) =
      univ.filter (fun y : Fin 3 → Fin n => y j = v) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hv, h⟩
  rw [this, card_planeFiber]

lemma clo3_card (S : Finset (Fin 3 → Fin n)) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hn : 0 < n) :
    ((clo3 S (ε * n / 8)).ncard : ℝ) ≤ 729 * S.card / ε ^ 3 := by
  set e := ε * n / 8 with he
  have he0 : 0 < e := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hε3 : 0 < ε ^ 3 := by positivity
  by_cases hbig : e ^ 3 ≤ (S.card : ℝ)
  · have huniv : clo3 S e = Set.univ := by
      ext y; simp only [clo3, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact Or.inr (Or.inr (Or.inr hbig))
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    push_cast
    have h1 : (n : ℝ) ^ 3 = 512 * e ^ 3 / ε ^ 3 := by
      rw [he]; field_simp; ring
    rw [h1, div_le_div_iff_of_pos_right hε3]
    nlinarith
  push Not at hbig
  have hL : ∀ j : Fin 3, ({y | e ≤ (lc S j y : ℝ)} : Set (Fin 3 → Fin n)).ncard * e ≤
      (S.card : ℝ) * n := by
    intro j
    set B := univ.filter (fun uv : Fin n × Fin n => e ≤
      ((S.filter (fun w => (w (j + 1), w (j + 2)) = uv)).card : ℝ)) with hB
    have hset : ({y | e ≤ (lc S j y : ℝ)} : Set (Fin 3 → Fin n)) =
        ↑(univ.filter (fun y : Fin 3 → Fin n => (y (j + 1), y (j + 2)) ∈ B)) := by
      ext y
      simp only [lc, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_univ, true_and, hB,
        Finset.mem_filter, Prod.mk.injEq]
    rw [hset, Set.ncard_coe_finset, card_filter_pair_mem]
    have h1 : (B.card : ℝ) * e ≤ S.card := by
      have h2 : ∑ uv ∈ B, (S.filter (fun w => (w (j + 1), w (j + 2)) = uv)).card ≤ S.card := by
        calc _ ≤ ∑ uv : Fin n × Fin n, (S.filter (fun w => (w (j + 1), w (j + 2)) = uv)).card :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = S.card := (Finset.card_eq_sum_card_fiberwise (s := S)
              (f := fun w : Fin 3 → Fin n => (w (j + 1), w (j + 2))) (t := univ)
              (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))).symm
      calc (B.card : ℝ) * e = ∑ _uv ∈ B, e := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ uv ∈ B, ((S.filter (fun w => (w (j + 1), w (j + 2)) = uv)).card : ℝ) := by
            refine Finset.sum_le_sum fun uv huv => ?_
            simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and] at huv
            exact huv
        _ ≤ S.card := by exact_mod_cast h2
    push_cast
    nlinarith
  have hP : ∀ j : Fin 3, ({y | e ^ 2 ≤ (pc S j y : ℝ)} : Set (Fin 3 → Fin n)).ncard * e ^ 2 ≤
      (S.card : ℝ) * (n * n) := by
    intro j
    set C := univ.filter (fun v : Fin n => e ^ 2 ≤ ((S.filter (fun w => w j = v)).card : ℝ))
      with hC
    have hset : ({y | e ^ 2 ≤ (pc S j y : ℝ)} : Set (Fin 3 → Fin n)) =
        ↑(univ.filter (fun y : Fin 3 → Fin n => y j ∈ C)) := by
      ext y
      simp only [pc, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_univ, true_and, hC,
        Finset.mem_filter]
    rw [hset, Set.ncard_coe_finset, card_filter_coord_mem]
    have h1 : (C.card : ℝ) * e ^ 2 ≤ S.card := by
      have h2 : ∑ v ∈ C, (S.filter (fun w => w j = v)).card ≤ S.card := by
        calc _ ≤ ∑ v : Fin n, (S.filter (fun w => w j = v)).card :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = S.card := (Finset.card_eq_sum_card_fiberwise (s := S)
              (f := fun w : Fin 3 → Fin n => w j) (t := univ)
              (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))).symm
      calc (C.card : ℝ) * e ^ 2 = ∑ _v ∈ C, e ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ C, ((S.filter (fun w => w j = v)).card : ℝ) := by
            refine Finset.sum_le_sum fun v hv => ?_
            simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact hv
        _ ≤ S.card := by exact_mod_cast h2
    push_cast
    have : (0 : ℝ) ≤ n * n := by positivity
    nlinarith
  -- cover
  set Ls : Fin 3 → Set (Fin 3 → Fin n) := fun j => {y | e ≤ (lc S j y : ℝ)} with hLs
  set Ps : Fin 3 → Set (Fin 3 → Fin n) := fun j => {y | e ^ 2 ≤ (pc S j y : ℝ)} with hPs
  have hsub : clo3 S e ⊆ ↑S ∪ (Ls 0 ∪ Ls 1 ∪ Ls 2) ∪ (Ps 0 ∪ Ps 1 ∪ Ps 2) := by
    intro y hy
    have f3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases hy with hyS | ⟨i, hi⟩ | ⟨i, hi⟩ | hb
    · left; left; exact hyS
    · left; right
      rcases f3 i with rfl | rfl | rfl
      · left; left; exact hi
      · left; right; exact hi
      · right; exact hi
    · right
      rcases f3 i with rfl | rfl | rfl
      · left; left; exact hi
      · left; right; exact hi
      · right; exact hi
    · exfalso; linarith
  have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hu : (↑S ∪ (Ls 0 ∪ Ls 1 ∪ Ls 2) ∪ (Ps 0 ∪ Ps 1 ∪ Ps 2)).ncard ≤
      S.card + ((Ls 0).ncard + (Ls 1).ncard + (Ls 2).ncard) +
        ((Ps 0).ncard + (Ps 1).ncard + (Ps 2).ncard) := by
    have a1 := Set.ncard_union_le (↑S ∪ (Ls 0 ∪ Ls 1 ∪ Ls 2)) (Ps 0 ∪ Ps 1 ∪ Ps 2)
    have a2 := Set.ncard_union_le (↑S : Set (Fin 3 → Fin n)) (Ls 0 ∪ Ls 1 ∪ Ls 2)
    have a3 := Set.ncard_union_le (Ls 0 ∪ Ls 1) (Ls 2)
    have a4 := Set.ncard_union_le (Ls 0) (Ls 1)
    have a5 := Set.ncard_union_le (Ps 0 ∪ Ps 1) (Ps 2)
    have a6 := Set.ncard_union_le (Ps 0) (Ps 1)
    rw [Set.ncard_coe_finset] at a2
    omega
  have htot : ((clo3 S e).ncard : ℝ) ≤ S.card + (((Ls 0).ncard : ℝ) + (Ls 1).ncard + (Ls 2).ncard) +
      (((Ps 0).ncard : ℝ) + (Ps 1).ncard + (Ps 2).ncard) := by
    exact_mod_cast hc.trans hu
  have hLb : ∀ j, ((Ls j).ncard : ℝ) ≤ 8 * S.card / ε := by
    intro j
    rw [le_div_iff₀ hε]
    have h1 : ((Ls j).ncard : ℝ) * e ≤ S.card * n := hL j
    have h2 : e = ε * n / 8 := he
    rw [h2] at h1
    nlinarith
  have hPb : ∀ j, ((Ps j).ncard : ℝ) ≤ 64 * S.card / ε ^ 2 := by
    intro j
    rw [le_div_iff₀ (by positivity)]
    have h1 : ((Ps j).ncard : ℝ) * e ^ 2 ≤ S.card * (n * n) := hP j
    have h2 : e ^ 2 = ε ^ 2 * (n * n) / 64 := by rw [he]; ring
    rw [h2] at h1
    have hnn : (0 : ℝ) < n * n := by positivity
    nlinarith
  have hfin : (S.card : ℝ) + 3 * (8 * S.card / ε) + 3 * (64 * S.card / ε ^ 2) ≤
      729 * S.card / ε ^ 3 := by
    rw [show (S.card : ℝ) + 3 * (8 * S.card / ε) + 3 * (64 * S.card / ε ^ 2) =
        (S.card * ε ^ 3 + 24 * S.card * ε ^ 2 + 192 * S.card * ε) / ε ^ 3 by field_simp; ring]
    apply div_le_div_of_nonneg_right _ hε3.le
    have h1 : ε ^ 3 ≤ 1 := pow_le_one₀ hε.le hε1
    have h2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
    nlinarith
  linarith [hLb 0, hLb 1, hLb 2, hPb 0, hPb 1, hPb 2]

end Three

section Final

variable {K : Type} [Field K]

/-- [KP25, Lemma 19] for `D = 3`. -/
lemma kp_three {n : ℕ} (hn : 0 < n) (C : Fin 3 → Submodule K (Fin n → K)) (ε : ℝ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (h : ∀ M : Set (Fin 3 → Fin n), EpsClosed ε M → InnerGenerated M C) :
    IsProductExpanding (ε ^ 3 / (3 * (2 ^ 3 + 1) ^ 3)) C := by
  intro w hw
  set S := univ.filter (fun y : Fin 3 → Fin n => w y ≠ 0) with hS
  set M' := clo3 S (ε * n / 8) with hM'
  have hcl := clo3_epsClosed S ε hε0 hn
  have hsupp : ∀ y, y ∉ M' → w y = 0 := by
    intro y hy; by_contra hne
    exact hy (Or.inl (by simp [hS, hne]))
  have hls := h M' hcl w hw hsupp
  obtain ⟨a, ha1, ha2, ha3⟩ := decomp_of_mem_lineSum M' C w hls
  refine ⟨a, ha1, ha3, ?_⟩
  have hlw : ∀ i, (lineWeight (a i) i : ℝ) * n ≤ M'.ncard := fun i => by
    exact_mod_cast lineWeight_mul_le3 M' (a i) i (ha2 i)
  have hcard := clo3_card S ε hε0 hε1 hn
  have hhw : hammingWeight w = S.card := by
    unfold hammingWeight
    rw [← Set.ncard_coe_finset]; congr 1; ext y; simp [hS]
  rw [hhw, Fin.sum_univ_three]
  have h0 := hlw 0
  have h1 := hlw 1
  have h2 := hlw 2
  have hε3 : 0 < ε ^ 3 := by positivity
  have key : ε ^ 3 * (M'.ncard : ℝ) ≤ 729 * S.card := by
    have := hcard
    rw [le_div_iff₀ hε3] at this; linarith
  have : ε ^ 3 / (3 * (2 ^ 3 + 1) ^ 3) * n * ((lineWeight (a 0) 0 : ℝ) + lineWeight (a 1) 1 +
      lineWeight (a 2) 2) = ε ^ 3 / 2187 * ((lineWeight (a 0) 0 : ℝ) * n +
        (lineWeight (a 1) 1 : ℝ) * n + (lineWeight (a 2) 2 : ℝ) * n) := by ring
  rw [this]
  have h3 : ε ^ 3 / 2187 * ((lineWeight (a 0) 0 : ℝ) * n + (lineWeight (a 1) 1 : ℝ) * n +
      (lineWeight (a 2) 2 : ℝ) * n) ≤ ε ^ 3 / 2187 * (3 * M'.ncard) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  calc _ ≤ ε ^ 3 / 2187 * (3 * M'.ncard) := h3
    _ = (ε ^ 3 * M'.ncard) / 729 := by ring
    _ ≤ 729 * S.card / 729 := by apply div_le_div_of_nonneg_right key (by norm_num)
    _ = S.card := by ring

end Final

section TE

variable {F : Type} [Field F]

lemma prod_update_eq {t n : ℕ} (y : Fin t → Fin n) (i : Fin t) (s : Fin n)
    (f : Fin t → Fin n → F) (e : Fin t → ℕ) :
    ∏ j, f j (Function.update y i s j) ^ e j =
      f i s ^ e i * ∏ j ∈ univ.erase i, f j (y j) ^ e j := by
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- tensor evaluations are tensor codewords. -/
lemma tensorEval_mem {t n m : ℕ} (x : Fin t → Fin n → F) (c : (Fin t → Fin m) → F) :
    (fun a => tensorEval x c a) ∈ tensorCode (fun j => rsCode (x j) m) := by
  unfold tensorCode
  rw [Submodule.mem_iInf]
  intro i y
  have h : restrictLine (fun a => tensorEval x c a) i y =
      ∑ e : Fin t → Fin m, (c e * ∏ j ∈ univ.erase i, x j (y j) ^ (e j : ℕ)) •
        (fun s => x i s ^ (e i : ℕ)) := by
    funext s
    simp only [restrictLine, tensorEval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [prod_update_eq y i s x (fun j => (e j : ℕ))]
    ring
  rw [h]
  exact Submodule.sum_mem _ fun e _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨e i, rfl⟩)


end TE

lemma cond449_of {ν ε : ℝ} (hε : 0 < ε) (hcond : Cond475 ε ν) (n : ℕ) (hn : 1 / ε ≤ n) :
    Cond449 ε n ⌊ν * n⌋₊ := by
  unfold Cond449
  unfold Cond475 at hcond
  have h1 := Int.ceil_lt_add_one (ε * n)
  have h2 := Int.ceil_lt_add_one (Real.sqrt (2 * ε) * n)
  have h3 := Int.ceil_lt_add_one ((6 * ε) ^ ((1 : ℝ) / 3) * n)
  have h4 : ν * n - 1 < (⌊ν * n⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hs : Real.sqrt (2 * ε) * n ≤ Real.sqrt (6 * ε) * n :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hn0
  have hr : (6 * ε) ^ ((1 : ℝ) / 3) * n ≤ (18 * ε) ^ ((1 : ℝ) / 3) * n :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)) hn0
  have hs0 : 0 ≤ Real.sqrt (2 * ε) * n := by positivity
  have hεn : 1 ≤ ε * n := by
    rw [div_le_iff₀ hε] at hn; linarith
  have hν : (23 * ε + 4 * Real.sqrt (6 * ε) + (18 * ε) ^ ((1 : ℝ) / 3) + Real.sqrt (2 * ε)) * n ≤
      ν * n := mul_le_mul_of_nonneg_right hcond hn0
  have hν' : 23 * (ε * n) + 4 * (Real.sqrt (6 * ε) * n) + (18 * ε) ^ ((1 : ℝ) / 3) * n +
      Real.sqrt (2 * ε) * n ≤ ν * n := by linarith [hν]
  have key : (((2 * (⌈ε * n⌉ + ⌈Real.sqrt (2 * ε) * n⌉) + ⌈(6 * ε) ^ ((1 : ℝ) / 3) * n⌉ +
      2 * ((⌈ε * n⌉ - 1) + ⌈Real.sqrt (2 * ε) * n⌉ + ⌈ε * n⌉) : ℤ)) : ℝ) <
      (((⌊ν * n⌋₊ : ℤ) - 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have := Int.cast_lt.1 key
  omega

end W3A17D

open TransvCZAlmostGood
open RandProdExp.TwoSided in
/-- Corollary 4.8: under (4.75), for sufficiently large `n`, every `ϵ`-closed `M ⊆ [n]^3` is
extendable for `C_1 ⊗ C_2 ⊗ C_3` built on evaluation sets obtained in Lemma 4.5, and
`ρ(C_1^⊥, C_2^⊥, C_3^⊥) ≥ ϵ^3 / (3(2^3+1)^3)` (eq. (4.112)). -/
theorem solution (ν : ℝ) (hν0 : 0 < ν) (hν1 : ν < 1) (ε : ℝ) (hε : 0 < ε)
    (hcond : Cond475 ε ν) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (F : Type) [Field F] [Fintype F] [CharP F 2] (x : Fin 3 → Fin n → F),
      (∀ j, Function.Injective (x j)) → Lemma45Sets x ⌊ν * n⌋₊ →
      (∀ M : Set (Fin 3 → Fin n), EpsClosed ε M →
        Extendable M (fun j => rsCode (x j) ⌊ν * n⌋₊)) ∧
      IsProductExpanding (ε ^ 3 / (3 * (2 ^ 3 + 1) ^ 3))
        (fun j => GoodQLTC.dualCode (rsCode (x j) ⌊ν * n⌋₊)) := by
  obtain ⟨n₁, h47⟩ := TransvCZAlmostGood.lemma_4_7 ν hν0 hν1 ε hε hcond
  refine ⟨max n₁ (max 2 ⌈1 / ε⌉₊), fun n hn F _ _ _ x hx hsets => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : 1 / ε ≤ (n : ℝ) := by
    have : ⌈1 / ε⌉₊ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  set m := ⌊ν * n⌋₊ with hm
  have h449 : Cond449 ε n m := W3A17D.cond449_of hε hcond n hn3
  have hext : ∀ M : Set (Fin 3 → Fin n), EpsClosed ε M →
      Extendable M (fun j => rsCode (x j) m) := by
    intro M hM f hf
    set L := lineUnion M with hL
    have hLM : L ⊆ M := by
      intro y hy
      simp only [hL, lineUnion, Set.mem_iUnion] at hy
      obtain ⟨j, z, hjz, hyz⟩ := hy
      exact hjz hyz
    set fL : (Fin 3 → Fin n) → F := fun y => if y ∈ L then f y else 0 with hfL
    have hfLloc : fL ∈ localWords L (fun j => rsCode (x j) m) := by
      refine ⟨fun y hy => by simp [hfL, hy], fun i y hiy => ?_⟩
      have heq : restrictLine fL i y = restrictLine f i y := by
        funext t
        simp only [restrictLine, hfL]
        rw [if_pos]
        apply hiy
        intro k hk
        simp [Function.update_of_ne hk]
      rw [heq]
      exact hf.2 i y (hiy.trans hLM)
    obtain ⟨c0, hc0, hc0L⟩ := h47 n hn1 F x hx hsets M hM fL hfLloc
    have hint : ∀ p ∈ sparsePart M, PointInterp x m M p := (hsets m le_rfl).1 ε h449 M hM
    choose! c hc1 hc2 using hint
    set Sp := (Set.toFinite (sparsePart M)).toFinset with hSp
    refine ⟨c0 + ∑ p ∈ Sp, ((f p - c0 p) / tensorEval x (c p) p) • (fun a => tensorEval x (c p) a),
      ?_, ?_⟩
    · exact Submodule.add_mem _ hc0
        (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (W3A17D.tensorEval_mem x (c p)))
    · intro y hy
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hyL : y ∈ L
      · rw [hc0L y hyL, Finset.sum_eq_zero, add_zero]
        · simp [hfL, hyL]
        · intro p hp
          have hp' : p ∈ sparsePart M := by simpa [hSp] using hp
          rw [hc2 p hp' y hy (fun h => hp'.2 (h ▸ hyL)), mul_zero]
      · have hyS : y ∈ sparsePart M := ⟨hy, hyL⟩
        rw [Finset.sum_eq_single y]
        · rw [div_mul_cancel₀ _ (hc1 y hyS)]; ring
        · intro p hp hpy
          rw [hc2 p (by simpa [hSp] using hp) y hy (Ne.symm hpy), mul_zero]
        · intro h; exact absurd (by simpa [hSp] using hyS) h
  refine ⟨hext, ?_⟩
  have hε1 : ε ≤ 1 := by
    unfold Cond475 at hcond
    have h1 : 0 ≤ Real.sqrt (6 * ε) := Real.sqrt_nonneg _
    have h2 : 0 ≤ (18 * ε) ^ ((1 : ℝ) / 3) := by positivity
    have h3 : 0 ≤ Real.sqrt (2 * ε) := Real.sqrt_nonneg _
    linarith
  apply W3A17D.kp_three (by omega) _ ε hε hε1
  intro M hM
  have hT := RandProdExp.TwoSided.lemma_4_5 3 n (by norm_num) hn2 (fun j => rsCode (x j) m) M
  exact (hT.out 0 1).1 (hext M hM)
