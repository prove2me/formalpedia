-- Prove2me | solution 1 for CatalyticNC2.algorithm_correct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:48:20.496881+00:00
-- url     : https://prove2.me/submissions/9f5461c2-306e-4291-bd8d-37403bb564f3

import Mathlib
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Theorems.hex_6f.hex_a2.Thm_CatalyticNC2_pivot_identity
import Theorems.hex_37.hex_7e.Thm_CatalyticNC2_glue_bilinear
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Theorems.hex_53.hex_f7.Thm_CatalyticNC2_trueTable_univ
import Theorems.hex_1d.hex_d9.Thm_CatalyticNC2_slab_matrix_product
import Theorems.hex_43.hex_f7.Thm_CatalyticNC2_slab_unfold
import Theorems.hex_55.hex_72.Thm_CatalyticNC2_slab_recursion
import Theorems.hex_4a.hex_1e.Thm_CatalyticNC2_round_eq_of_valueWithin

-- ===== AC_Levels.lean =====
open CatalyticNC2

namespace CatalyticNC2.AC
open Finset

variable {w W : ℕ}

theorem sumOver_congr {J : Finset (Fin (w + 1))} {s : CutStates w W} {F G : Table w W}
    (h : ∀ t : CutStates w W, (∀ c, c ∉ J → t c = s c) → F t = G t) :
    sumOver J s F = sumOver J s G := by
  unfold sumOver
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with ht
  · exact h t ht
  · rfl

theorem sumOver_reparam (J : Finset (Fin (w + 1))) (s s' : CutStates w W) (F : Table w W) :
    sumOver J s F = sumOver J s' (fun t => F (fun c => if c ∈ J then t c else s c)) := by
  unfold sumOver
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun t c => if c ∈ J then t c else s' c)
    (fun t c => if c ∈ J then t c else s c) ?_ ?_ ?_ ?_ ?_
  · intro t _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro c hc
    simp only [hc, if_false]
  · intro t _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro c hc
    simp only [hc, if_false]
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    funext c
    by_cases hc : c ∈ J
    · simp only [hc, if_true]
    · simp only [hc, if_false]
      exact (ht c hc).symm
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    funext c
    by_cases hc : c ∈ J
    · simp only [hc, if_true]
    · simp only [hc, if_false]
      exact (ht c hc).symm
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    congr 1
    funext c
    by_cases hc : c ∈ J
    · simp only [hc, if_true]
    · simp only [hc, if_false]
      exact ht c hc

theorem sumOver_eq_of (J : Finset (Fin (w + 1))) (s s' : CutStates w W) (F : Table w W)
    (h : ∀ t t' : CutStates w W, (∀ c ∈ J, t c = t' c) → (∀ c, c ∉ J → t c = s c) →
      (∀ c, c ∉ J → t' c = s' c) → F t = F t') :
    sumOver J s F = sumOver J s' F := by
  rw [sumOver_reparam J s s' F]
  refine sumOver_congr fun t ht => ?_
  refine h _ t (fun c hc => by simp only [hc, if_true]) (fun c hc => by simp only [hc, if_false])
    ht

theorem livesOn_trueTable (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2)) (X : Finset (Fin w)) :
    LivesOn (trueTable M X) X := by
  intro s s' h
  unfold trueTable
  refine sumOver_eq_of _ _ _ _ fun t t' hJ ht ht' => ?_
  have key : ∀ c, c ∈ leftCuts X ∪ rightCuts X → t c = t' c := by
    intro c hc
    by_cases hi : c ∈ interiorCuts X
    · exact hJ c hi
    · rw [ht c hi, ht' c hi]
      apply h
      simp only [boundaryCuts, interiorCuts, Finset.mem_union, Finset.mem_inter,
        Finset.mem_sdiff] at hc hi ⊢
      tauto
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [key i.castSucc (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)),
    key i.succ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))]

theorem sumOver_empty (s : CutStates w W) (F : Table w W) : sumOver ∅ s F = F s := by
  unfold sumOver
  rw [Finset.sum_eq_single s]
  · rw [if_pos fun _ _ => rfl]
  · intro t _ ht
    rw [if_neg]
    intro h
    exact ht (funext fun c => h c (Finset.notMem_empty c))
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem singleTable_eq (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2)) (i : Fin w) :
    singleTable M i = trueTable M {i} := by
  funext s
  have h0 : interiorCuts ({i} : Finset (Fin w)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    simp only [interiorCuts, leftCuts, rightCuts, Finset.image_singleton, Finset.mem_inter,
      Finset.mem_singleton] at hc
    exact absurd (hc.1.symm.trans hc.2) (Fin.castSucc_lt_succ (i := i)).ne
  simp only [trueTable, h0, sumOver_empty, singleTable, Finset.prod_singleton]

theorem mod_cases {N a : ℕ} (ha : a < 2 * N) : a % N < N ∧ (a % N = a ∨ a % N + N = a) := by
  have hN : 0 < N := by omega
  refine ⟨Nat.mod_lt _ hN, ?_⟩
  by_cases h : a < N
  · left
    exact Nat.mod_eq_of_lt h
  · right
    obtain ⟨b, rfl⟩ : ∃ b, a = b + N := ⟨a - N, by omega⟩
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem mod_eq' {N a m : ℕ} (hm : m < N) (h : a = m ∨ a = m + N) : a % N = m := by
  rcases h with rfl | rfl
  · exact Nat.mod_eq_of_lt hm
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hm]

theorem mem_childArc (σ : ℕ → Fin w) (N k j : ℕ) (x : Fin w) :
    x ∈ childArc σ N k j ↔ ∃ i, i < k ∧ σ ((j + 1 + i) % N) = x := by
  simp only [childArc, Finset.mem_image, Finset.mem_range]

theorem childArc_mod (σ : ℕ → Fin w) (N k j : ℕ) :
    childArc σ N k (j % N) = childArc σ N k j := by
  have h : ∀ i, (j % N + 1 + i) % N = (j + 1 + i) % N := by
    intro i
    rw [add_assoc, add_assoc, Nat.mod_add_mod]
  simp only [childArc, h]

theorem arc_facts (σ : ℕ → Fin w) (k : ℕ) (X : Finset (Fin w))
    (hσ : Set.BijOn σ (Finset.range (2 * k + 1)) X) (q : ℕ) (hq : q < 2 * k + 1) :
    Disjoint (childArc σ (2 * k + 1) k q) {σ q} ∧
      Disjoint (childArc σ (2 * k + 1) k q ∪ {σ q}) (childArc σ (2 * k + 1) k (q + k)) ∧
      childArc σ (2 * k + 1) k q ∪ {σ q} ∪ childArc σ (2 * k + 1) k (q + k) = X := by
  have hinj : ∀ a b, a < 2 * k + 1 → b < 2 * k + 1 → σ a = σ b → a = b := fun a b ha hb h =>
    hσ.injOn (Finset.mem_coe.2 (Finset.mem_range.2 ha)) (Finset.mem_coe.2 (Finset.mem_range.2 hb)) h
  have hmaps : ∀ a, a < 2 * k + 1 → σ a ∈ X := fun a ha =>
    Finset.mem_coe.1 (hσ.mapsTo (Finset.mem_coe.2 (Finset.mem_range.2 ha)))
  have hsurj : ∀ x ∈ X, ∃ m, m < 2 * k + 1 ∧ σ m = x := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := hσ.surjOn (Finset.mem_coe.2 hx)
    exact ⟨m, Finset.mem_range.1 (Finset.mem_coe.1 hm), rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_singleton_right, mem_childArc]
    rintro ⟨i, hi, h⟩
    obtain ⟨h1, h2⟩ := mod_cases (N := 2 * k + 1) (a := q + 1 + i) (by omega)
    have := hinj _ _ h1 hq h
    omega
  · rw [Finset.disjoint_union_left]
    constructor
    · rw [Finset.disjoint_left]
      intro x hx hx'
      rw [mem_childArc] at hx hx'
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨i', hi', h⟩ := hx'
      obtain ⟨h1, h2⟩ := mod_cases (N := 2 * k + 1) (a := q + 1 + i) (by omega)
      obtain ⟨h1', h2'⟩ := mod_cases (N := 2 * k + 1) (a := q + k + 1 + i') (by omega)
      have := hinj _ _ h1' h1 h
      omega
    · rw [Finset.disjoint_singleton_left, mem_childArc]
      rintro ⟨i, hi, h⟩
      obtain ⟨h1, h2⟩ := mod_cases (N := 2 * k + 1) (a := q + k + 1 + i) (by omega)
      have := hinj _ _ h1 hq h
      omega
  · ext x
    simp only [Finset.mem_union, Finset.mem_singleton, mem_childArc]
    constructor
    · rintro ((⟨i, hi, rfl⟩ | rfl) | ⟨i, hi, rfl⟩)
      · exact hmaps _ (Nat.mod_lt _ (by omega))
      · exact hmaps _ hq
      · exact hmaps _ (Nat.mod_lt _ (by omega))
    · intro hx
      obtain ⟨m, hm, rfl⟩ := hsurj x hx
      by_cases h0 : m = q
      · exact Or.inl (Or.inr (by rw [h0]))
      by_cases h1 : q < m
      · by_cases h2 : m ≤ q + k
        · exact Or.inl (Or.inl ⟨m - q - 1, by omega,
            by rw [mod_eq' hm (Or.inl (by omega))]⟩)
        · exact Or.inr ⟨m - q - k - 1, by omega,
            by rw [mod_eq' hm (Or.inl (by omega))]⟩
      · by_cases h2 : m + (2 * k + 1) ≤ q + k
        · exact Or.inl (Or.inl ⟨m + (2 * k + 1) - q - 1, by omega,
            by rw [mod_eq' hm (Or.inr (by omega))]⟩)
        · exact Or.inr ⟨m + (2 * k + 1) - q - k - 1, by omega,
            by rw [mod_eq' hm (Or.inr (by omega))]⟩

theorem livesOn_glue (A B : Finset (Fin w)) (P Q : Table w W) (hP : LivesOn P A)
    (hQ : LivesOn Q B) : LivesOn (glue A B P Q) (A ∪ B) := by
  intro s s' h
  unfold glue
  refine sumOver_eq_of _ _ _ _ fun t t' hJ ht ht' => ?_
  have key : ∀ c, c ∈ boundaryCuts A ∨ c ∈ boundaryCuts B → t c = t' c := by
    intro c hc
    by_cases hj : c ∈ junctionCuts A B
    · exact hJ c hj
    · rw [ht c hj, ht' c hj]
      apply h
      have hl : leftCuts (A ∪ B) = leftCuts A ∪ leftCuts B := Finset.image_union _ _
      have hr : rightCuts (A ∪ B) = rightCuts A ∪ rightCuts B := Finset.image_union _ _
      simp only [boundaryCuts, junctionCuts, hl, hr, Finset.mem_union, Finset.mem_inter,
        Finset.mem_sdiff] at hc hj ⊢
      tauto
  show P t * Q t = P t' * Q t'
  rw [hP t t' (fun c hc => key c (Or.inl hc)), hQ t t' (fun c hc => key c (Or.inr hc))]

theorem livesOn_add {P Q : Table w W} {X : Finset (Fin w)} (hP : LivesOn P X)
    (hQ : LivesOn Q X) : LivesOn (P + Q) X := by
  intro s s' h
  show P s + Q s = P s' + Q s'
  rw [hP s s' h, hQ s s' h]

theorem livesOn_zero (X : Finset (Fin w)) : LivesOn (0 : Table w W) X := fun _ _ _ => rfl

theorem livesOn_pivotOp (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2)) (X : Finset (Fin w))
    (k : ℕ) (σ : ℕ → Fin w) (hσ : Set.BijOn σ (Finset.range (2 * k + 1)) X)
    (Y : Finset (Fin w) → Table w W) (hY : ∀ B, LivesOn (Y B) B) :
    LivesOn (pivotOp M σ k Y) X := by
  intro s s' h
  unfold pivotOp
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨_, _, hU⟩ := arc_facts σ k X hσ q (Finset.mem_range.1 hq)
  have hs : LivesOn (singleTable M (σ q)) {σ q} := by
    rw [singleTable_eq]
    exact livesOn_trueTable M _
  have hl := livesOn_glue _ _ _ _
    (livesOn_glue _ _ _ _ (hY (childArc σ (2 * k + 1) k q)) hs)
    (hY (childArc σ (2 * k + 1) k (q + k)))
  rw [hU] at hl
  exact hl s s' h

section levels

variable {V : Type*} [AddCommGroup V]

theorem singleTable_aff (Mh : V → Fin w → Matrix (Fin W) (Fin W) (ZMod 2))
    (hMh : ∀ (i : Fin w) (r v : V), Mh v i = Mh 0 i + Mh r i + Mh (r + v) i)
    (i : Fin w) (r v : V) :
    singleTable (Mh v) i =
      singleTable (Mh 0) i + singleTable (Mh r) i + singleTable (Mh (r + v)) i := by
  funext s
  exact congrFun (congrFun (hMh i r v) (s i.castSucc)) (s i.succ)

theorem pivotOp_aff (Mh : V → Fin w → Matrix (Fin W) (Fin W) (ZMod 2))
    (hMh : ∀ (i : Fin w) (r v : V), Mh v i = Mh 0 i + Mh r i + Mh (r + v) i)
    (σ : ℕ → Fin w) (k : ℕ) (Y : Finset (Fin w) → Table w W) (r v : V) :
    pivotOp (Mh v) σ k Y =
      pivotOp (Mh 0) σ k Y + pivotOp (Mh r) σ k Y + pivotOp (Mh (r + v)) σ k Y := by
  have e : ∀ (A B A' B' : Finset (Fin w)) (P Q : Table w W) (x : Fin w),
      glue A B (glue A' B' P (singleTable (Mh v) x)) Q =
        glue A B (glue A' B' P (singleTable (Mh 0) x)) Q +
          glue A B (glue A' B' P (singleTable (Mh r) x)) Q +
          glue A B (glue A' B' P (singleTable (Mh (r + v)) x)) Q := by
    intro A B A' B' P Q x
    rw [singleTable_aff Mh hMh x r v, (glue_bilinear A' B' P P _ _).2,
      (glue_bilinear A' B' P P _ _).2, (glue_bilinear A B _ _ Q Q).1,
      (glue_bilinear A B _ _ Q Q).1]
  funext s
  simp only [pivotOp, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact congrFun (e _ _ _ _ _ _ _) s

variable (Mh : V → Fin w → Matrix (Fin W) (Fin W) (ZMod 2)) (ord : Finset (Fin w) → ℕ → Fin w)

omit [AddCommGroup V] in
theorem levelOp_pos1 {X : Finset (Fin w)} (hX : InLevel 1 X) (Y : Finset (Fin w) → Table w W)
    (v : V) : levelOp Mh ord 1 Y v X = trueTable (Mh v) X := by
  simp only [levelOp, if_pos hX, if_true]

omit [AddCommGroup V] in
theorem levelOp_pos2 {j : ℕ} {X : Finset (Fin w)} (hX : InLevel j X) (hj : j ≠ 1)
    (Y : Finset (Fin w) → Table w W) (v : V) :
    levelOp Mh ord j Y v X = pivotOp (Mh v) (ord X) (2 ^ (j - 1) - 1) Y := by
  simp only [levelOp, if_pos hX, if_neg hj]

omit [AddCommGroup V] in
theorem levelOp_neg {j : ℕ} {X : Finset (Fin w)} (hX : ¬ InLevel j X)
    (Y : Finset (Fin w) → Table w W) (v : V) : levelOp Mh ord j Y v X = 0 := by
  simp only [levelOp, if_neg hX]

omit [AddCommGroup V] in
theorem levelTrue_pos {j : ℕ} {X : Finset (Fin w)} (hX : InLevel j X) (v : V) :
    levelTrue Mh j v X = trueTable (Mh v) X := by
  simp only [levelTrue, if_pos hX]

omit [AddCommGroup V] in
theorem levelTrue_neg {j : ℕ} {X : Finset (Fin w)} (hX : ¬ InLevel j X) (v : V) :
    levelTrue Mh j v X = 0 := by
  simp only [levelTrue, if_neg hX]

omit [AddCommGroup V] in
theorem livesOn_levelTrue (j : ℕ) (v : V) (X : Finset (Fin w)) :
    LivesOn (levelTrue Mh j v X) X := by
  by_cases hX : InLevel j X
  · rw [levelTrue_pos Mh hX]
    exact livesOn_trueTable _ _
  · rw [levelTrue_neg Mh hX]
    exact livesOn_zero X

theorem level_data {ord : Finset (Fin w) → ℕ → Fin w} (hord : IsBalancedSystem ord) (j' : ℕ)
    (X : Finset (Fin w)) (hX : InLevel (j' + 2) X) :
    1 ≤ 2 ^ (j' + 1) - 1 ∧ X.card = 2 * (2 ^ (j' + 1) - 1) + 1 ∧
      Set.BijOn (ord X) (Finset.range (2 * (2 ^ (j' + 1) - 1) + 1)) X ∧
      ∀ q, InLevel (j' + 1)
        (childArc (ord X) (2 * (2 ^ (j' + 1) - 1) + 1) (2 ^ (j' + 1) - 1) q) := by
  obtain ⟨hb, ha⟩ := hord j' X hX
  have hp : 2 ^ (j' + 2) = 2 * 2 ^ (j' + 1) := by
    rw [pow_succ 2 (j' + 1)]
    ring
  have hp1 : 2 ^ 1 ≤ 2 ^ (j' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc : X.card = 2 * (2 ^ (j' + 1) - 1) + 1 := by
    have := hX.1
    omega
  rw [hc] at hb ha
  exact ⟨by omega, hc, hb, ha⟩

omit [AddCommGroup V] in
theorem levelOp_base (Y : Finset (Fin w) → Table w W) (v : V) :
    levelOp Mh ord 1 Y v = levelTrue Mh 1 v := by
  funext X
  by_cases hX : InLevel 1 X
  · rw [levelOp_pos1 Mh ord hX, levelTrue_pos Mh hX]
  · rw [levelOp_neg Mh ord hX, levelTrue_neg Mh hX]

theorem levelOp_aff
    (hMh : ∀ (i : Fin w) (r v : V), Mh v i = Mh 0 i + Mh r i + Mh (r + v) i)
    (j : ℕ) (Y : Finset (Fin w) → Table w W) (r v : V) :
    levelOp Mh ord j Y v =
      levelOp Mh ord j Y 0 + levelOp Mh ord j Y r + levelOp Mh ord j Y (r + v) := by
  funext X
  rw [Pi.add_apply, Pi.add_apply]
  by_cases hX : InLevel j X
  · by_cases hj : j = 1
    · subst hj
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hX.1
      rw [levelOp_pos1 Mh ord hX, levelOp_pos1 Mh ord hX, levelOp_pos1 Mh ord hX,
        levelOp_pos1 Mh ord hX, ← singleTable_eq, ← singleTable_eq, ← singleTable_eq,
        ← singleTable_eq]
      exact singleTable_aff Mh hMh i r v
    · rw [levelOp_pos2 Mh ord hX hj, levelOp_pos2 Mh ord hX hj, levelOp_pos2 Mh ord hX hj,
        levelOp_pos2 Mh ord hX hj]
      exact pivotOp_aff Mh hMh _ _ Y r v
  · rw [levelOp_neg Mh ord hX, levelOp_neg Mh ord hX, levelOp_neg Mh ord hX,
      levelOp_neg Mh ord hX, add_zero, add_zero]

omit [AddCommGroup V] in
theorem levelOp_pivot (hord : IsBalancedSystem ord) (j : ℕ) (hj : 2 ≤ j)
    (Y : Finset (Fin w) → Table w W) (hY : ∀ B, LivesOn (Y B) B) (v : V) :
    levelOp Mh ord j Y v + levelOp Mh ord j (Y + levelTrue Mh (j - 1) v) v =
      levelTrue Mh j v := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
  funext X
  rw [Pi.add_apply]
  by_cases hX : InLevel (j' + 2) X
  · obtain ⟨hk, hcard, hσ, harc⟩ := level_data hord j' X hX
    have e1 : j' + 2 - 1 = j' + 1 := rfl
    rw [levelOp_pos2 Mh ord hX (by omega), levelOp_pos2 Mh ord hX (by omega),
      levelTrue_pos Mh hX, e1]
    have e2 : pivotOp (Mh v) (ord X) (2 ^ (j' + 1) - 1) (Y + levelTrue Mh (j' + 1) v) =
        pivotOp (Mh v) (ord X) (2 ^ (j' + 1) - 1) (fun B => Y B + trueTable (Mh v) B) := by
      funext s
      unfold pivotOp
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Pi.add_apply, levelTrue_pos Mh (harc q),
        levelTrue_pos Mh (harc (q + (2 ^ (j' + 1) - 1)))]
    rw [e2]
    exact (pivot_identity (Mh v) X _ hk hcard (ord X) hσ Y hY).symm
  · rw [levelOp_neg Mh ord hX, levelOp_neg Mh ord hX, levelTrue_neg Mh hX, add_zero]

omit [AddCommGroup V] in
theorem livesOn_levelOp (hord : IsBalancedSystem ord) (j : ℕ) (hj : 1 ≤ j)
    (Y : Finset (Fin w) → Table w W) (hY : ∀ B, LivesOn (Y B) B) (v : V)
    (X : Finset (Fin w)) : LivesOn (levelOp Mh ord j Y v X) X := by
  by_cases hX : InLevel j X
  · by_cases h1 : j = 1
    · subst h1
      rw [levelOp_pos1 Mh ord hX]
      exact livesOn_trueTable _ _
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
      obtain ⟨hk, hcard, hσ, harc⟩ := level_data hord j' X hX
      rw [levelOp_pos2 Mh ord hX h1]
      exact livesOn_pivotOp _ X _ _ hσ Y hY
  · rw [levelOp_neg Mh ord hX]
    exact livesOn_zero X

/-- Projection of a mask onto the masks living on their index sets: evaluate after
resetting every non-boundary cut to the fixed state `c0`. -/
def proj (c0 : Fin W) (Y : Finset (Fin w) → Table w W) : Finset (Fin w) → Table w W :=
  fun B s => Y B (fun c => if c ∈ boundaryCuts B then s c else c0)

theorem proj_lives (c0 : Fin W) (Y : Finset (Fin w) → Table w W) (B : Finset (Fin w)) :
    LivesOn (proj c0 Y B) B := by
  intro s s' h
  have e : (fun c => if c ∈ boundaryCuts B then s c else c0) =
      (fun c => if c ∈ boundaryCuts B then s' c else c0) := by
    funext c
    by_cases hc : c ∈ boundaryCuts B
    · simp only [hc, if_true]
      exact h c hc
    · simp only [hc, if_false]
  show Y B _ = Y B _
  rw [e]

theorem proj_of_lives (c0 : Fin W) (Y : Finset (Fin w) → Table w W)
    (hY : ∀ B, LivesOn (Y B) B) : proj c0 Y = Y := by
  funext B s
  exact hY B _ _ (fun c hc => by simp only [hc, if_true])

theorem proj_add (c0 : Fin W) (Y Y' : Finset (Fin w) → Table w W) :
    proj c0 (Y + Y') = proj c0 Y + proj c0 Y' := rfl

omit [AddCommGroup V] in
theorem runLevels_cons {β : Type*} [AddCommGroup V] [AddCommGroup β] (A : ℕ → β → V → β) (h : V)
    (j : ℕ) (l : List ℕ) (s : SchedState V β) :
    runLevels A h (j :: l) s = runLevels A h l (schedStep A h j s) := rfl

omit [AddCommGroup V] in
theorem runLevels_nil {β : Type*} [AddCommGroup V] [AddCommGroup β] (A : ℕ → β → V → β) (h : V)
    (s : SchedState V β) : runLevels A h [] s = s := rfl

theorem run_eq (hord : IsBalancedSystem ord) (c0 : Fin W) (h : V) :
    ∀ (L : List ℕ), (∀ j ∈ L, 1 ≤ j) →
      ∀ s : SchedState V (Finset (Fin w) → Table w W),
        (∀ (j : ℕ) (B : Finset (Fin w)), LivesOn (s.bank j B) B) →
        runLevels (fun j Y v => levelOp Mh ord j (proj c0 Y) v) h L s =
          runLevels (levelOp Mh ord) h L s := by
  intro L
  induction L with
  | nil =>
    intro _ s _
    exact (runLevels_nil _ _ _).trans (runLevels_nil _ _ _).symm
  | cons j L ih =>
    intro hL s hs
    have hj : 1 ≤ j := hL j List.mem_cons_self
    have e : proj c0 (s.bank (j - 1)) = s.bank (j - 1) := proj_of_lives c0 _ (hs (j - 1))
    have hstep : schedStep (fun j Y v => levelOp Mh ord j (proj c0 Y) v) h j s =
        schedStep (levelOp Mh ord) h j s := by
      simp only [schedStep, e]
    rw [runLevels_cons, runLevels_cons, hstep]
    refine ih (fun i hi => hL i (List.mem_cons_of_mem _ hi)) _ ?_
    intro i B
    have lv : ∀ x : V, LivesOn (levelOp Mh ord j (s.bank (j - 1)) x B) B := fun x =>
      livesOn_levelOp Mh ord hord j hj _ (hs (j - 1)) x B
    by_cases hi : i = j
    · subst hi
      simp only [schedStep, Function.update_self, Pi.add_apply]
      exact livesOn_add (livesOn_add (hs i B) (livesOn_add (lv 0) (lv s.buf))) (lv (s.buf + h))
    · simp only [schedStep, Function.update_of_ne hi]
      exact hs i B

theorem mem_fullSchedule {d j : ℕ} (hj : j ∈ fullSchedule d) : 1 ≤ j := by
  simp only [fullSchedule, passLevels, List.mem_append, List.mem_map, List.mem_range] at hj
  rcases hj with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> omega

end levels

end CatalyticNC2.AC

-- ===== AC_Product.lean =====
open CatalyticNC2

namespace CatalyticNC2.AC
open Finset

/-- A gate number beyond the gate list holds `false` in every round. -/
theorem round_of_length_le (C : Circuit) (x : List Bool) (t g : ℕ) (hg : C.length ≤ g) :
    C.round x t g = false := by
  have h : C[g]? = none := List.getElem?_eq_none hg
  cases t <;> simp [Circuit.round, h]

/-- The bit that the round vector gives to a gate number is the round value. -/
theorem vecBit_roundVec (C : Circuit) (x : List Bool) (t n : ℕ) :
    vecBit (roundVec C x t) n = C.round x t n := by
  unfold vecBit
  split_ifs with hn
  · simp only [roundVec]
    by_cases hr : C.round x t n = true
    · simp [hr]
    · simp [hr]
  · exact (round_of_length_le C x t n (by omega)).symm

/-- Trailing factors equal to `1` do not change an ordered product. -/
theorem prod_map_range_eq {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ)
    (hf : ∀ i, n ≤ i → f i = 1) (w : ℕ) (hw : n ≤ w) :
    ((List.range w).map f).prod = ((List.range n).map f).prod := by
  induction w, hw using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih]
    simp [hf k hk]

theorem ofFn_val_eq {α : Type*} (f : ℕ → α) (w : ℕ) :
    List.ofFn (fun i : Fin w => f i.val) = (List.range w).map f := by
  apply List.ext_getElem <;> simp

/-- Reindexing along an equivalence commutes with ordered products. -/
theorem prod_map_reindex {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (l : List (Matrix α α (ZMod 2))) :
    (l.map (Matrix.reindex e e)).prod = Matrix.reindex e e l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, ih]
    simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem two_pow_le (b : ℕ) : 2 ^ b ≤ 2 ^ (b + 1) - 1 := by
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h2 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
  omega

/-- The ordered product of the matrix word of gate `g` is the reindexed ordered
product of the `2 ^ b` leaf transition matrices. -/
theorem word_prod (C : Circuit) (x : List Bool) (b g : ℕ) (h : Fin C.length → ZMod 2) :
    (List.ofFn (wordMatrix C x b g h)).prod =
      Matrix.reindex (stateEquiv b) (stateEquiv b)
        ((List.range (2 ^ b)).map fun i =>
          slabMatrix (slabOp C x b g) b i (vecBit h (slabGate C b g i))).prod := by
  let f : ℕ → Matrix (Fin (2 ^ b)) (Fin (2 ^ b)) (ZMod 2) := fun n =>
    if n < 2 ^ b then
      Matrix.reindex (stateEquiv b) (stateEquiv b)
        (slabMatrix (slabOp C x b g) b n (vecBit h (slabGate C b g n)))
    else 1
  have e : List.ofFn (wordMatrix C x b g h) = (List.range (2 ^ (b + 1) - 1)).map f :=
    ofFn_val_eq f _
  rw [e, prod_map_range_eq f (2 ^ b) (fun i hi => if_neg (by omega)) _ (two_pow_le b),
    ← prod_map_reindex, List.map_map]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  simp only [f, Function.comp, if_pos hi]

/-- The top-level true table of the word of gate `g`, built from the round-`t`
values and read at the readout states, is the round-`(t + b)` value of `g`. -/
theorem top_entry (C : Circuit) (x : List Bool) (b : ℕ) (hb : 1 ≤ b) (g t : ℕ) :
    trueTable (wordMatrix C x b g (roundVec C x t)) univ (readoutStates b) =
      if C.round x (t + b) g then 1 else 0 := by
  rw [trueTable_univ, word_prod]
  have h0 : readoutStates b 0 = stateEquiv b (fun _ => false) := by
    unfold readoutStates
    rw [if_neg]
    intro h
    have := congrArg Fin.val h
    have h2 := two_pow_le b
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    simp only [Fin.val_zero, Fin.val_last] at this
    omega
  have h1 : readoutStates b (Fin.last _) = stateEquiv b (fun k => decide (k.val = 0)) := by
    unfold readoutStates
    rw [if_pos rfl]
  rw [h0, h1, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply,
    slab_matrix_product (slabOp C x b g)
      (fun i => vecBit (roundVec C x t) (slabGate C b g i)) b hb, slab_unfold]
  simp only [vecBit_roundVec]

end CatalyticNC2.AC

-- ===== AC_Hyps.lean =====
open CatalyticNC2

namespace CatalyticNC2.AC
open Finset

/-- All mask tables of a cell live on their index sets. -/
def CellLives {G b : ℕ} (Y : Cell G b) : Prop :=
  ∀ (g : Fin G) (B : Finset (Fin (2 ^ (b + 1) - 1))), LivesOn (Y.2 g B) B

/-- Projection of a cell onto the cells whose mask tables live on their sets. -/
def projC {G b : ℕ} (c0 : Fin (2 ^ b)) (Y : Cell G b) : Cell G b :=
  (Y.1, fun g => proj c0 (Y.2 g))

theorem projC_lives {G b : ℕ} (c0 : Fin (2 ^ b)) (Y : Cell G b) : CellLives (projC c0 Y) :=
  fun g B => proj_lives c0 (Y.2 g) B

theorem projC_of_lives {G b : ℕ} (c0 : Fin (2 ^ b)) (Y : Cell G b) (hY : CellLives Y) :
    projC c0 Y = Y := by
  refine Prod.ext rfl ?_
  funext g
  exact proj_of_lives c0 (Y.2 g) (hY g)

theorem cellLives_add {G b : ℕ} {Y Y' : Cell G b} (hY : CellLives Y) (hY' : CellLives Y') :
    CellLives (Y + Y') := fun g B => livesOn_add (hY g B) (hY' g B)

theorem add_self_mat {W : ℕ} (A : Matrix (Fin W) (Fin W) (ZMod 2)) : A + A = 0 := by
  ext i j
  exact CharTwo.add_self_eq_zero _

/-- A function of one bit of an `𝔽₂`-vector is three-point affine. -/
theorem bit_aff {M : Type*} [AddCommGroup M] (hM : ∀ a : M, a + a = 0) (F : Bool → M)
    (r v : ZMod 2) :
    F (decide (v = 1)) = F false + F (decide (r = 1)) + F (decide (r + v = 1)) := by
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have e0 : decide ((0 : ZMod 2) = 1) = false := by decide
  have e1 : decide ((1 : ZMod 2) = 1) = true := by decide
  have e2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h2 r with rfl | rfl <;> rcases h2 v with rfl | rfl
  · rw [add_zero, e0, hM, zero_add]
  · rw [zero_add, e0, e1, hM, zero_add]
  · rw [add_zero, e0, e1, add_assoc, hM, add_zero]
  · rw [e2, e0, e1, add_comm (F false), add_assoc, hM, add_zero]

/-- Every matrix of a word depends on the vector of gate bits through one bit, so
it is three-point affine in that vector. -/
theorem wordMatrix_aff (C : Circuit) (x : List Bool) (b g : ℕ) (i : Fin (2 ^ (b + 1) - 1))
    (r v : Fin C.length → ZMod 2) :
    wordMatrix C x b g v i =
      wordMatrix C x b g 0 i + wordMatrix C x b g r i + wordMatrix C x b g (r + v) i := by
  unfold wordMatrix
  split_ifs with hi
  · unfold vecBit
    split_ifs with hg
    · have := bit_aff add_self_mat (fun bit => Matrix.reindex (stateEquiv b) (stateEquiv b)
        (slabMatrix (slabOp C x b g) b i.val bit)) (r ⟨_, hg⟩) (v ⟨_, hg⟩)
      have e0 : decide (((0 : Fin C.length → ZMod 2)) ⟨slabGate C b g i.val, hg⟩ = 1) = false := by
        rw [Pi.zero_apply]
        decide
      rw [e0, Pi.add_apply]
      exact this
    · rw [add_self_mat, zero_add]
  · rw [add_self_mat, zero_add]

/-- The full set of positions belongs to the top level. -/
theorem inLevel_univ (b : ℕ) : InLevel (b + 1) (univ : Finset (Fin (2 ^ (b + 1) - 1))) := by
  refine ⟨by simp, fun _ => (0, 2 ^ (b + 1) - 1), ?_⟩
  ext n
  simp

section ops

variable (C : Circuit) (x : List Bool) (b : ℕ)
  (ord : Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1))

theorem algOp_top (Y v : Cell C.length b) :
    algOp C x b ord (b + 1) Y v =
      (fun g => levelOp (wordMatrix C x b g.val) ord (b + 1) (Y.2 g) v.1 univ (readoutStates b),
        0) := by
  unfold algOp
  rw [if_pos rfl]

theorem algOp_int {j : ℕ} (hj : j ≠ b + 1) (Y v : Cell C.length b) :
    algOp C x b ord j Y v = (0, fun g => levelOp (wordMatrix C x b g.val) ord j (Y.2 g) v.1) := by
  unfold algOp
  rw [if_neg hj]

/-- The values of the slab operator are cells whose masks live. -/
theorem algOp_lives (hord : IsBalancedSystem ord) (j : ℕ) (hj : 1 ≤ j) (Y : Cell C.length b)
    (hY : CellLives Y) (v : Cell C.length b) : CellLives (algOp C x b ord j Y v) := by
  intro g B
  by_cases h : j = b + 1
  · subst h
    rw [algOp_top]
    exact livesOn_zero B
  · rw [algOp_int C x b ord h]
    exact livesOn_levelOp _ ord hord j hj _ (hY g) _ B

/-- The slab operator reading the projected bank. -/
noncomputable def algOpP (c0 : Fin (2 ^ b)) (j : ℕ) (Y v : Cell C.length b) : Cell C.length b :=
  algOp C x b ord j (projC c0 Y) v

/-- The level-`j` true value of a slab: the vector of level-`j` true tables of all
gates below the top level, and the top-level readout entry at the top level. -/
noncomputable def algTrue (j : ℕ) (v : Cell C.length b) : Cell C.length b :=
  if j = b + 1 then
    (fun g => trueTable (wordMatrix C x b g.val v.1) univ (readoutStates b), 0)
  else if j ≤ b then (0, fun g => levelTrue (wordMatrix C x b g.val) j v.1)
  else 0

theorem algTrue_top (v : Cell C.length b) :
    algTrue C x b (b + 1) v =
      (fun g => trueTable (wordMatrix C x b g.val v.1) univ (readoutStates b), 0) := by
  unfold algTrue
  rw [if_pos rfl]

theorem algTrue_int {j : ℕ} (hj : j ≤ b) (v : Cell C.length b) :
    algTrue C x b j v = (0, fun g => levelTrue (wordMatrix C x b g.val) j v.1) := by
  unfold algTrue
  rw [if_neg (by omega), if_pos hj]

theorem algTrue_big {j : ℕ} (hj : b + 1 < j) (v : Cell C.length b) :
    algTrue C x b j v = 0 := by
  unfold algTrue
  rw [if_neg (by omega), if_neg (by omega)]

theorem algTrue_snd {j : ℕ} (hj : b < j) (v : Cell C.length b) :
    (algTrue C x b j v).2 = 0 := by
  by_cases h : j = b + 1
  · subst h
    rw [algTrue_top]
  · rw [algTrue_big C x b (by omega)]
    rfl

theorem algOpP_congr (c0 : Fin (2 ^ b)) (j : ℕ) {Y Y' : Cell C.length b} (h : Y.2 = Y'.2)
    (v : Cell C.length b) : algOpP C x b ord c0 j Y v = algOpP C x b ord c0 j Y' v := by
  unfold algOpP algOp projC
  simp only [h]

theorem add_self_cell (u : Cell C.length b) : u + u = 0 := by
  refine Prod.ext ?_ ?_
  · funext g
    exact CharTwo.add_self_eq_zero _
  · funext g B s
    exact CharTwo.add_self_eq_zero _

theorem algOpP_base (hb : 1 ≤ b) (c0 : Fin (2 ^ b)) (Y v : Cell C.length b) :
    algOpP C x b ord c0 1 Y v = algTrue C x b 1 v := by
  unfold algOpP
  rw [algOp_int C x b ord (by omega), algTrue_int C x b hb]
  refine Prod.ext rfl ?_
  funext g
  exact levelOp_base _ ord _ _

theorem algOpP_aff (c0 : Fin (2 ^ b)) (j : ℕ) (Y r v : Cell C.length b) :
    algOpP C x b ord c0 j Y v =
      algOpP C x b ord c0 j Y 0 + algOpP C x b ord c0 j Y r +
        algOpP C x b ord c0 j Y (r + v) := by
  unfold algOpP
  by_cases h : j = b + 1
  · subst h
    simp only [algOp_top]
    refine Prod.ext ?_ ?_
    · funext g
      exact congrFun (congrFun (levelOp_aff (wordMatrix C x b g.val) ord
        (fun i r v => wordMatrix_aff C x b g.val i r v) (b + 1) ((projC c0 Y).2 g) r.1 v.1)
        univ) (readoutStates b)
    · show (0 : Fin C.length → Finset (Fin (2 ^ (b + 1) - 1)) → Table _ _) = 0 + 0 + 0
      rw [add_zero, add_zero]
  · simp only [algOp_int C x b ord h]
    refine Prod.ext ?_ ?_
    · show (0 : Fin C.length → ZMod 2) = 0 + 0 + 0
      rw [add_zero, add_zero]
    · funext g
      exact levelOp_aff (wordMatrix C x b g.val) ord
        (fun i r v => wordMatrix_aff C x b g.val i r v) j ((projC c0 Y).2 g) r.1 v.1

theorem algOpP_pivot (hord : IsBalancedSystem ord) (c0 : Fin (2 ^ b)) (j : ℕ) (hj : 2 ≤ j)
    (Y v : Cell C.length b) :
    algOpP C x b ord c0 j Y v + algOpP C x b ord c0 j (Y + algTrue C x b (j - 1) v) v =
      algTrue C x b j v := by
  by_cases hbig : b + 1 < j
  · have e : (Y + algTrue C x b (j - 1) v).2 = Y.2 := by
      show Y.2 + (algTrue C x b (j - 1) v).2 = Y.2
      rw [algTrue_snd C x b (by omega), add_zero]
    rw [algOpP_congr C x b ord c0 j e, add_self_cell, algTrue_big C x b hbig]
  · have hT : algTrue C x b (j - 1) v =
        (0, fun g => levelTrue (wordMatrix C x b g.val) (j - 1) v.1) :=
      algTrue_int C x b (by omega) v
    have key : ∀ g : Fin C.length,
        levelOp (wordMatrix C x b g.val) ord j ((projC c0 Y).2 g) v.1 +
          levelOp (wordMatrix C x b g.val) ord j
            ((projC c0 (Y + algTrue C x b (j - 1) v)).2 g) v.1 =
          levelTrue (wordMatrix C x b g.val) j v.1 := by
      intro g
      have e : (projC c0 (Y + algTrue C x b (j - 1) v)).2 g =
          (projC c0 Y).2 g + levelTrue (wordMatrix C x b g.val) (j - 1) v.1 := by
        rw [hT]
        show proj c0 (Y.2 g + levelTrue (wordMatrix C x b g.val) (j - 1) v.1) = _
        rw [proj_add, proj_of_lives c0 (levelTrue (wordMatrix C x b g.val) (j - 1) v.1)
          (fun B => livesOn_levelTrue _ (j - 1) v.1 B)]
        rfl
      rw [e]
      exact levelOp_pivot _ ord hord j hj _ (projC_lives c0 Y g) v.1
    unfold algOpP
    by_cases h : j = b + 1
    · subst h
      simp only [algOp_top, algTrue_top]
      refine Prod.ext ?_ ?_
      · funext g
        have := congrFun (congrFun (key g) univ) (readoutStates b)
        rw [levelTrue_pos _ (inLevel_univ b)] at this
        exact this
      · show (0 : Fin C.length → Finset (Fin (2 ^ (b + 1) - 1)) → Table _ _) + 0 = 0
        rw [add_zero]
    · simp only [algOp_int C x b ord h]
      rw [algTrue_int C x b (j := j) (by omega)]
      refine Prod.ext ?_ ?_
      · show (0 : Fin C.length → ZMod 2) + 0 = 0
        rw [add_zero]
      · funext g
        exact key g

/-- The slab recursion for the projected operators: every slab translator adds
its slab vector into its output buffer and restores all banks. -/
theorem translate_algOpP (hb : 1 ≤ b) (hord : IsBalancedSystem ord) (c0 : Fin (2 ^ b))
    (h0 : Cell C.length b) (ℓ : ℕ) (m : SlabMem (Cell C.length b)) :
    translate (b + 1) (fun _ => algOpP C x b ord c0) h0 ℓ m =
      { buf := Function.update m.buf (ℓ + 1)
          (m.buf (ℓ + 1) + slabVector (b + 1) (fun _ => algTrue C x b) h0 ℓ)
        bank := m.bank
        calls := m.calls + (4 * b) ^ ℓ } := by
  have h := slab_recursion (b + 1) (by omega) (fun _ => algOpP C x b ord c0)
    (fun _ => algTrue C x b) h0
    (fun _ _ Y v => algOpP_base C x b ord hb c0 Y v)
    (fun _ _ j Y r v => algOpP_aff C x b ord c0 j Y r v)
    (fun _ _ j hj Y v => algOpP_pivot C x b ord hord c0 j hj Y v) ℓ m
  have e : 4 * (b + 1) - 4 = 4 * b := by omega
  rw [e] at h
  exact h

end ops

end CatalyticNC2.AC

-- ===== AC_Transport.lean =====
open CatalyticNC2

namespace CatalyticNC2.AC
open Finset

/-- All mask tables in all interior banks of the memory live on their sets. -/
def MemLives {G b : ℕ} (m : SlabMem (Cell G b)) : Prop :=
  ∀ ℓ j : ℕ, CellLives (m.bank ℓ j)

/-- Adding a living cell into a bank keeps all banks living. -/
theorem memLives_addBank {G b : ℕ} (d s j : ℕ) (u : Cell G b) (m : SlabMem (Cell G b))
    (hm : MemLives m) (hu : CellLives u) : MemLives (m.addBank d s j u) := by
  intro ℓ' j'
  unfold SlabMem.addBank
  split_ifs with h
  · exact hm ℓ' j'
  · show CellLives (Function.update m.bank s
      (Function.update (m.bank s) j (m.bank s j + u)) ℓ' j')
    by_cases h1 : ℓ' = s
    · subst h1
      rw [Function.update_self]
      by_cases h2 : j' = j
      · subst h2
        rw [Function.update_self]
        exact cellLives_add (hm _ _) hu
      · rw [Function.update_of_ne h2]
        exact hm _ _
    · rw [Function.update_of_ne h1]
      exact hm _ _

/-- Every level of the full schedule for top level `d` lies in `1, …, d`. -/
theorem mem_fullSchedule' {d j : ℕ} (hj : j ∈ fullSchedule d) : 1 ≤ j ∧ j ≤ d := by
  simp only [fullSchedule, passLevels, List.mem_append, List.mem_map, List.mem_range] at hj
  rcases hj with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> omega

/-- One step of the schedule of slab `ℓ + 1` at level `j`. -/
def slabStep {U : Type*} [AddCommGroup U] (d : ℕ) (A : ℕ → ℕ → U → U → U) (h0 : U) (ℓ : ℕ)
    (m : SlabMem U) (j : ℕ) : SlabMem U :=
  (translate d A h0 ℓ
    (m.addBank d (ℓ + 1) j
      (A (ℓ + 1) j (m.readBank d (ℓ + 1) (j - 1)) 0 +
        A (ℓ + 1) j (m.readBank d (ℓ + 1) (j - 1)) (m.buf (ℓ + 1))))).addBank d (ℓ + 1) j
    (A (ℓ + 1) j (m.readBank d (ℓ + 1) (j - 1))
      ((translate d A h0 ℓ
        (m.addBank d (ℓ + 1) j
          (A (ℓ + 1) j (m.readBank d (ℓ + 1) (j - 1)) 0 +
            A (ℓ + 1) j (m.readBank d (ℓ + 1) (j - 1)) (m.buf (ℓ + 1))))).buf (ℓ + 1)))

theorem translate_succ {U : Type*} [AddCommGroup U] (d : ℕ) (A : ℕ → ℕ → U → U → U) (h0 : U)
    (ℓ : ℕ) (m : SlabMem U) :
    translate d A h0 (ℓ + 1) m = (fullSchedule d).foldl (slabStep d A h0 ℓ) m := rfl

theorem translate_zero {U : Type*} [AddCommGroup U] (d : ℕ) (A : ℕ → ℕ → U → U → U) (h0 : U)
    (m : SlabMem U) :
    translate d A h0 0 m =
      { m with buf := Function.update m.buf 1 (m.buf 1 + h0), calls := m.calls + 1 } := rfl

section transport

variable (C : Circuit) (x : List Bool) (b : ℕ)
  (ord : Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1))

/-- On a memory whose interior banks all live, the algorithm and its projected
version are the same computation. -/
theorem translate_proj_eq (hb : 1 ≤ b) (hord : IsBalancedSystem ord) (c0 : Fin (2 ^ b))
    (h0 : Cell C.length b) :
    ∀ (L : ℕ) (m : SlabMem (Cell C.length b)), MemLives m →
      translate (b + 1) (fun _ => algOp C x b ord) h0 L m =
        translate (b + 1) (fun _ => algOpP C x b ord c0) h0 L m := by
  intro L
  induction L with
  | zero =>
    intro m _
    rw [translate_zero, translate_zero]
  | succ ℓ ih =>
    intro m hm
    rw [translate_succ, translate_succ]
    have key : ∀ (Ls : List ℕ), (∀ j ∈ Ls, 1 ≤ j ∧ j ≤ b + 1) →
        ∀ m : SlabMem (Cell C.length b), MemLives m →
          Ls.foldl (slabStep (b + 1) (fun _ => algOp C x b ord) h0 ℓ) m =
            Ls.foldl (slabStep (b + 1) (fun _ => algOpP C x b ord c0) h0 ℓ) m := by
      intro Ls
      induction Ls with
      | nil =>
        intro _ m _
        rw [List.foldl_nil, List.foldl_nil]
      | cons j Ls ihL =>
        intro hL m hm
        obtain ⟨hj1, hj2⟩ := hL j List.mem_cons_self
        have hY : CellLives (m.readBank (b + 1) (ℓ + 1) (j - 1)) := by
          unfold SlabMem.readBank
          rw [if_neg (by omega)]
          exact hm _ _
        have hA : ∀ u, algOpP C x b ord c0 j (m.readBank (b + 1) (ℓ + 1) (j - 1)) u =
            algOp C x b ord j (m.readBank (b + 1) (ℓ + 1) (j - 1)) u := by
          intro u
          unfold algOpP
          rw [projC_of_lives c0 _ hY]
        have hlv : ∀ u, CellLives (algOp C x b ord j (m.readBank (b + 1) (ℓ + 1) (j - 1)) u) :=
          fun u => algOp_lives C x b ord hord j hj1 _ hY u
        have hm1 : MemLives (m.addBank (b + 1) (ℓ + 1) j
            (algOp C x b ord j (m.readBank (b + 1) (ℓ + 1) (j - 1)) 0 +
              algOp C x b ord j (m.readBank (b + 1) (ℓ + 1) (j - 1)) (m.buf (ℓ + 1)))) :=
          memLives_addBank _ _ _ _ _ hm (cellLives_add (hlv _) (hlv _))
        have hstep : slabStep (b + 1) (fun _ => algOpP C x b ord c0) h0 ℓ m j =
            slabStep (b + 1) (fun _ => algOp C x b ord) h0 ℓ m j := by
          simp only [slabStep, hA]
          rw [ih _ hm1]
        have hm2 : MemLives (slabStep (b + 1) (fun _ => algOp C x b ord) h0 ℓ m j) := by
          unfold slabStep
          refine memLives_addBank _ _ _ _ _ ?_ (hlv _)
          rw [ih _ hm1, translate_algOpP C x b ord hb hord c0]
          intro ℓ' j'
          exact hm1 ℓ' j'
        rw [List.foldl_cons, List.foldl_cons, hstep]
        exact ihL (fun i hi => hL i (List.mem_cons_of_mem _ hi)) _ hm2
    exact key _ (fun j hj => mem_fullSchedule' hj) m hm

end transport

end CatalyticNC2.AC

-- ===== Sol_algorithm_correct.lean =====
open CatalyticNC2

namespace CatalyticNC2.AC
open Finset

/-- The vector of slab `ℓ` is the vector of gate bits after round `ℓ * b`. -/
theorem slabVector_eq (C : Circuit) (x : List Bool) (b : ℕ) (hb : 1 ≤ b) (ℓ : ℕ) :
    slabVector (b + 1) (fun _ => algTrue C x b) (roundVec C x 0, 0) ℓ =
      (roundVec C x (ℓ * b), 0) := by
  induction ℓ with
  | zero => rw [Nat.zero_mul]; rfl
  | succ ℓ ih =>
    show algTrue C x b (b + 1) (slabVector (b + 1) (fun _ => algTrue C x b) (roundVec C x 0, 0) ℓ)
      = _
    rw [ih, algTrue_top]
    refine Prod.ext ?_ rfl
    funext g
    show trueTable (wordMatrix C x b g.val (roundVec C x (ℓ * b))) univ (readoutStates b) =
      roundVec C x ((ℓ + 1) * b) g
    rw [top_entry C x b hb, Nat.succ_mul]
    rfl

/-- For a valid instance, after at least `depthBound` rounds every gate holds its value. -/
theorem roundVec_eq_value (I : Instance) (hI : I.Valid) (t : ℕ) (ht : I.depthBound ≤ t) :
    roundVec I.gates I.input t =
      fun g => if (I.gates.valueWithin I.input I.depthBound g.val).getD false then 1 else 0 := by
  funext g
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hI.2 g.val g.isLt)
  unfold roundVec
  rw [round_eq_of_valueWithin _ _ _ _ _ hv t ht, hv]
  rfl

end CatalyticNC2.AC

open CatalyticNC2.AC in
theorem solution (I : Instance) (hI : I.Valid) (b L : ℕ) (hb : 1 ≤ b)
    (hL : I.depthBound ≤ L * b)
    (ord : Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1))
    (hord : IsBalancedSystem ord)
    (m : SlabMem (Cell I.gates.length b))
    (hm : ∀ (ℓ j : ℕ) (g : Fin I.gates.length) (B : Finset (Fin (2 ^ (b + 1) - 1))),
      LivesOn ((m.bank ℓ j).2 g B) B) :
    translate (b + 1) (fun _ => algOp I.gates I.input b ord)
        (roundVec I.gates I.input 0, 0) L m =
      { buf := Function.update m.buf (L + 1)
          (m.buf (L + 1) +
            ((fun g => if (I.gates.valueWithin I.input I.depthBound g.val).getD false
              then 1 else 0), 0))
        bank := m.bank
        calls := m.calls + (4 * b) ^ L } := by
  rw [translate_proj_eq I.gates I.input b ord hb hord ⟨0, by positivity⟩ _ L m hm,
    translate_algOpP I.gates I.input b ord hb hord, slabVector_eq I.gates I.input b hb,
    roundVec_eq_value I hI _ hL]
