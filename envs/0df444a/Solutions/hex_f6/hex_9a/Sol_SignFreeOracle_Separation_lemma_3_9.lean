-- Prove2me | solution 1 for SignFreeOracle.Separation.lemma_3_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:00:14.640126+00:00
-- url     : https://prove2.me/submissions/332c4165-38c7-420c-b74d-49c93c780cc0

import Definitions.hex_f2.hex_29.Def_SignFreeOracle_Separation_Family
import Definitions.hex_94.hex_2d.Def_SignFreeOracle_Separation_MA

set_option autoImplicit false

namespace YESLib
open SignFreeOracle.Separation Matrix

/-- incidence count (with multiplicity) of `v` in an edge list -/
def cnt (E : List (ℕ × ℕ)) (v : ℕ) : ℕ := E.countP (fun e => decide (e.1 = v ∨ e.2 = v))

theorem cnt_nil (v : ℕ) : cnt [] v = 0 := rfl

theorem cnt_cons (e : ℕ × ℕ) (E : List (ℕ × ℕ)) (v : ℕ) :
    cnt (e :: E) v = cnt E v + (if e.1 = v ∨ e.2 = v then 1 else 0) := by
  unfold cnt; rw [List.countP_cons]; simp

theorem cnt_append (E F : List (ℕ × ℕ)) (v : ℕ) : cnt (E ++ F) v = cnt E v + cnt F v := by
  unfold cnt; rw [List.countP_append]

theorem cnt_shift_lt (o : ℕ) (E : List (ℕ × ℕ)) (v : ℕ) (h : v < o) :
    cnt (E.map fun e => (o + e.1, o + e.2)) v = 0 := by
  unfold cnt
  rw [List.countP_eq_zero]
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨e, -, rfl⟩ := ha
  simp only [decide_eq_true_eq, not_or]
  omega

theorem cnt_shift_ge (o : ℕ) (E : List (ℕ × ℕ)) (v : ℕ) (h : o ≤ v) :
    cnt (E.map fun e => (o + e.1, o + e.2)) v = cnt E (v - o) := by
  unfold cnt
  rw [List.countP_map]
  apply List.countP_congr
  intro e _
  simp only [Function.comp_apply, decide_eq_true_eq]
  omega

structure Good (b : ℕ) (T : TreeShape) : Prop where
  size_pos : 1 ≤ T.size
  out : ∀ v, T.size ≤ v → cnt T.edges v = 0
  root : cnt T.edges 0 + 1 ≤ b
  other : ∀ v, v ≠ 0 → cnt T.edges v ≤ b

theorem place_good (b : ℕ) (hb : 1 ≤ b) : ∀ (ts : List TreeShape) (o : ℕ), 1 ≤ o →
    (∀ t ∈ ts, Good b t) →
    cnt (placeChildren o ts).1 0 = ts.length ∧
    (∀ v, v ≠ 0 → cnt (placeChildren o ts).1 v ≤ b) ∧
    (∀ v, v ≠ 0 → v < o → cnt (placeChildren o ts).1 v = 0) ∧
    (∀ v, o + (ts.map TreeShape.size).sum ≤ v → cnt (placeChildren o ts).1 v = 0) := by
  intro ts
  induction ts with
  | nil =>
    intro o _ _
    simp [placeChildren, cnt_nil]
  | cons t ts ih =>
    intro o ho hg
    have ht := hg t (by simp)
    obtain ⟨i1, i2, i3, i4⟩ := ih (o + t.size) (by omega) (fun t' h' => hg t' (by simp [h']))
    have hP : ∀ v, cnt (placeChildren o (t :: ts)).1 v =
        cnt (placeChildren (o + t.size) ts).1 v + cnt (t.edges.map fun e => (o + e.1, o + e.2)) v +
          (if 0 = v ∨ o = v then 1 else 0) := by
      intro v
      simp only [placeChildren, List.cons_append, cnt_cons, cnt_append]
      ring
    have hs := ht.size_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hP, i1, cnt_shift_lt _ _ _ (by omega)]
      simp
    · intro v hv
      rw [hP]
      by_cases hvo : v < o
      · rw [cnt_shift_lt _ _ _ hvo, i3 v hv (by omega)]
        have hne : ¬ (0 = v ∨ o = v) := by omega
        rw [if_neg hne]; omega
      · rw [cnt_shift_ge _ _ _ (by omega)]
        by_cases hv2 : v < o + t.size
        · rw [i3 v hv hv2]
          by_cases hvo' : v = o
          · subst hvo'
            have := ht.root
            rw [if_pos (Or.inr rfl), Nat.sub_self]; omega
          · have hne : ¬ (0 = v ∨ o = v) := by omega
            have := ht.other (v - o) (by omega)
            rw [if_neg hne]; omega
        · rw [ht.out (v - o) (by omega)]
          have hne : ¬ (0 = v ∨ o = v) := by omega
          have := i2 v hv
          rw [if_neg hne]; omega
    · intro v hv hvo
      rw [hP, cnt_shift_lt _ _ _ hvo, i3 v hv (by omega)]
      have : ¬ (0 = v ∨ o = v) := by omega
      simp [this]
    · intro v hv
      simp only [List.map_cons, List.sum_cons] at hv
      rw [hP, cnt_shift_ge _ _ _ (by omega), ht.out (v - o) (by omega), i4 v (by omega)]
      have : ¬ (0 = v ∨ o = v) := by omega
      simp [this]

theorem treeNode_good (b : ℕ) (hb : 1 ≤ b) (m : Bool) (cs : List TreeShape)
    (hcs : ∀ t ∈ cs, Good b t) (hlen : cs.length + 1 ≤ b) : Good b (treeNode m cs) := by
  obtain ⟨i1, i2, -, i4⟩ := place_good b hb cs 1 le_rfl hcs
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [treeNode]
  · intro v hv
    exact i4 v hv
  · show cnt (placeChildren 1 cs).1 0 + 1 ≤ b
    rw [i1]; exact hlen
  · intro v hv
    exact i2 v hv

theorem pd_good (b : ℕ) (hb : 1 ≤ b) (br : ℕ) (att : List TreeShape)
    (hatt : ∀ t ∈ att, Good b t) (hlen : br + att.length + 1 ≤ b) :
    ∀ d, Good b (perfectDecorated br att d) := by
  intro d
  induction d with
  | zero =>
    simp only [perfectDecorated]
    exact treeNode_good b hb true [] (by simp) (by simpa using hb)
  | succ d ih =>
    simp only [perfectDecorated]
    apply treeNode_good b hb false
    · intro t ht
      rcases List.mem_append.1 ht with h | h
      · rw [List.eq_of_mem_replicate h]; exact ih
      · exact hatt t h
    · simpa using hlen

theorem length_flatMap_rep {α β : Type} (s : ℕ) (f : α → β) :
    ∀ l : List α, (l.flatMap fun t => List.replicate s (f t)).length = s * l.length := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]; ring

theorem sum_flatMap_rep (s : ℕ) (f : TreeShape → TreeShape) (hf : ∀ t, (f t).size = t.size) :
    ∀ l : List TreeShape, ((l.flatMap fun t => List.replicate s (f t)).map TreeShape.size).sum =
      s * (l.map TreeShape.size).sum := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih, hf]; ring

theorem treeList_succ (n k : ℕ) : treeList n (k + 1) = treeList n k ++
    [perfectDecorated (SignFreeOracle.Separation.degree n (k + 1) - 1)
      ((treeList n k).flatMap fun t => List.replicate (Nat.sqrt n) {t with marked := []})
      (depth n (k + 1))] := by
  rw [treeList]

theorem treeList_length (n : ℕ) : ∀ k, (treeList n k).length = k := by
  intro k
  induction k with
  | zero => simp [treeList]
  | succ k ih => rw [treeList_succ]; simp [ih]

theorem treeList_good (n : ℕ) (hn : Nat.sqrt n * Nat.sqrt n = n) :
    ∀ k, k + 1 ≤ Nat.sqrt n → ∀ t ∈ treeList n k, Good (2 * n - Nat.sqrt n) t := by
  intro k
  induction k with
  | zero => intro _ t ht; simp [treeList] at ht
  | succ k ih =>
    intro hk t ht
    rw [treeList_succ] at ht
    rcases List.mem_append.1 ht with h | h
    · exact ih (by omega) t h
    · rw [List.mem_singleton] at h
      subst h
      set s := Nat.sqrt n
      have h2 : (k + 2) * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
      have h3 : (k + 2) * s = k * s + 2 * s := by ring
      have h4 : (k + 1) * s = k * s + s := by ring
      have hs1 : 1 ≤ s := by
        rcases Nat.eq_zero_or_pos s with h0 | h0
        · omega
        · exact h0
      apply pd_good _ (by omega)
      · intro t ht
        rcases List.mem_flatMap.1 ht with ⟨t', ht', ht2⟩
        rw [List.eq_of_mem_replicate ht2]
        have g := ih (by omega) t' ht'
        exact ⟨g.1, g.2, g.3, g.4⟩
      · rw [length_flatMap_rep, treeList_length]
        unfold SignFreeOracle.Separation.degree
        rw [h4, Nat.mul_comm s k]
        omega

theorem rayleigh {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (x : V → ℝ) : x ⬝ᵥ (A *ᵥ x) ≤ (⨆ i, hA.eigenvalues i) * (x ⬝ᵥ x) := by
  have hA' : A = (hA.eigenvectorUnitary : Matrix V V ℝ) * Matrix.diagonal hA.eigenvalues *
      (star hA.eigenvectorUnitary : Matrix V V ℝ) := by
    conv_lhs => rw [hA.spectral_theorem]
    simp
  have hUU : (hA.eigenvectorUnitary : Matrix V V ℝ) * (star hA.eigenvectorUnitary : Matrix V V ℝ) = 1 :=
    Unitary.coe_mul_star_self _
  have hst : (star hA.eigenvectorUnitary : Matrix V V ℝ) = (hA.eigenvectorUnitary : Matrix V V ℝ)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  generalize (hA.eigenvectorUnitary : Matrix V V ℝ) = U at hA' hUU hst
  have hle : ∀ i, hA.eigenvalues i ≤ ⨆ j, hA.eigenvalues j := fun i =>
    le_ciSup (Set.finite_range _).bddAbove i
  generalize (⨆ j, hA.eigenvalues j) = lam at hle ⊢
  generalize hA.eigenvalues = d at hA' hle
  subst hA'
  have h1 : x ⬝ᵥ ((U * diagonal d * star U) *ᵥ x) = (Uᵀ *ᵥ x) ⬝ᵥ (Matrix.diagonal d *ᵥ (Uᵀ *ᵥ x)) := by
    rw [hst, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose]
  have h2 : (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) = x ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, ← hst, hUU,
      Matrix.one_mulVec]
  rw [h1, ← h2]
  generalize Uᵀ *ᵥ x = y
  simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [mul_self_nonneg (y i), hle i]

theorem perron_ge {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ perron G * (x ⬝ᵥ x) := by
  unfold perron SpecExtremalConj.specRad
  convert rayleigh _ (G.isHermitian_adjMatrix ℝ) x

theorem size_pd (br : ℕ) (att : List TreeShape) : ∀ d,
    (perfectDecorated br att d).size ≤ (1 + (att.map TreeShape.size).sum) * (br + 1) ^ d := by
  intro d
  induction d with
  | zero => simp [perfectDecorated, treeNode]
  | succ d ih =>
    have hs : (perfectDecorated br att (d + 1)).size =
        1 + br * (perfectDecorated br att d).size + (att.map TreeShape.size).sum := by
      simp only [perfectDecorated, treeNode, List.map_append, List.sum_append, List.map_replicate,
        List.sum_replicate, smul_eq_mul]
      ring
    rw [hs]
    set A := (att.map TreeShape.size).sum
    set X := (perfectDecorated br att d).size
    have hY : 1 + A ≤ (1 + A) * (br + 1) ^ d := Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < br + 1) _)
    have h1 : br * X ≤ br * ((1 + A) * (br + 1) ^ d) := Nat.mul_le_mul_left br ih
    rw [pow_succ]
    nlinarith

theorem Z_bound (n : ℕ) (hn : Nat.sqrt n * Nat.sqrt n = n) (hs : 1 ≤ Nat.sqrt n) (D : ℕ)
    (hD : ∀ k, 1 ≤ k → k ≤ Nat.sqrt n → depth n k ≤ D) :
    ∀ k, k ≤ Nat.sqrt n →
      1 + Nat.sqrt n * ((treeList n k).map TreeShape.size).sum ≤ (2 * n) ^ (k * (D + 1)) := by
  intro k
  induction k with
  | zero => intro _; simp [treeList]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    set s := Nat.sqrt n with hsdef
    rw [treeList_succ]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    set Z := ((treeList n k).map TreeShape.size).sum
    set T := perfectDecorated (SignFreeOracle.Separation.degree n (k + 1) - 1)
      ((treeList n k).flatMap fun t => List.replicate s {t with marked := []}) (depth n (k + 1))
    have hT := size_pd (SignFreeOracle.Separation.degree n (k + 1) - 1)
      ((treeList n k).flatMap fun t => List.replicate s {t with marked := []}) (depth n (k + 1))
    rw [sum_flatMap_rep s (fun t => {t with marked := []}) (fun t => rfl)] at hT
    have hn1 : 1 ≤ n := by have := Nat.le_mul_self s; omega
    have hbr : SignFreeOracle.Separation.degree n (k + 1) - 1 + 1 ≤ 2 * n := by
      unfold SignFreeOracle.Separation.degree; omega
    set P := (2 * n) ^ D
    have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
    have hpow : (SignFreeOracle.Separation.degree n (k + 1) - 1 + 1) ^ depth n (k + 1) ≤ P :=
      (Nat.pow_le_pow_left hbr _).trans (Nat.pow_le_pow_right (by omega) (hD (k + 1) (by omega) hk))
    set X := 1 + s * Z
    have hT' : T.size ≤ X * P := hT.trans (Nat.mul_le_mul_left _ hpow)
    have h1 : s * T.size ≤ s * (X * P) := Nat.mul_le_mul_left s hT'
    have h2 : X ≤ X * P := Nat.le_mul_of_pos_right _ hP1
    have hs2 : s + 1 ≤ 2 * n := by have := Nat.le_mul_self s; omega
    have h3 : (s + 1) * (X * P) ≤ 2 * n * (X * P) := Nat.mul_le_mul_right _ hs2
    set Q := (2 * n) ^ (k * (D + 1))
    have h4 : 2 * n * (X * P) ≤ 2 * n * (Q * P) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ih')
    have hQ : (2 * n) ^ ((k + 1) * (D + 1)) = 2 * n * (Q * P) := by
      rw [show (k + 1) * (D + 1) = k * (D + 1) + D + 1 by ring, pow_succ, pow_add]; ring
    rw [hQ]
    have : 1 + s * (Z + T.size) = X + s * T.size := by ring
    rw [this]
    nlinarith

theorem forestSize_eq (n : ℕ) :
    forestSize n = Nat.sqrt n * ((treeList n (Nat.sqrt n - 1)).map TreeShape.size).sum := by
  unfold forestSize baseForest
  exact sum_flatMap_rep (Nat.sqrt n) (fun t => t) (fun t => rfl) _

theorem depth_mono (n k : ℕ) (hk : k ≤ Nat.sqrt n) : depth n k ≤ depth n (Nat.sqrt n) := by
  unfold depth
  apply Nat.floor_le_floor
  have hL : 0 ≤ logN n := by
    unfold logN
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
  have hk' : (k : ℝ) ≤ Nat.sqrt n := by exact_mod_cast hk
  have := Real.sqrt_nonneg (n : ℝ)
  gcongr

theorem one_add_forest (n : ℕ) (hn : Nat.sqrt n * Nat.sqrt n = n) (hs : 1 ≤ Nat.sqrt n) :
    1 + forestSize n ≤ (2 * n) ^ (Nat.sqrt n * (depth n (Nat.sqrt n) + 1)) := by
  rw [forestSize_eq]
  refine (Z_bound n hn hs _ (fun k _ hk => depth_mono n k hk) _ (Nat.sub_le _ _)).trans ?_
  have hn1 : 1 ≤ n := by have := Nat.le_mul_self (Nat.sqrt n); omega
  exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))


theorem real_bound (n NB : ℕ) (hA : Admissible n)
    (hNB : (NB : ℝ) ≤ (2 : ℝ) ^ (2 * (n : ℝ) ^ 3 * (logN n) ^ 2)) :
    NB * (1 + forestSize n) ≤ 2 ^ bits n := by
  obtain ⟨hn1, hn, hdep, hbits⟩ := hA
  have hs2 : 2 ≤ Nat.sqrt n := by
    by_contra h
    have : Nat.sqrt n = 0 ∨ Nat.sqrt n = 1 := by omega
    rcases this with h0 | h0 <;> rw [h0] at hn <;> omega
  have hF := one_add_forest n hn (by omega)
  have hnR : (n : ℝ) = (Nat.sqrt n : ℝ) * Nat.sqrt n := by exact_mod_cast hn.symm
  have hsq : Real.sqrt n = Nat.sqrt n := by rw [hnR]; exact Real.sqrt_mul_self (by positivity)
  have hDR : (depth n (Nat.sqrt n) : ℝ) = (Nat.sqrt n : ℝ) * 10 * n * Real.sqrt n * logN n :=
    hdep (Nat.sqrt n) (by omega) le_rfl
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL1 : 1 ≤ logN n := by
    unfold logN
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn0, Real.rpow_one]
    exact_mod_cast (by omega : 2 ≤ n)
  have h2n : ((2 * n : ℕ) : ℝ) = (2 : ℝ) ^ (1 + logN n) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    unfold logN
    rw [Real.rpow_logb (by norm_num) (by norm_num) hn0]; push_cast; ring
  have hFR : ((1 + forestSize n : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((1 + logN n) * ((Nat.sqrt n * (depth n (Nat.sqrt n) + 1) : ℕ) : ℝ)) := by
    have := (Nat.cast_le (α := ℝ)).2 hF
    rw [Nat.cast_pow, h2n, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
    exact this
  have hexp : 2 * (n : ℝ) ^ 3 * (logN n) ^ 2 +
      (1 + logN n) * ((Nat.sqrt n * (depth n (Nat.sqrt n) + 1) : ℕ) : ℝ) ≤
      15 * (n : ℝ) ^ 3 * (logN n) ^ 2 := by
    have heR : ((Nat.sqrt n * (depth n (Nat.sqrt n) + 1) : ℕ) : ℝ) =
        (Nat.sqrt n : ℝ) * ((depth n (Nat.sqrt n) : ℝ) + 1) := by push_cast; ring
    rw [heR, hDR, hsq, hnR]
    have ht : (2 : ℝ) ≤ Nat.sqrt n := by exact_mod_cast hs2
    generalize (Nat.sqrt n : ℝ) = t at ht ⊢
    generalize logN n = L at hL1 ⊢
    have hLa : 1 + L ≤ 2 * L := by linarith
    have hLb : 1 + L ≤ 2 * L ^ 2 := by nlinarith
    have e1 : (1 + L) * (10 * t ^ 5 * L) ≤ (2 * L) * (10 * t ^ 5 * L) :=
      mul_le_mul_of_nonneg_right hLa (mul_nonneg (by positivity) (by linarith))
    have e2 : (1 + L) * t ≤ (2 * L ^ 2) * t := mul_le_mul_of_nonneg_right hLb (by linarith)
    have h4 : (2 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht 4
    have h16 : 16 * t ≤ t ^ 5 := by
      have : t ^ 5 = t ^ 4 * t := by ring
      rw [this]; nlinarith
    have h5 : t ^ 5 * 6 ≤ t ^ 5 * (13 * t - 20) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e3 : 20 * t ^ 5 + 2 * t ≤ 13 * t ^ 6 := by nlinarith
    have e4 : (20 * t ^ 5 + 2 * t) * L ^ 2 ≤ 13 * t ^ 6 * L ^ 2 :=
      mul_le_mul_of_nonneg_right e3 (sq_nonneg L)
    nlinarith
  have key : (NB : ℝ) * ((1 + forestSize n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (bits n) := by
    calc _ ≤ (2 : ℝ) ^ (2 * (n : ℝ) ^ 3 * (logN n) ^ 2) *
          (2 : ℝ) ^ ((1 + logN n) * ((Nat.sqrt n * (depth n (Nat.sqrt n) + 1) : ℕ) : ℝ)) :=
          mul_le_mul hNB hFR (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (2 * (n : ℝ) ^ 3 * (logN n) ^ 2 +
          (1 + logN n) * ((Nat.sqrt n * (depth n (Nat.sqrt n) + 1) : ℕ) : ℝ)) :=
          (Real.rpow_add (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (15 * (n : ℝ) ^ 3 * (logN n) ^ 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (2 : ℝ) ^ (bits n) := by rw [← hbits, Real.rpow_natCast]
  exact_mod_cast key

theorem perron_lower (n NB : ℕ) (B : SimpleGraph (Fin NB))
    (hB : ∀ v, Nat.card {u : Fin NB // B.Adj v u} = n) (hM : NB ≤ 2 ^ bits n) (hNB : 1 ≤ NB) :
    (n : ℝ) ≤ perron (yesGraph n NB B) := by
  classical
  set G := yesGraph n NB B
  set e : Fin NB ↪ Fin (2 ^ bits n) := Fin.castLEEmb hM
  set x : Fin (2 ^ bits n) → ℝ := fun u => if u.val < NB then 1 else 0
  have hx0 : ∀ u, 0 ≤ x u := fun u => by simp only [x]; split_ifs <;> norm_num
  have hA0 : ∀ u v, 0 ≤ G.adjMatrix ℝ u v := fun u v => by
    rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have hxe : ∀ a, x (e a) = 1 := fun a => by simp [x, e, a.isLt]
  have hxx : x ⬝ᵥ x = NB := by
    have hfil : Finset.univ.filter (fun u : Fin (2 ^ bits n) => u.val < NB) = Finset.univ.map e := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hu; exact ⟨⟨u.val, hu⟩, Fin.ext (by simp [e])⟩
      · rintro ⟨a, rfl⟩; simp [e, a.isLt]
    have : x ⬝ᵥ x = ∑ u : Fin (2 ^ bits n), (if u.val < NB then (1 : ℝ) else 0) := by
      unfold dotProduct; apply Finset.sum_congr rfl; intro u _; simp only [x]; split_ifs <;> norm_num
    rw [this, Finset.sum_boole, hfil, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hquad : (NB : ℝ) * n ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
    have hT0 : ∀ u v, 0 ≤ x u * (G.adjMatrix ℝ u v * x v) := fun u v =>
      mul_nonneg (hx0 u) (mul_nonneg (hA0 u v) (hx0 v))
    have h1 : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = ∑ u, ∑ v, x u * (G.adjMatrix ℝ u v * x v) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [h1]
    calc (NB : ℝ) * n = ∑ a : Fin NB, ∑ b : Fin NB, (if B.Adj a b then (1 : ℝ) else 0) := by
          simp only [Finset.sum_boole]
          have : ∀ a : Fin NB, ((Finset.univ.filter (fun b => B.Adj a b)).card : ℝ) = n := by
            intro a
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hB a]
          simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ a : Fin NB, ∑ b : Fin NB, x (e a) * (G.adjMatrix ℝ (e a) (e b) * x (e b)) := by
          apply Finset.sum_le_sum; intro a _
          apply Finset.sum_le_sum; intro b _
          rw [hxe, hxe, one_mul, mul_one, SimpleGraph.adjMatrix_apply]
          split_ifs with h1 h2 <;> try norm_num
          apply h2
          refine ⟨fun h => B.loopless.irrefl a ?_, Or.inl ⟨by simp [e], by simp [e], ?_⟩⟩
          · have : a = b := by
              apply Fin.ext; have := congrArg Fin.val h; simpa [e] using this
            rw [this] at h1 ⊢; exact h1
          · convert h1 using 2
            all_goals rfl
      _ = ∑ u ∈ Finset.univ.map e, ∑ v ∈ Finset.univ.map e, x u * (G.adjMatrix ℝ u v * x v) := by
          rw [Finset.sum_map]; apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_map]
      _ ≤ ∑ u ∈ Finset.univ.map e, ∑ v, x u * (G.adjMatrix ℝ u v * x v) := by
          apply Finset.sum_le_sum; intro u _
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hT0 u v)
      _ ≤ ∑ u, ∑ v, x u * (G.adjMatrix ℝ u v * x v) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun u _ _ => Finset.sum_nonneg (fun v _ => hT0 u v))
  have hp := perron_ge G x
  rw [hxx] at hp
  have hNBpos : (0 : ℝ) < NB := by exact_mod_cast hNB
  have : (n : ℝ) * NB ≤ perron G * NB := by linarith
  exact le_of_mul_le_mul_right this hNBpos

end YESLib

open SignFreeOracle.Separation in
theorem solution : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Admissible n →
    ∀ (NB : ℕ) (B : SimpleGraph (Fin NB)), BaseConditions n NB B →
      nonisolatedSize n NB ≤ 2 ^ bits n ∧ (n : ℝ) ≤ perron (yesGraph n NB B) := by
  refine ⟨0, fun n _ hA NB B hB => ?_⟩
  have hsize : nonisolatedSize n NB ≤ 2 ^ bits n := YESLib.real_bound n NB hA hB.2.2.2.1
  refine ⟨hsize, ?_⟩
  have hNBM : NB ≤ 2 ^ bits n := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hsize
  have hNB1 : 1 ≤ NB := by
    have h1 := hB.2.2.1
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 3 * (logN n) ^ 2) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    exact_mod_cast h2.trans h1
  exact YESLib.perron_lower n NB B hB.2.1 hNBM hNB1
