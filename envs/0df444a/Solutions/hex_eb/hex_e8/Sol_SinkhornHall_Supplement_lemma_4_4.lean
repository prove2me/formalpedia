-- Prove2me | solution 1 for SinkhornHall.Supplement.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T19:30:54.267435+00:00
-- url     : https://prove2.me/submissions/82161985-08ff-4c2f-b3f0-954350f1ea1c

import Mathlib
import Definitions.hex_b8.hex_23.Def_SinkhornHall_Supplement_KL
import Definitions.hex_bd.hex_f7.Def_SinkhornHall_Supplement_Extreme

open Finset Filter Topology SinkhornHall SinkhornHall.Supplement

/-! Hayashi–Hirai–Sakabe, *Finding Hall blockers by matrix scaling*, Lemma 4.4.
We obtain the rational levels directly from the convergence hypothesis. -/

private theorem isPrefix_of_lt {n : ℕ} {p : Fin n → ℝ} (σ : Equiv.Perm (Fin n))
    (hσ : Monotone (p ∘ σ)) (X : Finset (Fin n))
    (h : ∀ i ∈ X, ∀ j ∉ X, p i < p j) : ∃ m ≤ n, X = sortPrefix σ m := by
  classical
  let O := univ.filter (fun t => σ t ∉ X)
  by_cases ho : O.Nonempty
  · let a := O.min' ho
    have ha : σ a ∉ X := (mem_filter.mp (O.min'_mem ho)).2
    refine ⟨a.val, a.isLt.le, ?_⟩
    ext i
    change i ∈ X ↔ i ∈ (univ.filter (fun t : Fin n => t.val < a.val)).image σ
    constructor
    · intro hi
      refine mem_image.mpr ⟨σ.symm i, mem_filter.mpr ⟨mem_univ _, ?_⟩, σ.apply_symm_apply i⟩
      change σ.symm i < a
      by_contra! hn
      exact (not_lt_of_ge (by simpa [Function.comp_def] using hσ hn)) (h i hi (σ a) ha)
    · intro hi
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hi
      by_contra hnot
      exact (not_le_of_gt (mem_filter.mp ht).2) (O.min'_le _ (mem_filter.mpr ⟨mem_univ _,hnot⟩))
  · refine ⟨n, le_rfl, ?_⟩
    ext i
    have hi : i ∈ X := by
      by_contra hnot
      exact ho ⟨σ.symm i, mem_filter.mpr ⟨mem_univ _, by simpa using hnot⟩⟩
    simp only [hi, true_iff, sortPrefix, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨σ.symm i, (σ.symm i).isLt, σ.apply_symm_apply _⟩

private theorem gap_of_div_lt {a b c d n : ℕ} (hb : 0 < b) (hd : 0 < d) (hbn : b ≤ n) (hdn : d ≤ n)
    (h : (a : ℝ) / b < (c : ℝ) / d) : (1 : ℝ) / n^2 ≤ c / (d : ℝ) - a / (b : ℝ) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hn : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le hb hbn
  have hprod : a*d < c*b := by exact_mod_cast (div_lt_div_iff₀ hb' hd').mp h
  have hdiff : (a:ℝ)*d + 1 ≤ (c:ℝ)*b := by exact_mod_cast Nat.succ_le_of_lt hprod
  have hbd : (b:ℝ)*d ≤ (n:ℝ)^2 := by
    rw [sq]; exact_mod_cast Nat.mul_le_mul hbn hdn
  calc (1:ℝ)/n^2 ≤ 1 / (b*d : ℝ) := one_div_le_one_div_of_le (mul_pos hb' hd') hbd
       _ ≤ c / (d:ℝ) - a / (b:ℝ) := by field_simp; linarith

/-- Sorting a coordinatewise approximation separates distinct bounded-denominator levels. -/
private theorem sorted_prefix_of_rational_levels {n : ℕ} (q p : Fin n → ℝ)
    (num den : Fin n → ℕ) (hd : ∀ i, 0 < den i) (hb : ∀ i, den i ≤ n)
    (hq : ∀ i, q i = num i / (den i : ℝ))
    (hp : ∀ i, |q i - p i| < 1 / (2 * (n : ℝ)^2))
    (σ : Equiv.Perm (Fin n)) (hσ : Monotone (p ∘ σ)) (X : Finset (Fin n))
    (hX : ∀ i ∈ X, ∀ j ∉ X, q i < q j) : ∃ m ≤ n, X = sortPrefix σ m := by
  apply isPrefix_of_lt σ hσ X
  intro i hi j hj
  have h := hX i hi j hj
  rw [hq i, hq j] at h
  have g := gap_of_div_lt (hd i) (hd j) (hb i) (hb j) h
  rw [← hq i, ← hq j] at g
  have hi' := (abs_lt.mp (hp i)).1
  have hj' := (abs_lt.mp (hp j)).2
  have he : (1:ℝ)/(2 * (n:ℝ)^2) + 1/(2 * (n:ℝ)^2) = 1/(n:ℝ)^2 := by ring
  linarith

private structure SameSupport {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop where
  nn : ∀ i j, 0 ≤ B i j
  pos : ∀ i j, 0 < B i j ↔ 0 < A i j

private theorem SameSupport.rowPos {n} {A B : Matrix (Fin n) (Fin n) ℝ} (g : SameSupport A B)
    (hrow : ∀ i, ∃ j, 0 < A i j) (i) : 0 < ∑ j, B i j := by
  obtain ⟨j,hj⟩ := hrow i
  exact sum_pos' (fun j _ => g.nn i j) ⟨j, mem_univ _, (g.pos i j).mpr hj⟩

private theorem SameSupport.colPos {n} {A B : Matrix (Fin n) (Fin n) ℝ} (g : SameSupport A B)
    (hcol : ∀ j, ∃ i, 0 < A i j) (j) : 0 < ∑ i, B i j := by
  obtain ⟨i,hi⟩ := hcol j
  exact sum_pos' (fun i _ => g.nn i j) ⟨i, mem_univ _, (g.pos i j).mpr hi⟩

private theorem SameSupport.row {n} {A B : Matrix (Fin n) (Fin n) ℝ} (g : SameSupport A B)
    (hrow : ∀ i, ∃ j, 0 < A i j) : SameSupport A (rowNormMat 1 B) := by
  refine ⟨fun i j => mul_nonneg (one_div_nonneg.mpr (g.rowPos hrow i).le) (g.nn i j), ?_⟩
  intro i j
  change 0 < 1 / (∑ j, B i j) * B i j ↔ _
  rw [mul_pos_iff_of_pos_left (one_div_pos.mpr (g.rowPos hrow i)), g.pos]

private theorem SameSupport.col {n} {A B : Matrix (Fin n) (Fin n) ℝ} (g : SameSupport A B)
    (hcol : ∀ j, ∃ i, 0 < A i j) : SameSupport A (colNormMat 1 B) ∧ ∀ j, ∑ i, colNormMat 1 B i j = 1 := by
  refine ⟨⟨fun i j => mul_nonneg (one_div_nonneg.mpr (g.colPos hcol j).le) (g.nn i j), ?_⟩, ?_⟩
  · intro i j
    change 0 < 1 / (∑ i, B i j) * B i j ↔ _
    rw [mul_pos_iff_of_pos_left (one_div_pos.mpr (g.colPos hcol j)), g.pos]
  · intro j
    simp [colNormMat, ← mul_sum, (g.colPos hcol j).ne']

/-- A limiting column assigns its unit mass to cheapest adjacent rows, where a
row's cost is its total limiting mass. -/
private structure AllocCert {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop where
  nn : ∀ i j, 0 ≤ B i j
  edge : ∀ i j, 0 < B i j → 0 < A i j
  col : ∀ j, ∑ i, B i j = 1
  cheapest : ∀ i a j, 0 < A i j → 0 < B a j → (∑ l, B a l) ≤ ∑ l, B i l

private theorem cert_of_limit {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∃ j, 0 < A i j) (hcol : ∀ j, ∃ i, 0 < A i j)
    (hB : Tendsto (sinkhornN A 1 1) atTop (𝓝 B)) : AllocCert A B := by
  classical
  let N := sinkhornN A 1 1
  have good : ∀ k, SameSupport A (N k) ∧ ∀ j, ∑ i, N k i j = 1 := by
    intro k
    induction k with
    | zero => exact (SameSupport.col (B := A) ⟨hA, fun _ _ => Iff.rfl⟩ hcol)
    | succ k ih => exact (ih.1.row hrow).col hcol
  have lim (i j : Fin n) : Tendsto (fun k => N k i j) atTop (𝓝 (B i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hB i) j
  have edge (i j : Fin n) (h : 0 < B i j) : 0 < A i j := by
    obtain ⟨k,hk⟩ := (tendsto_const_nhds.eventually_lt (lim i j) h).exists
    exact ((good k).1.pos i j).mp hk
  refine ⟨fun i j => ge_of_tendsto' (lim i j) (fun k => (good k).1.nn i j), edge, ?_, ?_⟩
  · intro j
    have l := tendsto_finsetSum univ (fun i _ => lim i j)
    simpa only [(good _).2] using (tendsto_nhds_unique l (by simpa only [(good _).2] using (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ)))))
  · intro i a j hij haj
    by_contra! h
    -- If this neighbor had lower mass, its ratio to a positive limiting entry
    -- would eventually increase, hence have positive limit. The update identity
    -- would then force the two row masses to be equal.
    let r (k : ℕ) (b : Fin n) := ∑ l, N k b l
    let x (k : ℕ) := N k i j / N k a j
    have lr (b) : Tendsto (fun k => r k b) atTop (𝓝 (∑ l, B b l)) := tendsto_finsetSum univ (fun l _ => lim b l)
    have lx : Tendsto x atTop (𝓝 (B i j / B a j)) := (lim i j).div (lim a j) haj.ne'
    have xp (k) : 0 < x k := div_pos (((good k).1.pos i j).mpr hij) (((good k).1.pos a j).mpr (edge _ _ haj))
    have rp (k b) : 0 < r k b := (good k).1.rowPos hrow b
    have step (k) : x (k+1) * r k i = x k * r k a := by
      have hd := ((good k).1.row hrow).colPos hcol j
      have hd' := hd.ne'
      have ha := (((good k).1.pos a j).mpr (edge _ _ haj)).ne'
      have hi := (rp k i).ne'; have har := (rp k a).ne'
      change (1 / (∑ t, rowNormMat 1 (N k) t j) * (1 / r k i * N k i j)) /
        (1 / (∑ t, rowNormMat 1 (N k) t j) * (1 / r k a * N k a j)) * r k i = _
      dsimp only [x]
      field_simp [hd', hi, har, ha]
    obtain ⟨k, hk⟩ := eventually_atTop.mp ((lr i).eventually_lt (lr a) h)
    have inc (t) (ht : k ≤ t) : x t ≤ x (t+1) := by
      apply le_of_mul_le_mul_right _ (rp t i)
      rw [step]
      exact mul_le_mul_of_nonneg_left (hk t ht).le (xp t).le
    have lb (t) (ht : k ≤ t) : x k ≤ x t := Nat.le_induction le_rfl (fun s hs hprev => hprev.trans (inc s hs)) t ht
    have lpos : 0 < B i j / B a j := (xp k).trans_le (ge_of_tendsto lx (eventually_atTop.mpr ⟨k,lb⟩))
    have l₁ := ((lx.comp (tendsto_add_atTop_nat 1)).mul (lr i))
    have l₂ := lx.mul (lr a)
    have eq := tendsto_nhds_unique (f := fun k => x k * r k a) (by simpa only [Function.comp_def, step] using l₁) l₂
    exact (mul_lt_mul_of_pos_left h lpos).ne eq

private abbrev mass {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) := ∑ j, B i j

private theorem gamma_mem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (X : Finset (Fin n)) (j) :
    j ∈ Gamma A X ↔ ∃ i ∈ X, 0 < A i j := by classical simp [Gamma]

private theorem cut_zero {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (h : AllocCert A B)
    (X : Finset (Fin n)) (j) (hj : j ∉ Gamma A X) : ∑ i ∈ X, B i j = 0 := by
  apply sum_eq_zero
  intro i hi
  exact le_antisymm (not_lt.mp (fun hp => hj ((gamma_mem A X j).mpr ⟨i,hi,h.edge i j hp⟩))) (h.nn i j)

private theorem cut_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (h : AllocCert A B)
    (X : Finset (Fin n)) : ∑ i ∈ X, mass B i ≤ (Gamma A X).card := by
  classical
  change ∑ i ∈ X, ∑ j, B i j ≤ _
  rw [sum_comm (f := fun i j => B i j)]
  calc _ ≤ ∑ j : Fin n, if j ∈ Gamma A X then (1 : ℝ) else 0 := by
          apply sum_le_sum; intro j _
          split_ifs with hj
          · rw [← h.col j]; exact sum_le_univ_sum_of_nonneg (fun i => h.nn i j)
          · rw [cut_zero h X j hj]
       _ = _ := by simp

/-- All mass of a neighboring column belongs to a downward-closed row set. -/
private theorem cut_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (h : AllocCert A B)
    (X : Finset (Fin n)) (hX : ∀ i ∈ X, ∀ a, mass B a ≤ mass B i → a ∈ X) :
    ∑ i ∈ X, mass B i = (Gamma A X).card := by
  classical
  change ∑ i ∈ X, ∑ j, B i j = _
  rw [sum_comm (f := fun i j => B i j)]
  calc _ = ∑ j : Fin n, if j ∈ Gamma A X then (1 : ℝ) else 0 := by
          apply sum_congr rfl; intro j _
          split_ifs with hj
          · obtain ⟨i,hi,hai⟩ := (gamma_mem A X j).mp hj
            rw [← h.col j]
            apply sum_subset (subset_univ _)
            intro a _ ha
            exact le_antisymm (not_lt.mp (fun hp => ha (hX i hi a (h.cheapest i a j hai hp)))) (h.nn a j)
          · exact cut_zero h X j hj
       _ = _ := by simp

private theorem rational_masses {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (h : AllocCert A B) :
    ∀ i, ∃ a b : ℕ, 0 < b ∧ b ≤ n ∧ mass B i = a / (b : ℝ) := by
  classical
  intro i
  let T := univ.filter (fun j => mass B j ≤ mass B i)
  let U := univ.filter (fun j => mass B j < mass B i)
  have sub : U ⊆ T := by intro j hj; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.le⟩
  have e₁ := cut_eq h T (by intro b hb a ha; exact mem_filter.mpr ⟨mem_univ _, ha.trans (mem_filter.mp hb).2⟩)
  have e₂ := cut_eq h U (by intro b hb a ha; exact mem_filter.mpr ⟨mem_univ _, ha.trans_lt (mem_filter.mp hb).2⟩)
  have gs : Gamma A U ⊆ Gamma A T := by
    intro j hj; obtain ⟨a,ha,hp⟩ := (gamma_mem A U j).mp hj
    exact (gamma_mem A T j).mpr ⟨a,sub ha,hp⟩
  have qeq (j) (hj : j ∈ T \ U) : mass B j = mass B i := by
    obtain ⟨hT,hU⟩ := mem_sdiff.mp hj
    exact le_antisymm (mem_filter.mp hT).2 (not_lt.mp (fun hl => hU (mem_filter.mpr ⟨mem_univ _, hl⟩)))
  have e₃ : ∑ j ∈ T \ U, mass B j = (T \ U).card * mass B i := by
    calc _ = ∑ _j ∈ T \ U, mass B i := sum_congr rfl qeq
         _ = _ := by simp
  have e₄ := sum_sdiff sub (f := mass B)
  have bp : 0 < (T \ U).card := card_pos.mpr ⟨i, by simp [T,U]⟩
  have bn : (T \ U).card ≤ n := by simpa using card_le_card (subset_univ (T \ U))
  refine ⟨(Gamma A T).card - (Gamma A U).card, (T \ U).card, bp, bn, ?_⟩
  rw [Nat.cast_sub (card_le_card gs), eq_div_iff (by exact_mod_cast bp.ne')]
  linarith only [e₁,e₂,e₃,e₄]

private theorem linear_exposes {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {X Y : Finset (Fin n)}
    (h : IsExtremeStable A 1 1 X Y) : ∃ α β : ℝ, ∀ U V : Finset (Fin n), IsStable A U V →
      (U.card ≠ X.card ∨ V.card ≠ Y.card) → α*U.card + β*V.card < α*X.card + β*Y.card := by
  classical
  let S := stablePoints A 1 1
  let z : ℝ × ℝ := (X.card,Y.card)
  have hfin : S.Finite := by
    apply (Set.finite_range (fun P : Finset (Fin n) × Finset (Fin n) => ((P.1.card:ℝ),(P.2.card:ℝ)))).subset
    rintro _ ⟨U,V,_,rfl⟩
    exact ⟨(U,V), by simp⟩
  have hpt : z ∈ (convexHull ℝ S).extremePoints ℝ := by simpa [z,S,convS] using h.2.2
  have hsep : z ∉ convexHull ℝ (S \ {z}) := by
    have hh := ((convex_convexHull ℝ S).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hpt).2
    intro hz; apply hh <| convexHull_mono (t := convexHull ℝ S \ {z}) ?_ hz
    intro y hy; exact ⟨subset_convexHull ℝ S hy.1, hy.2⟩
  obtain ⟨L,t,hlo,hhi⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) ((hfin.sdiff.isCompact_convexHull ℝ).isClosed) hsep
  have splitL (a b : ℝ) : L (a,b) = a * L (1,0) + b * L (0,1) := by
    have e : (a,b) = a • ((1,0) : ℝ × ℝ) + b • ((0,1) : ℝ × ℝ) := by ext <;> simp
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  refine ⟨L (1,0),L (0,1), ?_⟩
  intro U V hs hne
  let w : ℝ × ℝ := (U.card,V.card)
  have hw : w ∈ S := ⟨U,V,hs, by simp [w]⟩
  have hwz : w ≠ z := by
    intro e; have e₁ := congrArg Prod.fst e; have e₂ := congrArg Prod.snd e
    simp only [w,z, Nat.cast_inj] at e₁ e₂
    exact hne.elim (fun hn => hn e₁) (fun hn => hn e₂)
  have hlt := (hlo w (subset_convexHull ℝ _ ⟨hw,hwz⟩)).trans hhi
  change L (_,_) < L (_,_) at hlt
  rw [splitL (U.card:ℝ) (V.card:ℝ), splitL (X.card:ℝ) (Y.card:ℝ)] at hlt
  simpa only [mul_comm] using hlt

private theorem extreme_separated {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (h : AllocCert A B)
    {X Y : Finset (Fin n)} (he : IsExtremeStable A 1 1 X Y) : ∀ i ∈ X, ∀ j ∉ X, mass B i < mass B j := by
  classical
  intro i hi j hj
  obtain ⟨α,β,expose⟩ := linear_exposes he
  have x0 : 0 < X.card := card_pos.mpr ⟨i,hi⟩
  have xn : X.card < n := by
    have : X ⊂ univ := ssubset_univ_iff.mpr (fun e => hj (e ▸ mem_univ j))
    simpa using card_lt_card this
  have y0 : 0 < Y.card := by
    by_contra! hz
    have yz : Y.card = 0 := Nat.eq_zero_of_le_zero hz
    have lo := expose ∅ ∅ (by simp [IsStable]) (Or.inl (by simpa using x0.ne))
    have hi' := expose univ ∅ (by simp [IsStable]) (Or.inl (by simpa using xn.ne'))
    simp [yz] at lo hi'
    have ap : 0 < α := (mul_pos_iff_of_pos_right (by exact_mod_cast x0 : (0:ℝ) < X.card)).mp lo
    exact ((mul_lt_mul_of_pos_left (by exact_mod_cast xn : (X.card:ℝ) < n) ap).asymm hi')
  have bp : 0 < β := by
    have lt := expose X ∅ (by simp [IsStable]) (Or.inr (by simpa using y0.ne))
    simpa [mul_pos_iff_of_pos_right (by exact_mod_cast y0 : (0:ℝ) < Y.card)] using lt
  let d (a : Fin n) := α - β * mass B a
  let T := univ.filter (fun a => 0 < d a)
  let V := (Gamma A T)ᶜ
  have tdef (a) : a ∈ T ↔ 0 < d a := by simp [T]
  have st : IsStable A T V := by
    intro a ha b hb hab
    exact (mem_compl.mp hb) ((gamma_mem A T b).mpr ⟨a,ha,hab⟩)
  have cap (U : Finset (Fin n)) : ((Gamma A U).card:ℝ) + ((Gamma A U)ᶜ.card:ℝ) = n := by
    exact_mod_cast (by simp : (Gamma A U).card + (Gamma A U)ᶜ.card = n)
  have ysub : Y ⊆ (Gamma A X)ᶜ := by
    intro b hb; apply mem_compl.mpr
    intro hg; obtain ⟨a,ha,hab⟩ := (gamma_mem A X b).mp hg
    exact he.1 a ha b hb hab
  have cm : (∑ a ∈ X, mass B a) + Y.card ≤ n := by
    have le' : (Y.card:ℝ) ≤ (Gamma A X)ᶜ.card := by exact_mod_cast card_le_card ysub
    linarith only [cut_le h X, cap X, le']
  have eqm : (∑ a ∈ T, mass B a) + V.card = n := by
    rw [cut_eq h T ?_]; exact cap T
    intro a ha b hb
    apply (tdef b).mpr
    dsimp only [d] at *
    have := (tdef a).mp ha
    exact lt_of_lt_of_le this (sub_le_sub_left (mul_le_mul_of_nonneg_left hb bp.le) α)
  have splitd (U : Finset (Fin n)) : ∑ a ∈ U, d a = α * U.card - β * (∑ a ∈ U, mass B a) := by
    simp [d, sum_sub_distrib, ← mul_sum, mul_comm α]
  have point (a) : (if a ∈ X then d a else 0) ≤ (if a ∈ T then d a else 0) := by
    by_cases ht : a ∈ T
    · have := (tdef a).mp ht; by_cases hx : a ∈ X <;> simp [ht,hx,this.le]
    · have := not_lt.mp (fun hd => ht ((tdef a).mpr hd)); by_cases hx : a ∈ X <;> simp [ht,hx,this]
  have sm : ∑ a ∈ X, d a ≤ ∑ a ∈ T, d a := by simpa using sum_le_sum (s := univ) (fun a _ => point a)
  have sX : α*X.card + β*Y.card ≤ β*n + ∑ a ∈ X, d a := by
    rw [splitd]; linarith only [mul_le_mul_of_nonneg_left cm bp.le]
  have sT : α*T.card + β*V.card = β*n + ∑ a ∈ T, d a := by
    rw [splitd]; linarith only [congrArg (β * ·) eqm]
  have win : α*X.card + β*Y.card ≤ α*T.card + β*V.card := by linarith
  have cards : T.card = X.card ∧ V.card = Y.card := by
    by_contra! hn
    exact (expose T V st (by tauto)).not_ge win
  have eqS : ∑ a ∈ X, d a = ∑ a ∈ T, d a := by rw [cards.1, cards.2] at sT; linarith
  -- The strict threshold T attains the objective bound. Exposure forces equal
  -- cardinalities, and attaining the sum forces every positive summand into X.
  have eqP (a) : (if a ∈ X then d a else 0) = (if a ∈ T then d a else 0) :=
    ((sum_eq_sum_iff_of_le (s := univ) (fun a _ => point a)).mp (by simpa using eqS)) a (mem_univ _)
  have TX : T ⊆ X := by
    intro a ht; by_contra hx
    exact ((tdef a).mp ht).ne (by simpa [hx,ht] using eqP a)
  have eqTX : T = X := eq_of_subset_of_card_le TX cards.1.ge
  have pi := (tdef i).mp (eqTX ▸ hi)
  have pj : d j ≤ 0 := le_of_not_gt (fun hd => hj (eqTX ▸ (tdef j).mpr hd))
  by_contra! hji
  exact (not_lt_of_ge pj) (pi.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hji bp.le) α))

theorem solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∃ j, 0 < A i j) (hcol : ∀ j, ∃ i, 0 < A i j)
    (Nstar : Matrix (Fin n) (Fin n) ℝ) (hN : Tendsto (sinkhornN A 1 1) atTop (𝓝 Nstar))
    (p : Fin n → ℝ) (hp : ∀ i, |(∑ j, Nstar i j) - p i| < 1 / (2 * (n : ℝ) ^ 2))
    (σ : Equiv.Perm (Fin n)) (hσ : Monotone (p ∘ σ)) (ch : ExtremeChain A 1 1) :
    ∀ k : Fin (ch.θ + 1), ∃ m ≤ n, ch.X k = sortPrefix σ m := by
  classical
  have h := cert_of_limit A Nstar hA hrow hcol hN
  choose a b hpos hle hmass using rational_masses h
  intro k
  exact sorted_prefix_of_rational_levels (mass Nstar) p a b hpos hle hmass hp σ hσ (ch.X k) (extreme_separated h (ch.extreme k))
