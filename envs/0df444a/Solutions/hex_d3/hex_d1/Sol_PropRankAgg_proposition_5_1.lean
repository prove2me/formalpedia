-- Prove2me | solution 1 for PropRankAgg.proposition_5_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:40:40.942498+00:00
-- url     : https://prove2.me/submissions/4d37c8ef-3d8b-4628-9629-a29b011573af

import Mathlib
import Definitions.hex_61.hex_d6.Def_PropRankAgg_SPJR
import Definitions.hex_a5.hex_4e.Def_PropRankAgg_PSB

open ManipPotential PropRankAgg Finset

noncomputable section

private abbrev C := Fin 32
private abbrev Vote := Ranking 32

-- Candidates are numbered in the proposed output order. Each base-32 digit is a position.
private def position (code : ℕ) (i : C) : C :=
  ⟨code / 32 ^ i.val % 32, Nat.mod_lt _ (by decide)⟩

private def vote (code : ℕ) (h : ∀ i j : C, position code i = position code j → i = j) : Vote :=
  Equiv.ofBijective (position code) (Finite.injective_iff_bijective.mp (fun i j => h i j))

private def p1 : Vote := vote 1177250403014141554676260903237464755828352418820 (by decide +kernel)
private def p2 : Vote := vote 1177250403014141554676260903237464755828349241444 (by decide +kernel)
private def p3 : Vote := vote 331396448424209844759800859566440296719709075328 (by decide +kernel)

private lemma ne12 : p1 ≠ p2 := fun h => (by decide +kernel : p1 1 ≠ p2 1) (DFunLike.congr_fun h 1)
private lemma ne13 : p1 ≠ p3 := fun h => (by decide +kernel : p1 0 ≠ p3 0) (DFunLike.congr_fun h 0)
private lemma ne23 : p2 ≠ p3 := fun h => (by decide +kernel : p2 0 ≠ p3 0) (DFunLike.congr_fun h 0)

private noncomputable def mix (u v w : ℝ) (p : Vote) : ℝ :=
  (if p = p1 then u else 0) + (if p = p2 then v else 0) + (if p = p3 then w else 0)

private noncomputable def R := mix (459/992) (451/992) (82/992)
private noncomputable def S := mix (459/992) (451/992) 0

private lemma normalized : IsProfile R := by
  constructor
  · intro p
    unfold R mix
    split_ifs <;> norm_num
  · norm_num [R, mix, sum_add_distrib]

-- The first five steps have separate denominators. From step 5 on, the first two
-- voters always pay in a fixed ratio; we record the cumulative charges to each side.
private def a₅ : ℕ := 1836183380101180788011975764334364195521103673929143621611273392899032292101405269219070549667773519976589518022896608605
private def b₅ : ℕ := 1834078922136624963687324279086508418659038074564881947311060079115621758745110906413660029955111018235645495045925854761
private def c₅ : ℕ := 439223185160829283441526571206453504570590613489008426924677323747539473400362578772763691673984690571317408156269182370
private def d₅ : ℕ := 11707935861534572749688964714037966150286986786276450130618264375390864741444099015400268579193359626163967012037298136
private def paidAB (k : ℕ) : ℕ := 304620746891953204371636832196520006099328116570329075117935844668132395367465131966464 / 512 ^ k % 512
private def paidC (k : ℕ) : ℕ := 3786138557417866701185348340863886915170474165445297438720 / 64 ^ k % 64

private def a : ℕ → ℕ
  | 0 => 459
  | 1 => 5838021
  | 2 => 600766344020241
  | 3 => 4683277621102673553057302498685
  | 4 => 159312404110200302438164539156356464703921400675602827151242515
  | k => a₅ * (a₅ + b₅ - paidAB k * d₅)

private def b : ℕ → ℕ
  | 0 => 451
  | 1 => 5736269
  | 2 => 594961122675689
  | 3 => 4663994381871669119109983530921
  | 4 => 159129815453034822264114434858757170686028394007625336330649223
  | k => b₅ * (a₅ + b₅ - paidAB k * d₅)

private def c : ℕ → ℕ
  | 0 => 82
  | 1 => 1032790
  | 2 => 113840373540190
  | 3 => 954530072955023541097329002410
  | 4 => 35086300426638273476062924270440351215713857553396997725682870
  | k => (c₅ - paidC k * d₅) * (a₅ + b₅)

private def d : ℕ → ℕ
  | 0 => 2
  | 1 => 27112
  | 2 => 3010500782152
  | 3 => 25373896738742281313459642936
  | 4 => 935260634893844968725772217686650758216041408033399897374536
  | _ => d₅ * (a₅ + b₅)

private def X (k : ℕ) : Finset C := univ.filter (fun i => k ≤ i.val)

private def score (k : ℕ) (i : C) : ℕ :=
  a k * candUtil p1 i (X k) + b k * candUtil p2 i (X k) + c k * candUtil p3 i (X k)

private def stepEq (k : ℕ) (i : C) (t : ℕ → ℕ) (p : Vote) : Prop :=
  t (k+1) * (d k * score k i) =
    t k * (score k i - (31-k) * candUtil p i (X k) * d k) * d (k+1)

private instance (k : ℕ) (i : C) (t : ℕ → ℕ) (p : Vote) : Decidable (stepEq k i t p) := by
  unfold stepEq
  infer_instance

set_option maxHeartbeats 4000000 in
private lemma certificate : ∀ i : C, 0 < d i.val ∧
    (i.val < 31 → 0 < score i.val i ∧ stepEq i.val i a p1 ∧ stepEq i.val i b p2 ∧ stepEq i.val i c p3) ∧
    ∀ j : C, i < j → score i.val j < score i.val i := by
  decide +kernel

private noncomputable def book (k : ℕ) :=
  mix (a k / (d k : ℝ)) (b k / (d k : ℝ)) (c k / (d k : ℝ))

private lemma score_eq (k : ℕ) (i : C) :
    borda (book k) i (X k) = (score k i : ℝ) / d k := by
  simp only [borda, book, mix, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq',
    mem_univ, if_true, score, Nat.cast_add, Nat.cast_mul]
  ring

private lemma charge (k : ℕ) (hk : k < 31) (i : C) (p : Vote) (t : ℕ → ℕ)
    (hs : 0 < score k i) (he : stepEq k i t p) :
    (t k : ℝ) / d k - min (((32 : ℝ) - (k + 1 : ℝ)) * candUtil p i (X k) *
      ((t k : ℝ) / d k) / borda (book k) i (X k)) ((t k : ℝ) / d k) =
    (t (k+1) : ℝ) / d (k+1) := by
  have hd : (0 : ℝ) < d k := by exact_mod_cast (certificate ⟨k, by omega⟩).1
  have hd' : (0 : ℝ) < d (k+1) := by exact_mod_cast (certificate ⟨k+1, by omega⟩).1
  have hs' : (0 : ℝ) < score k i := by exact_mod_cast hs
  rw [score_eq]
  have pay : ((32 : ℝ) - (k + 1 : ℝ)) * candUtil p i (X k) * ((t k : ℝ) / d k) /
      ((score k i : ℝ) / d k) = ((31-k : ℕ) : ℝ) * candUtil p i (X k) * t k / score k i := by
    rw [Nat.cast_sub hk.le, Nat.cast_ofNat]
    field_simp
    ring
  rw [pay]
  unfold stepEq at he
  by_cases h : (31-k) * candUtil p i (X k) * d k ≤ score k i
  · have le : ((31-k : ℕ) : ℝ) * candUtil p i (X k) * d k ≤ score k i := by exact_mod_cast h
    rw [min_eq_left]
    · have he' := congrArg (fun n : ℕ => (n : ℝ)) he
      push_cast [Nat.cast_sub h] at he'
      field_simp
      linarith
    · field_simp
      nlinarith only [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α := ℝ) (t k))]
  · have le : (score k i : ℝ) ≤ ((31-k : ℕ) : ℝ) * candUtil p i (X k) * d k := by
      exact_mod_cast (le_of_not_ge h)
    have hz : t (k+1) = 0 := by
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), mul_zero, zero_mul] at he
      exact (mul_eq_zero.mp he).resolve_right (Nat.mul_pos (certificate ⟨k, by omega⟩).1 hs).ne'
    rw [min_eq_right, sub_self, hz, Nat.cast_zero, zero_div]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α := ℝ) (t k))]

private lemma book_zero : psbBudget R (Equiv.refl _) 0 = book 0 := by
  funext p
  simp only [psbBudget, R, mix, book, a, b, c, d, show (32 : ℕ).choose 2 = 496 by decide]
  split_ifs <;> norm_num

private lemma book_step (o : Vote) (k : ℕ) (hk : k < 31) (hx : laterCands o k = X k)
    (ho : o.symm ⟨k, by omega⟩ = ⟨k, by omega⟩) (hb : psbBudget R o k = book k) :
    psbBudget R o (k+1) = book (k+1) := by
  let i : C := ⟨k, by omega⟩
  obtain ⟨hs,ea,eb,ec⟩ := (certificate i).2.1 hk
  have ha := charge k hk i p1 a hs ea
  have hb' := charge k hk i p2 b hs eb
  have hc := charge k hk i p3 c hs ec
  funext p
  rw [psbBudget]
  simp only [dif_pos (show k < 32 by omega), ho, hx, hb, Nat.cast_ofNat]
  by_cases h1 : p = p1
  · subst p
    simpa [book, mix, ne12, ne13] using ha
  by_cases h2 : p = p2
  · subst p
    simpa [book, mix, ne12.symm, ne23] using hb'
  by_cases h3 : p = p3
  · subst p
    simpa [book, mix, ne13.symm, ne23.symm] using hc
  simp [book, mix, h1, h2, h3]

private lemma strictBest (i j : C) (h : i < j) :
    borda (book i.val) j (X i.val) < borda (book i.val) i (X i.val) := by
  rw [score_eq, score_eq]
  apply div_lt_div_of_pos_right
  · exact_mod_cast (certificate i).2.2 j h
  · exact_mod_cast (certificate i).1

private def identityVote : Vote := Equiv.refl _

private lemma feasible : IsPSBOutput R identityVote := by
  have hb (k : ℕ) (hk : k < 32) : psbBudget R identityVote k = book k := by
    induction k with
    | zero => exact book_zero
    | succ k ih => exact book_step identityVote k (by omega) rfl rfl (ih (by omega))
  intro k hk y hy
  rw [hb k hk]
  change borda _ y (X k) ≤ borda _ (⟨k,hk⟩ : C) (X k)
  have hy' : k ≤ y.val := (mem_filter.mp hy).2
  rcases hy'.eq_or_lt with e|e
  · rw [show y = ⟨k,hk⟩ from Fin.ext e.symm]
  exact (strictBest ⟨k,hk⟩ y e).le

private lemma unique (o : Vote) (ho : IsPSBOutput R o) : o = identityVote := by
  have win (k : ℕ) (hk : k < 32) (hx : laterCands o k = X k) (hb : psbBudget R o k = book k) :
      o.symm ⟨k,hk⟩ = ⟨k,hk⟩ := by
    let i : C := ⟨k,hk⟩
    have hi : i ∈ laterCands o k := by rw [hx]; exact mem_filter.mpr ⟨mem_univ _,le_rfl⟩
    have hj : o.symm i ∈ laterCands o k := mem_filter.mpr ⟨mem_univ _, by simp [i]⟩
    have hw := ho k hk i hi
    rw [hx] at hj hw
    rw [hb] at hw
    have he : i ≤ o.symm i := (mem_filter.mp hj).2
    exact (he.eq_or_lt.resolve_right (fun h => (strictBest i _ h).not_ge hw)).symm
  have state (k : ℕ) (hk : k < 32) : laterCands o k = X k ∧ psbBudget R o k = book k := by
    induction k with
    | zero => exact ⟨by simp [laterCands, X], book_zero⟩
    | succ k ih =>
      obtain ⟨hx,hb⟩ := ih (by omega)
      have hw := win k (by omega) hx hb
      refine ⟨?_, book_step o k (by omega) hx hw hb⟩
      ext y
      have hiff : k ≤ (o y).val ↔ k ≤ y.val := by
        simpa [laterCands,X] using Finset.ext_iff.mp hx y
      have hiff' : (o y).val = k ↔ y.val = k := by
        have e : o y = (⟨k, by omega⟩ : C) ↔ y = (⟨k, by omega⟩ : C) := by
          rw [← o.eq_symm_apply, hw]
        simpa only [Fin.ext_iff] using e
      simp only [laterCands, X, mem_filter, mem_univ, true_and]
      omega
  apply Equiv.ext
  intro i
  obtain ⟨hx,hb⟩ := state i.val i.isLt
  exact o.eq_symm_apply.mp (win i.val i.isLt hx hb).symm

set_option maxHeartbeats 4000000 in
private lemma count_union :
    (univ.filter (fun xy : C × C => xy.1 < xy.2 ∧
      (p1 xy.1 < p1 xy.2 ∨ p2 xy.1 < p2 xy.2))).card = 454 := by
  decide +kernel

private lemma violation : ¬SPJR R identityVote := by
  intro h
  have hs : IsSubprofile R S := by
    intro p
    unfold S R mix
    split_ifs <;> norm_num
  have hsize : size S * ((32 : ℕ).choose 2 : ℝ) = 455 := by
    norm_num [size, S, mix, sum_add_distrib, show (32 : ℕ).choose 2 = 496 by decide]
  have sub : pairSet identityVote ∩ (univ.filter fun p => 0 < S p).biUnion pairSet ⊆
      univ.filter (fun xy : C × C => xy.1 < xy.2 ∧ (p1 xy.1 < p1 xy.2 ∨ p2 xy.1 < p2 xy.2)) := by
    intro xy hxy
    obtain ⟨hi,hp⟩ := mem_inter.mp hxy
    obtain ⟨p,hp,hxy⟩ := mem_biUnion.mp hp
    refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2, ?_⟩
    have hpos := (mem_filter.mp hp).2
    by_cases h1 : p = p1
    · subst p; exact Or.inl (mem_filter.mp hxy).2
    by_cases h2 : p = p2
    · subst p; exact Or.inr (mem_filter.mp hxy).2
    simp [S, mix, h1, h2] at hpos
  have hle := card_le_card sub
  rw [count_union] at hle
  have hf := h S hs
  rw [hsize] at hf
  have hcontra := hf.trans (Int.ofNat_le.mpr hle)
  norm_num at hcontra

theorem solution :
    ∃ (m : ℕ) (R : Ranking m → ℝ), IsProfile R ∧ (∃ o, IsPSBOutput R o) ∧
      ∀ o : Ranking m, IsPSBOutput R o → ¬ SPJR R o := by
  refine ⟨32, R, normalized, ⟨identityVote, feasible⟩, ?_⟩
  intro o ho
  rw [unique o ho]
  exact violation

end
