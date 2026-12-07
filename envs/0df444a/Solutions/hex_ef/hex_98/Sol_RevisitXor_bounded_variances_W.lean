-- Prove2me | solution 1 for RevisitXor.bounded_variances_W
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T07:15:32.685469+00:00
-- url     : https://prove2.me/submissions/4f5af73a-0345-470d-885f-c892430bca04

import Mathlib
import Definitions.hex_e8.hex_06.Def_RevisitXor_Wi

set_option autoImplicit false

open RevisitXor

namespace RevisitXorBV

variable {m : ℕ}

/-- Sequences of `M / 2` edges. -/
abbrev ESeq (m : ℕ) : Type := Fin (2 ^ m / 2) → Sym2 (Cube m)

/-! ### Averages over finite sets -/

lemma avg_mono {β : Type*} (s : Finset β) {g₁ g₂ : β → ℝ} (h : ∀ x ∈ s, g₁ x ≤ g₂ x) :
    avg s g₁ ≤ avg s g₂ := by
  unfold avg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

lemma avg_mul_left {β : Type*} (s : Finset β) (c : ℝ) (g : β → ℝ) :
    avg s (fun x => c * g x) = c * avg s g := by
  unfold avg
  rw [← Finset.mul_sum]
  ring

lemma avg_nonneg {β : Type*} (s : Finset β) {g : β → ℝ} (h : ∀ x ∈ s, 0 ≤ g x) :
    0 ≤ avg s g := by
  unfold avg
  exact mul_nonneg (by positivity) (Finset.sum_nonneg h)

/-- The average over a disjoint union of sets of the same size is the average of the averages. -/
lemma avg_biUnion {β ι : Type*} [DecidableEq β] (P : Finset ι) (fib : ι → Finset β) (N : ℕ)
    (hdisj : (P : Set ι).PairwiseDisjoint fib) (hcard : ∀ e ∈ P, (fib e).card = N)
    (g : β → ℝ) : avg (P.biUnion fib) g = avg P (fun e => avg (fib e) g) := by
  unfold avg
  rw [Finset.sum_biUnion hdisj, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard,
    Finset.sum_const, smul_eq_mul]
  have h2 : ∑ e ∈ P, ((fib e).card : ℝ)⁻¹ * ∑ x ∈ fib e, g x =
      (N : ℝ)⁻¹ * ∑ e ∈ P, ∑ x ∈ fib e, g x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he => by rw [hcard e he]
  rw [h2]
  push_cast
  rw [mul_inv]
  ring

/-- `E[exp(λ(X - E X))] ≤ 1 + λ² var X` when `|λ(X - E X)| ≤ 1`. -/
lemma avg_exp_le {ι : Type*} (P : Finset ι) (hP : P.Nonempty) (X : ι → ℝ) (lam : ℝ)
    (hbd : ∀ e ∈ P, |lam * (X e - avg P X)| ≤ 1) :
    avg P (fun e => Real.exp (lam * (X e - avg P X))) ≤
      1 + lam ^ 2 * avg P (fun e => (X e - avg P X) ^ 2) := by
  have hn : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = avg P X := ⟨_, rfl⟩
  have hsumX : ∑ e ∈ P, X e = P.card * μ := by
    rw [hμ]; unfold avg; field_simp
  rw [← hμ] at hbd ⊢
  have hpt : ∀ e ∈ P, Real.exp (lam * (X e - μ)) ≤
      1 + lam * (X e - μ) + lam ^ 2 * (X e - μ) ^ 2 := by
    intro e he
    have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hbd e he))).2
    have h2 : (lam * (X e - μ)) ^ 2 = lam ^ 2 * (X e - μ) ^ 2 := by ring
    linarith
  unfold avg
  rw [inv_mul_le_iff₀ hn]
  calc ∑ e ∈ P, Real.exp (lam * (X e - μ))
      ≤ ∑ e ∈ P, (1 + lam * (X e - μ) + lam ^ 2 * (X e - μ) ^ 2) := Finset.sum_le_sum hpt
    _ = P.card + lam * (∑ e ∈ P, X e - P.card * μ) + lam ^ 2 * ∑ e ∈ P, (X e - μ) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Finset.mul_sum, Finset.sum_sub_distrib]
    _ = P.card * (1 + lam ^ 2 * ((P.card : ℝ)⁻¹ * ∑ e ∈ P, (X e - μ) ^ 2)) := by
        rw [hsumX]; field_simp; ring

/-- Markov's inequality for the exponential moment. -/
lemma markov {β : Type*} (S : Finset β) (F : β → ℝ) (lam t : ℝ) (hl : 0 ≤ lam) :
    ((S.filter fun x => avg S F + t ≤ F x).card : ℝ) / S.card ≤
      Real.exp (-(lam * t)) * avg S (fun x => Real.exp (lam * (F x - avg S F))) := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = avg S F := ⟨_, rfl⟩
  rw [← hμ]
  have h1 : ((S.filter fun x => μ + t ≤ F x).card : ℝ) ≤
      ∑ x ∈ S, Real.exp (lam * (F x - μ - t)) := by
    calc ((S.filter fun x => μ + t ≤ F x).card : ℝ)
        = ∑ x ∈ S.filter (fun x => μ + t ≤ F x), (1 : ℝ) := by simp
      _ ≤ ∑ x ∈ S.filter (fun x => μ + t ≤ F x), Real.exp (lam * (F x - μ - t)) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx' := (Finset.mem_filter.mp hx).2
          exact Real.one_le_exp (mul_nonneg hl (by linarith))
      _ ≤ ∑ x ∈ S, Real.exp (lam * (F x - μ - t)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => (Real.exp_pos _).le)
  have h2 : ∑ x ∈ S, Real.exp (lam * (F x - μ - t)) =
      Real.exp (-(lam * t)) * ∑ x ∈ S, Real.exp (lam * (F x - μ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  rw [div_eq_mul_inv]
  calc ((S.filter fun x => μ + t ≤ F x).card : ℝ) * (S.card : ℝ)⁻¹
      ≤ (∑ x ∈ S, Real.exp (lam * (F x - μ - t))) * (S.card : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Real.exp (-(lam * t)) * avg S (fun x => Real.exp (lam * (F x - μ))) := by
        rw [h2]; unfold avg; ring

lemma sum_Icc_succ_bot (v : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, v i = v a + ∑ i ∈ Finset.Icc (a + 1) b, v i := by
  have h : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h, Finset.sum_insert (by simp)]

/-! ### Valid edge sequences, prefixes and completions -/

lemma mem_validSeqs {xs : ESeq m} : xs ∈ validSeqs m ↔ IsEdgeSeq xs := by
  simp [validSeqs]

lemma mem_remaining {ys : ESeq m} {i : ℕ} {v : Cube m} :
    v ∈ remaining ys i ↔ ∀ j : Fin (2 ^ m / 2), j.val + 1 < i → v ∉ ys j := by
  simp [remaining]

lemma mem_pairsIn {R : Finset (Cube m)} {e : Sym2 (Cube m)} :
    e ∈ pairsIn R ↔ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ R := by
  simp [pairsIn]

lemma mem_completions {ys xs : ESeq m} {i : ℕ} {e : Sym2 (Cube m)} :
    xs ∈ completions ys i e ↔ xs ∈ validSeqs m ∧
      (∀ j : Fin (2 ^ m / 2), j.val + 1 < i → xs j = ys j) ∧
        ∀ j : Fin (2 ^ m / 2), j.val + 1 = i → xs j = e := by
  simp [completions]

/-- The valid sequences that agree with `ys` on the first `k` edges. -/
noncomputable def cyl (ys : ESeq m) (k : ℕ) : Finset (ESeq m) := by
  classical
  exact (validSeqs m).filter fun xs => ∀ j : Fin (2 ^ m / 2), j.val < k → xs j = ys j

lemma mem_cyl {ys xs : ESeq m} {k : ℕ} :
    xs ∈ cyl ys k ↔ xs ∈ validSeqs m ∧ ∀ j : Fin (2 ^ m / 2), j.val < k → xs j = ys j := by
  simp [cyl]

lemma cyl_zero (ys : ESeq m) : cyl ys 0 = validSeqs m := by
  ext xs
  simp [mem_cyl]

lemma cyl_top {ys : ESeq m} (hys : ys ∈ validSeqs m) : cyl ys (2 ^ m / 2) = {ys} := by
  ext xs
  rw [mem_cyl, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    funext j
    exact h j j.isLt
  · rintro rfl
    exact ⟨hys, fun _ _ => rfl⟩

/-- The completions of a prefix by the edge `e` are the sequences agreeing with any one of them
on one more edge. -/
lemma completions_eq_cyl {ys xs : ESeq m} {k : ℕ} {e : Sym2 (Cube m)}
    (hxs : xs ∈ completions ys (k + 1) e) : completions ys (k + 1) e = cyl xs (k + 1) := by
  obtain ⟨-, h1, h2⟩ := mem_completions.mp hxs
  ext zs
  rw [mem_completions, mem_cyl]
  constructor
  · rintro ⟨hz, g1, g2⟩
    refine ⟨hz, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · rw [g1 j (by omega), h1 j (by omega)]
    · rw [g2 j (by omega), h2 j (by omega)]
  · rintro ⟨hz, g⟩
    refine ⟨hz, fun j hj => ?_, fun j hj => ?_⟩
    · rw [g j (by omega), h1 j hj]
    · rw [g j (by omega), h2 j hj]

lemma self_mem_pairs {ys : ESeq m} (hys : ys ∈ validSeqs m) {k : ℕ} (hk : k < 2 ^ m / 2) :
    ys ⟨k, hk⟩ ∈ pairsIn (remaining ys (k + 1)) := by
  obtain ⟨h1, h2⟩ := mem_validSeqs.mp hys
  refine mem_pairsIn.mpr ⟨h1 _, fun v hv => mem_remaining.mpr fun j hj hvj => ?_⟩
  exact h2 ⟨k, hk⟩ j (fun h => by subst h; simp at hj) v hv hvj

lemma self_mem_completions {ys : ESeq m} (hys : ys ∈ validSeqs m) {k : ℕ}
    (hk : k < 2 ^ m / 2) : ys ∈ completions ys (k + 1) (ys ⟨k, hk⟩) := by
  refine mem_completions.mpr ⟨hys, fun _ _ => rfl, fun j hj => ?_⟩
  rw [show j = ⟨k, hk⟩ from Fin.ext (Nat.add_right_cancel hj)]

lemma completions_disjoint {ys : ESeq m} {k : ℕ} (hk : k < 2 ^ m / 2) :
    ((pairsIn (remaining ys (k + 1)) : Finset (Sym2 (Cube m))) :
      Set (Sym2 (Cube m))).PairwiseDisjoint (completions ys (k + 1)) := by
  intro e _ e' _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro xs h1 h2
  exact hne (((mem_completions.mp h1).2.2 ⟨k, hk⟩ rfl).symm.trans
    ((mem_completions.mp h2).2.2 ⟨k, hk⟩ rfl))

open Classical in
/-- The sequences agreeing with `ys` on `k` edges, split according to the next edge. -/
lemma cyl_eq_biUnion {ys : ESeq m} {k : ℕ} (hk : k < 2 ^ m / 2) :
    cyl ys k = (pairsIn (remaining ys (k + 1))).biUnion (completions ys (k + 1)) := by
  ext xs
  rw [mem_cyl, Finset.mem_biUnion]
  constructor
  · rintro ⟨hv, hag⟩
    have hv' := mem_validSeqs.mp hv
    refine ⟨xs ⟨k, hk⟩,
      mem_pairsIn.mpr ⟨hv'.1 _, fun v hvk => mem_remaining.mpr fun j hj hvj => ?_⟩,
      mem_completions.mpr ⟨hv, fun j hj => hag j (by omega), fun j hj => ?_⟩⟩
    · rw [← hag j (by omega)] at hvj
      exact hv'.2 ⟨k, hk⟩ j (fun h => by subst h; simp at hj) v hvk hvj
    · rw [show j = ⟨k, hk⟩ from Fin.ext (Nat.add_right_cancel hj)]
  · rintro ⟨e, -, he⟩
    obtain ⟨hv, h1, -⟩ := mem_completions.mp he
    exact ⟨hv, fun j hj => h1 j (by omega)⟩

/-! ### The next edge is uniform: a symmetry argument -/

lemma sym2_exists {α : Type*} (z : Sym2 α) : ∃ a b, z = s(a, b) :=
  Sym2.ind (fun a b => ⟨a, b, rfl⟩) z

/-- A permutation moving the ordered pair `(a, b)` to `(a', b')` and nothing outside
`{a, b, a', b'}`. -/
lemma exists_perm {α : Type*} [DecidableEq α] {a b a' b' : α} (hab : a ≠ b) (hab' : a' ≠ b') :
    ∃ σ : Equiv.Perm α, σ a = a' ∧ σ b = b' ∧
      ∀ v, v ≠ a → v ≠ b → v ≠ a' → v ≠ b' → σ v = v := by
  refine ⟨(Equiv.swap a a').trans (Equiv.swap (Equiv.swap a a' b) b'), ?_, ?_, ?_⟩
  · have h1 : a' ≠ Equiv.swap a a' b := by
      intro h
      have h2 : Equiv.swap a a' a = Equiv.swap a a' b := by
        rw [Equiv.swap_apply_left]; exact h
      exact hab ((Equiv.swap a a').injective h2)
    simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne h1 hab'
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
  · intro v hva hvb hva' hvb'
    have h0 : Equiv.swap a a' v = v := Equiv.swap_apply_of_ne_of_ne hva hva'
    have h1 : v ≠ Equiv.swap a a' b := by
      intro h
      have h2 : Equiv.swap a a' v = b := by rw [h, Equiv.swap_apply_self]
      rw [h0] at h2
      exact hvb h2
    simp only [Equiv.trans_apply, h0]
    exact Equiv.swap_apply_of_ne_of_ne h1 hvb'

/-- Relabelling the vertices by a permutation that fixes the prefix and moves `e` to `e'` maps
the completions by `e` injectively into the completions by `e'`. -/
lemma card_completions_le {ys : ESeq m} {k : ℕ} {e e' : Sym2 (Cube m)}
    (he : e ∈ pairsIn (remaining ys (k + 1))) (he' : e' ∈ pairsIn (remaining ys (k + 1))) :
    (completions ys (k + 1) e).card ≤ (completions ys (k + 1) e').card := by
  classical
  obtain ⟨a, b, rfl⟩ := sym2_exists e
  obtain ⟨a', b', rfl⟩ := sym2_exists e'
  obtain ⟨hed, heR⟩ := mem_pairsIn.mp he
  obtain ⟨hed', heR'⟩ := mem_pairsIn.mp he'
  have hab : a ≠ b := fun h => hed (Sym2.mk_isDiag_iff.mpr h)
  have hab' : a' ≠ b' := fun h => hed' (Sym2.mk_isDiag_iff.mpr h)
  obtain ⟨σ, hσa, hσb, hσfix⟩ := exists_perm hab hab'
  have hfix : ∀ j : Fin (2 ^ m / 2), j.val < k → ∀ v ∈ ys j, σ v = v := by
    intro j hj v hv
    have hne : ∀ w, w ∈ remaining ys (k + 1) → v ≠ w := by
      rintro w hw rfl
      exact mem_remaining.mp hw j (by omega) hv
    exact hσfix v (hne a (heR a (Sym2.mem_mk_left a b))) (hne b (heR b (Sym2.mem_mk_right a b)))
      (hne a' (heR' a' (Sym2.mem_mk_left a' b'))) (hne b' (heR' b' (Sym2.mem_mk_right a' b')))
  refine Finset.card_le_card_of_injOn (fun xs j => Sym2.map σ (xs j)) ?_ ?_
  · intro xs hxs
    obtain ⟨hv, h1, h2⟩ := mem_completions.mp (Finset.mem_coe.mp hxs)
    have hv' := mem_validSeqs.mp hv
    refine Finset.mem_coe.mpr (mem_completions.mpr
      ⟨mem_validSeqs.mpr ⟨fun i hd => ?_, fun i j hij v hvi hvj => ?_⟩,
        fun j hj => ?_, fun j hj => ?_⟩)
    · exact hv'.1 i ((Sym2.isDiag_map σ.injective).mp hd)
    · obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.mp hvi
      obtain ⟨u', hu', huu⟩ := Sym2.mem_map.mp hvj
      have hu'' : u' = u := σ.injective huu
      subst hu''
      exact hv'.2 i j hij u' hu hu'
    · show Sym2.map σ (xs j) = ys j
      rw [h1 j hj]
      calc Sym2.map σ (ys j) = Sym2.map id (ys j) :=
            Sym2.map_congr fun v hv => hfix j (by omega) v hv
        _ = ys j := by rw [Sym2.map_id]; rfl
    · show Sym2.map σ (xs j) = s(a', b')
      rw [h2 j hj, Sym2.map_mk, hσa, hσb]
  · intro xs _ xs' _ h
    funext j
    exact Sym2.map.injective σ.injective (congrFun h j)

lemma completions_nonempty {ys : ESeq m} (hys : ys ∈ validSeqs m) {k : ℕ}
    (hk : k < 2 ^ m / 2) {e : Sym2 (Cube m)} (he : e ∈ pairsIn (remaining ys (k + 1))) :
    (completions ys (k + 1) e).Nonempty := by
  have h1 : 0 < (completions ys (k + 1) (ys ⟨k, hk⟩)).card :=
    Finset.card_pos.mpr ⟨ys, self_mem_completions hys hk⟩
  exact Finset.card_pos.mp (lt_of_lt_of_le h1 (card_completions_le (self_mem_pairs hys hk) he))

/-- **Tower property.** Conditioned on the first `k` edges, the next edge is uniform among the
pairs of the remaining vertices, so the average over the completions of the prefix is the average
over the next edge `e` of the averages over the completions by `e`. -/
lemma avg_cyl {ys : ESeq m} (hys : ys ∈ validSeqs m) {k : ℕ} (hk : k < 2 ^ m / 2)
    (g : ESeq m → ℝ) :
    avg (cyl ys k) g =
      avg (pairsIn (remaining ys (k + 1))) (fun e => avg (completions ys (k + 1) e) g) := by
  classical
  rw [cyl_eq_biUnion hk]
  exact avg_biUnion _ _ (completions ys (k + 1) (ys ⟨k, hk⟩)).card (completions_disjoint hk)
    (fun e he => le_antisymm (card_completions_le he (self_mem_pairs hys hk))
      (card_completions_le (self_mem_pairs hys hk) he)) g

/-! ### The exponential moment of the Doob martingale -/

lemma varWi_nonneg (h : Cube m × Cube m → ZMod 2) (ys : ESeq m) (i : ℕ) : 0 ≤ varWi h ys i :=
  avg_nonneg _ fun _ _ => sq_nonneg _

/-- Conditioned on the first `k` edges, `E exp(λ(W - E[W | x_{≤k}])) ≤ exp(λ² ∑_{i>k} vᵢ)`. -/
lemma mgf_bound (h : Cube m × Cube m → ZMod 2) (b : ℝ) (v : ℕ → ℝ)
    (hb : ∀ ys ∈ validSeqs m, ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m / 2 →
      ∀ e ∈ pairsIn (remaining ys i), |Wi h ys i e - EWi h ys i| ≤ b)
    (hv : ∀ ys ∈ validSeqs m, ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m / 2 → varWi h ys i ≤ v i)
    (lam : ℝ) (hl0 : 0 ≤ lam) (hlb : lam * b ≤ 1) :
    ∀ (d k : ℕ), k + d = 2 ^ m / 2 → ∀ ys ∈ validSeqs m,
      avg (cyl ys k) (fun xs => Real.exp (lam * (W h xs - avg (cyl ys k) (W h)))) ≤
        Real.exp (lam ^ 2 * ∑ i ∈ Finset.Icc (k + 1) (2 ^ m / 2), v i) := by
  intro d
  induction d with
  | zero =>
    intro k hk ys hys
    have hk' : k = 2 ^ m / 2 := by omega
    subst hk'
    have hemp : Finset.Icc (2 ^ m / 2 + 1) (2 ^ m / 2) = ∅ :=
      Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self _)
    rw [cyl_top hys, hemp]
    simp [avg]
  | succ d ih =>
    intro k hk ys hys
    have hkK : k < 2 ^ m / 2 := by omega
    obtain ⟨A, hA⟩ : ∃ A, A = avg (cyl ys k) (W h) := ⟨_, rfl⟩
    rw [← hA]
    have hEW : EWi h ys (k + 1) = A := by
      rw [hA, avg_cyl hys hkK (W h)]; rfl
    have hb' := hb ys hys (k + 1) (by omega) (by omega)
    have hv' := hv ys hys (k + 1) (by omega) (by omega)
    have hPne : (pairsIn (remaining ys (k + 1))).Nonempty := ⟨_, self_mem_pairs hys hkK⟩
    -- the increment `W_i - E W_i` has exponential moment at most `exp(λ² vᵢ)`
    have hexp : avg (pairsIn (remaining ys (k + 1)))
        (fun e => Real.exp (lam * (Wi h ys (k + 1) e - EWi h ys (k + 1)))) ≤
        1 + lam ^ 2 * varWi h ys (k + 1) :=
      avg_exp_le _ hPne (Wi h ys (k + 1)) lam (fun e he => by
        rw [abs_mul, abs_of_nonneg hl0]
        exact (mul_le_mul_of_nonneg_left (hb' e he) hl0).trans hlb)
    rw [hEW] at hexp
    have hexp' : avg (pairsIn (remaining ys (k + 1)))
        (fun e => Real.exp (lam * (Wi h ys (k + 1) e - A))) ≤ Real.exp (lam ^ 2 * v (k + 1)) := by
      have h1 : lam ^ 2 * varWi h ys (k + 1) ≤ lam ^ 2 * v (k + 1) :=
        mul_le_mul_of_nonneg_left hv' (sq_nonneg _)
      have h2 := Real.add_one_le_exp (lam ^ 2 * v (k + 1))
      linarith
    -- given the next edge, the induction hypothesis applies to the completions
    have hstep : ∀ e ∈ pairsIn (remaining ys (k + 1)),
        avg (completions ys (k + 1) e) (fun xs => Real.exp (lam * (W h xs - A))) ≤
          Real.exp (lam ^ 2 * ∑ i ∈ Finset.Icc (k + 1 + 1) (2 ^ m / 2), v i) *
            Real.exp (lam * (Wi h ys (k + 1) e - A)) := by
      intro e he
      obtain ⟨xs, hxs⟩ := completions_nonempty hys hkK he
      have hcyl := completions_eq_cyl hxs
      have hih := ih (k + 1) (by omega) xs (mem_completions.mp hxs).1
      have hWi : avg (cyl xs (k + 1)) (W h) = Wi h ys (k + 1) e := by rw [← hcyl]; rfl
      rw [hWi, ← hcyl] at hih
      have hfun : (fun zs => Real.exp (lam * (W h zs - A))) =
          fun zs => Real.exp (lam * (Wi h ys (k + 1) e - A)) *
            Real.exp (lam * (W h zs - Wi h ys (k + 1) e)) := by
        funext zs
        rw [← Real.exp_add]; congr 1; ring
      rw [hfun, avg_mul_left, mul_comm]
      exact mul_le_mul_of_nonneg_right hih (Real.exp_pos _).le
    calc avg (cyl ys k) (fun xs => Real.exp (lam * (W h xs - A)))
        = avg (pairsIn (remaining ys (k + 1)))
            (fun e => avg (completions ys (k + 1) e) (fun xs => Real.exp (lam * (W h xs - A)))) :=
          avg_cyl hys hkK _
      _ ≤ avg (pairsIn (remaining ys (k + 1)))
            (fun e => Real.exp (lam ^ 2 * ∑ i ∈ Finset.Icc (k + 1 + 1) (2 ^ m / 2), v i) *
              Real.exp (lam * (Wi h ys (k + 1) e - A))) := avg_mono _ hstep
      _ = Real.exp (lam ^ 2 * ∑ i ∈ Finset.Icc (k + 1 + 1) (2 ^ m / 2), v i) *
            avg (pairsIn (remaining ys (k + 1)))
              (fun e => Real.exp (lam * (Wi h ys (k + 1) e - A))) := avg_mul_left _ _ _
      _ ≤ Real.exp (lam ^ 2 * ∑ i ∈ Finset.Icc (k + 1 + 1) (2 ^ m / 2), v i) *
            Real.exp (lam ^ 2 * v (k + 1)) :=
          mul_le_mul_of_nonneg_left hexp' (Real.exp_pos _).le
      _ = Real.exp (lam ^ 2 * ∑ i ∈ Finset.Icc (k + 1) (2 ^ m / 2), v i) := by
          rw [← Real.exp_add, sum_Icc_succ_bot v (show k + 1 ≤ 2 ^ m / 2 by omega)]
          congr 1; ring

end RevisitXorBV

open RevisitXorBV in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∀ h : Cube m × Cube m → ZMod 2, ∀ (b : ℝ) (v : ℕ → ℝ),
      (∀ ys ∈ validSeqs m, ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m / 2 →
        ∀ e ∈ pairsIn (remaining ys i), |Wi h ys i e - EWi h ys i| ≤ b) →
      (∀ ys ∈ validSeqs m, ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m / 2 → varWi h ys i ≤ v i) →
      ∀ t : ℝ, 0 ≤ t →
        (((validSeqs m).filter fun xs => avg (validSeqs m) (W h) + t ≤ W h xs).card : ℝ) /
            (validSeqs m).card ≤
          2 * Real.exp (-t ^ 2 / (c * ∑ i ∈ Finset.Icc 1 (2 ^ m / 2), v i + c * b * t)) := by
  refine ⟨4, by norm_num, ?_⟩
  intro m h b v hb hv t ht
  -- a probability is at most one
  have hratio : (((validSeqs m).filter fun xs => avg (validSeqs m) (W h) + t ≤ W h xs).card : ℝ) /
      (validSeqs m).card ≤ 1 := by
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ∑ i ∈ Finset.Icc 1 (2 ^ m / 2), v i := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = V + b * t := ⟨_, rfl⟩
  have hden : 4 * ∑ i ∈ Finset.Icc 1 (2 ^ m / 2), v i + 4 * b * t = 4 * Q := by
    rw [hQ, hV]; ring
  rw [hden]
  rcases le_or_gt Q 0 with hQ0 | hQ0
  · -- the exponent is nonnegative: the bound is trivial
    have hexp : 0 ≤ -t ^ 2 / (4 * Q) := by
      rw [neg_div, neg_nonneg]
      exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith)
    have := Real.one_le_exp hexp
    linarith
  · rcases (validSeqs m).eq_empty_or_nonempty with hemp | ⟨ys₀, hys₀⟩
    · rw [hemp]
      simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, div_zero]
      positivity
    · have hV0 : 0 ≤ V := by
        rw [hV]
        refine Finset.sum_nonneg fun i hi => ?_
        obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
        exact (varWi_nonneg h ys₀ i).trans (hv ys₀ hys₀ i hi1 hi2)
      have hb0 : 0 ≤ b := by
        by_cases hK : 2 ^ m / 2 = 0
        · have hV' : V = 0 := by rw [hV, hK]; simp
          rw [hQ, hV', zero_add] at hQ0
          by_contra hneg
          push Not at hneg
          nlinarith
        · have hK' : 0 < 2 ^ m / 2 := Nat.pos_of_ne_zero hK
          exact (abs_nonneg _).trans
            (hb ys₀ hys₀ (0 + 1) le_rfl (by omega) _ (self_mem_pairs hys₀ hK'))
      have hbt : 0 ≤ b * t := mul_nonneg hb0 ht
      have hVQ : V ≤ Q := by rw [hQ]; linarith
      obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = t / (2 * Q) := ⟨_, rfl⟩
      have hl0 : 0 ≤ lam := by rw [hlam]; positivity
      have hlb : lam * b ≤ 1 := by
        rw [hlam, div_mul_eq_mul_div, div_le_one (by positivity)]
        rw [hQ]; nlinarith
      have hmgf := mgf_bound h b v hb hv lam hl0 hlb (2 ^ m / 2) 0 (by omega) ys₀ hys₀
      rw [cyl_zero, zero_add, ← hV] at hmgf
      have hmk := markov (validSeqs m) (W h) lam t hl0
      have e1 : lam * t = t ^ 2 / (2 * Q) := by rw [hlam]; field_simp
      have e2 : lam ^ 2 * Q = t ^ 2 / (4 * Q) := by rw [hlam]; field_simp; ring
      have e3 : -(t ^ 2 / (2 * Q)) + t ^ 2 / (4 * Q) = -t ^ 2 / (4 * Q) := by
        field_simp; ring
      have hexpo : -(lam * t) + lam ^ 2 * V ≤ -t ^ 2 / (4 * Q) := by
        have h1 : lam ^ 2 * V ≤ lam ^ 2 * Q := mul_le_mul_of_nonneg_left hVQ (sq_nonneg _)
        rw [← e3, ← e1, ← e2]
        linarith
      calc (((validSeqs m).filter fun xs => avg (validSeqs m) (W h) + t ≤ W h xs).card : ℝ) /
            (validSeqs m).card
          ≤ Real.exp (-(lam * t)) * avg (validSeqs m)
              (fun xs => Real.exp (lam * (W h xs - avg (validSeqs m) (W h)))) := hmk
        _ ≤ Real.exp (-(lam * t)) * Real.exp (lam ^ 2 * V) :=
            mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
        _ = Real.exp (-(lam * t) + lam ^ 2 * V) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-t ^ 2 / (4 * Q)) := Real.exp_le_exp.mpr hexpo
        _ ≤ 2 * Real.exp (-t ^ 2 / (4 * Q)) := by linarith [Real.exp_pos (-t ^ 2 / (4 * Q))]
