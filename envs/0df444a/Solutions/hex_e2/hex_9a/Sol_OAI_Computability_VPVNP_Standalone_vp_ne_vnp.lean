-- Prove2me | solution 1 for OAI.Computability.VPVNP.Standalone.vp_ne_vnp
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T16:30:53.408169+00:00
-- url     : https://prove2.me/submissions/4f0c8034-bb2c-49f7-82c8-e1ab59494fc0

import Definitions.hex_ca.hex_5b.Def_OAIVPVNP
import Theorems.hex_9d.hex_b5.Thm_VpVnp_separation

open MvPolynomial

universe u

namespace Q547Bridge

open OAI.Computability.VPVNP.Valiant.Project

variable {F : Type u} [Field F]

/-! ### Circuits: both directions -/

/-- A list of polynomials each of which is a variable, a constant, or the sum or product of two
earlier ones. -/
inductive Prog {V : Type} : List (MvPolynomial V F) → Prop
  | nil : Prog []
  | leafX {L} (h : Prog L) (v : V) : Prog (L ++ [X v])
  | leafC {L} (h : Prog L) (a : F) : Prog (L ++ [C a])
  | add {L} (h : Prog L) {x y} (hx : x ∈ L) (hy : y ∈ L) : Prog (L ++ [x + y])
  | mul {L} (h : Prog L) {x y} (hx : x ∈ L) (hy : y ∈ L) : Prog (L ++ [x * y])

theorem Prog.vpvnp {V : Type} {L : List (MvPolynomial V F)} (h : Prog L) :
    ∀ k (hk : k < L.length), (∃ v : V, L[k] = X v) ∨ (∃ a : F, L[k] = C a) ∨
      (∃ i, ∃ hi : i < k, ∃ j, ∃ hj : j < k, L[k] = L[i]'(hi.trans hk) + L[j]'(hj.trans hk)) ∨
      (∃ i, ∃ hi : i < k, ∃ j, ∃ hj : j < k, L[k] = L[i]'(hi.trans hk) * L[j]'(hj.trans hk)) := by
  induction h with
  | nil => intro k hk; simp at hk
  | @leafX L h v ih =>
    intro k hk
    by_cases hlt : k < L.length
    · rcases ih k hlt with h1 | h1 | ⟨i, hi, j, hj, e⟩ | ⟨i, hi, j, hj, e⟩
      · exact Or.inl (by simpa [List.getElem_append_left hlt] using h1)
      · exact Or.inr (Or.inl (by simpa [List.getElem_append_left hlt] using h1))
      · refine Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, ?_⟩))
        rw [List.getElem_append_left hlt, List.getElem_append_left (hi.trans hlt),
          List.getElem_append_left (hj.trans hlt)]; exact e
      · refine Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, ?_⟩))
        rw [List.getElem_append_left hlt, List.getElem_append_left (hi.trans hlt),
          List.getElem_append_left (hj.trans hlt)]; exact e
    · have : k = L.length := by simp at hk; omega
      subst this
      exact Or.inl ⟨v, by simp⟩
  | @leafC L h a ih =>
    intro k hk
    by_cases hlt : k < L.length
    · rcases ih k hlt with h1 | h1 | ⟨i, hi, j, hj, e⟩ | ⟨i, hi, j, hj, e⟩
      · exact Or.inl (by simpa [List.getElem_append_left hlt] using h1)
      · exact Or.inr (Or.inl (by simpa [List.getElem_append_left hlt] using h1))
      · refine Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, ?_⟩))
        rw [List.getElem_append_left hlt, List.getElem_append_left (hi.trans hlt),
          List.getElem_append_left (hj.trans hlt)]; exact e
      · refine Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, ?_⟩))
        rw [List.getElem_append_left hlt, List.getElem_append_left (hi.trans hlt),
          List.getElem_append_left (hj.trans hlt)]; exact e
    · have : k = L.length := by simp at hk; omega
      subst this
      exact Or.inr (Or.inl ⟨a, by simp⟩)
  | @add L h x y hx hy ih =>
    intro k hk
    by_cases hlt : k < L.length
    · rcases ih k hlt with h1 | h1 | ⟨i, hi, j, hj, e⟩ | ⟨i, hi, j, hj, e⟩
      · exact Or.inl (by simpa [List.getElem_append_left hlt] using h1)
      · exact Or.inr (Or.inl (by simpa [List.getElem_append_left hlt] using h1))
      · refine Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, ?_⟩))
        rw [List.getElem_append_left hlt, List.getElem_append_left (hi.trans hlt),
          List.getElem_append_left (hj.trans hlt)]; exact e
      · refine Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, ?_⟩))
        rw [List.getElem_append_left hlt, List.getElem_append_left (hi.trans hlt),
          List.getElem_append_left (hj.trans hlt)]; exact e
    · have : k = L.length := by simp at hk; omega
      subst this
      obtain ⟨i, hi, ei⟩ := List.getElem_of_mem hx
      obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hy
      refine Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, ?_⟩))
      rw [List.getElem_append_left hi, List.getElem_append_left hj, ei, ej]; simp
  | @mul L h x y hx hy ih =>
    intro k hk
    by_cases hlt : k < L.length
    · rcases ih k hlt with h1 | h1 | ⟨i, hi, j, hj, e⟩ | ⟨i, hi, j, hj, e⟩
      · exact Or.inl (by simpa [List.getElem_append_left hlt] using h1)
      · exact Or.inr (Or.inl (by simpa [List.getElem_append_left hlt] using h1))
      · refine Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, ?_⟩))
        rw [List.getElem_append_left hlt, List.getElem_append_left (hi.trans hlt),
          List.getElem_append_left (hj.trans hlt)]; exact e
      · refine Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, ?_⟩))
        rw [List.getElem_append_left hlt, List.getElem_append_left (hi.trans hlt),
          List.getElem_append_left (hj.trans hlt)]; exact e
    · have : k = L.length := by simp at hk; omega
      subst this
      obtain ⟨i, hi, ei⟩ := List.getElem_of_mem hx
      obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hy
      refine Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, ?_⟩))
      rw [List.getElem_append_left hi, List.getElem_append_left hj, ei, ej]; simp

theorem Prog.computes {V : Type} {L : List (MvPolynomial V F)} (h : Prog L) {p : MvPolynomial V F}
    (hp : p ∈ L) {s : ℕ} (hs : L.length ≤ s) : VpVnp.Computes p s := by
  classical
  obtain ⟨k, hk, ek⟩ := List.getElem_of_mem hp
  refine ⟨fun i => L.getD i 0, ?_, ?_⟩
  swap
  · exact ⟨k, hk.trans_le hs, by simp [List.getD_eq_getElem?_getD, hk, ek]⟩
  intro i _
  by_cases hi : i < L.length
  · have g : ∀ j (hj : j < L.length), L.getD j 0 = L[j] := fun j hj => by
      simp [List.getD_eq_getElem?_getD, hj]
    rcases h.vpvnp i hi with ⟨v, e⟩ | ⟨a, e⟩ | ⟨a, ha, b, hb, e⟩ | ⟨a, ha, b, hb, e⟩
    · exact Or.inl ⟨v, (g i hi).trans e⟩
    · exact Or.inr (Or.inl ⟨a, (g i hi).trans e⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, ?_⟩))
      simp only [g i hi, g a (ha.trans hi), g b (hb.trans hi)]; exact e
    · refine Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, ?_⟩))
      simp only [g i hi, g a (ha.trans hi), g b (hb.trans hi)]; exact e
  · refine Or.inr (Or.inl ⟨0, ?_⟩)
    simp [List.getD_eq_getElem?_getD, not_lt.1 hi]

/-- Our circuits (free leaves) become straight-line programs of at most `5 s + 1` entries. -/
theorem computes_to_vpvnp {V : Type} {p : MvPolynomial V F} {s : ℕ}
    (h : OAI.Computability.VPVNP.Valiant.Project.Computes s p) :
    VpVnp.Computes p (5 * s + 1) := by
  classical
  obtain ⟨v, hp, hg⟩ := h
  -- any available value can be added to a program containing the earlier gates, at cost one
  have leaf : ∀ (k : ℕ) (L : List (MvPolynomial V F)), Prog L →
      (∀ j : Fin s, j.val < k → v j ∈ L) → ∀ x : MvPolynomial V F,
      ((∃ j : V, X j = x) ∨ (∃ a : F, C a = x) ∨ ∃ j : Fin s, j.val < k ∧ v j = x) →
      ∃ L', Prog L' ∧ L'.length = L.length + 1 ∧ x ∈ L' ∧ ∀ y ∈ L, y ∈ L' := by
    intro k L hL hv x hx
    rcases hx with ⟨j, rfl⟩ | ⟨a, rfl⟩ | ⟨j, hj, rfl⟩
    · exact ⟨_, hL.leafX j, by simp, by simp, fun y hy => by simp [hy]⟩
    · exact ⟨_, hL.leafC a, by simp, by simp, fun y hy => by simp [hy]⟩
    · exact ⟨_, hL.leafC 0, by simp, by simp [hv j hj], fun y hy => by simp [hy]⟩
  have main : ∀ k ≤ s, ∃ L : List (MvPolynomial V F), Prog L ∧ L.length ≤ 5 * k ∧
      ∀ j : Fin s, j.val < k → v j ∈ L := by
    intro k
    induction k with
    | zero => intro _; exact ⟨[], .nil, by simp, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨L, hL, hlen, hv⟩ := ih (by omega)
      obtain ⟨a, b, ha, hb, hop⟩ := hg ⟨k, by omega⟩
      obtain ⟨L1, h1, l1, ma, s1⟩ := leaf k L hL hv a ha
      obtain ⟨L2, h2, l2, mb, s2⟩ := leaf k L1 h1 (fun j hj => s1 _ (hv j hj)) b hb
      have fin : ∀ L5 : List (MvPolynomial V F), Prog L5 → L5.length ≤ L2.length + 3 →
          v ⟨k, by omega⟩ ∈ L5 → (∀ y ∈ L2, y ∈ L5) →
          ∃ L : List (MvPolynomial V F), Prog L ∧ L.length ≤ 5 * (k + 1) ∧
            ∀ j : Fin s, j.val < k + 1 → v j ∈ L := by
        intro L5 h5 l5 hm hs5
        refine ⟨L5, h5, by omega, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · exact hs5 _ (s2 _ (s1 _ (hv j hj)))
        · have : j = ⟨k, by omega⟩ := Fin.ext hj
          rw [this]; exact hm
      rcases hop with e | e | e
      · refine fin _ (h2.add (s2 _ ma) mb) (by simp) (by simp [e]) (fun y hy => by simp [hy])
      · have h3 := h2.leafC (-1)
        have h4 := h3.mul (x := C (-1)) (y := b) (by simp) (by simp [mb])
        have h5 := h4.add (x := a) (y := C (-1) * b) (by simp [s2 _ ma]) (by simp)
        refine fin _ h5 (by simp) ?_ (fun y hy => by simp [hy])
        have : v ⟨k, by omega⟩ = a + C (-1) * b := by
          rw [e, map_neg, map_one]; ring
        simp [this]
      · refine fin _ (h2.mul (s2 _ ma) mb) (by simp) (by simp [e]) (fun y hy => by simp [hy])
  obtain ⟨L, hL, hlen, hv⟩ := main s le_rfl
  obtain ⟨L', h', l', mp, -⟩ := leaf s L hL hv p hp
  exact h'.computes mp (by omega)

/-- A straight-line program of `s` entries is a gate table of size `s`. -/
theorem computes_of_vpvnp {V : Type} {p : MvPolynomial V F} {s : ℕ} (h : VpVnp.Computes p s) :
    OAI.Computability.VPVNP.Valiant.Project.Computes s p := by
  obtain ⟨l, hl, k, hk, rfl⟩ := h
  refine ⟨fun i => l i.val, Or.inr (Or.inr ⟨⟨k, hk⟩, hk, rfl⟩), fun i => ?_⟩
  rcases hl i.val i.isLt with ⟨v, e⟩ | ⟨a, e⟩ | ⟨a, ha, b, hb, e⟩ | ⟨a, ha, b, hb, e⟩
  · refine ⟨X v, C 0, Or.inl ⟨v, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩), Or.inl ?_⟩
    simp [e]
  · refine ⟨C a, C 0, Or.inr (Or.inl ⟨a, rfl⟩), Or.inr (Or.inl ⟨0, rfl⟩), Or.inl ?_⟩
    simp [e]
  · exact ⟨l a, l b, Or.inr (Or.inr ⟨⟨a, ha.trans i.isLt⟩, ha, rfl⟩),
      Or.inr (Or.inr ⟨⟨b, hb.trans i.isLt⟩, hb, rfl⟩), Or.inl e⟩
  · exact ⟨l a, l b, Or.inr (Or.inr ⟨⟨a, ha.trans i.isLt⟩, ha, rfl⟩),
      Or.inr (Or.inr ⟨⟨b, hb.trans i.isLt⟩, hb, rfl⟩), Or.inr (Or.inr e)⟩

theorem computes_zero {V : Type} : OAI.Computability.VPVNP.Valiant.Project.Computes (F := F) (σ := V) 0 0 :=
  ⟨fun i => i.elim0, Or.inr (Or.inl ⟨0, by simp⟩), fun i => i.elim0⟩

theorem computes_mono {V : Type} {p : MvPolynomial V F} {s t : ℕ} (hst : s ≤ t)
    (h : OAI.Computability.VPVNP.Valiant.Project.Computes s p) :
    OAI.Computability.VPVNP.Valiant.Project.Computes t p := by
  obtain ⟨v, hp, hg⟩ := h
  let w : Fin t → MvPolynomial V F := fun i => if h : i.val < s then v ⟨i.val, h⟩ else 0
  have lift : ∀ k k' : ℕ, k ≤ k' → ∀ x : MvPolynomial V F,
      ((∃ j : V, X j = x) ∨ (∃ a : F, C a = x) ∨ ∃ j : Fin s, j.val < k ∧ v j = x) →
      ((∃ j : V, X j = x) ∨ (∃ a : F, C a = x) ∨ ∃ j : Fin t, j.val < k' ∧ w j = x) := by
    intro k k' hk x hx
    rcases hx with h | h | ⟨j, hj, e⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨⟨j.val, j.isLt.trans_le hst⟩, hj.trans_le hk, ?_⟩)
      simp only [w, j.isLt, dif_pos]; exact e
  refine ⟨w, lift s t hst p hp, fun i => ?_⟩
  by_cases hi : i.val < s
  · obtain ⟨a, b, ha, hb, e⟩ := hg ⟨i.val, hi⟩
    refine ⟨a, b, lift _ _ le_rfl a ha, lift _ _ le_rfl b hb, ?_⟩
    simpa only [w, dif_pos hi] using e
  · refine ⟨C 0, C 0, Or.inr (Or.inl ⟨0, rfl⟩), Or.inr (Or.inl ⟨0, rfl⟩), Or.inl ?_⟩
    simp [w, dif_neg hi]

/-- Substituting variables or constants for variables does not enlarge a circuit. -/
theorem computes_subst {V W : Type} {p : MvPolynomial V F} {s : ℕ} (τ : V → MvPolynomial W F)
    (hτ : ∀ v, (∃ w, X w = τ v) ∨ ∃ a : F, C a = τ v)
    (h : OAI.Computability.VPVNP.Valiant.Project.Computes s p) :
    OAI.Computability.VPVNP.Valiant.Project.Computes s (aeval τ p) := by
  obtain ⟨v, hp, hg⟩ := h
  have lift : ∀ (k : ℕ) (x : MvPolynomial V F),
      ((∃ j : V, X j = x) ∨ (∃ a : F, C a = x) ∨ ∃ j : Fin s, j.val < k ∧ v j = x) →
      ((∃ j : W, X j = aeval τ x) ∨ (∃ a : F, C a = aeval τ x) ∨
        ∃ j : Fin s, j.val < k ∧ aeval τ (v j) = aeval τ x) := by
    intro k x hx
    rcases hx with ⟨j, rfl⟩ | ⟨a, rfl⟩ | ⟨j, hj, e⟩
    · rw [aeval_X]
      rcases hτ j with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inl ⟨a, by rw [aeval_C]; rfl⟩)
    · exact Or.inr (Or.inr ⟨j, hj, by rw [e]⟩)
  refine ⟨fun i => aeval τ (v i), lift s p hp, fun i => ?_⟩
  obtain ⟨a, b, ha, hb, e⟩ := hg i
  refine ⟨aeval τ a, aeval τ b, lift _ a ha, lift _ b hb, ?_⟩
  rcases e with e | e | e
  · exact Or.inl (by simp [e])
  · exact Or.inr (Or.inl (by simp [e]))
  · exact Or.inr (Or.inr (by simp [e]))

theorem computes_rename {V W : Type} {p : MvPolynomial V F} {s : ℕ} (j : V → W)
    (h : OAI.Computability.VPVNP.Valiant.Project.Computes s p) :
    OAI.Computability.VPVNP.Valiant.Project.Computes s (rename j p) := by
  have e : rename j p = aeval (fun v => (X (j v) : MvPolynomial W F)) p :=
    AlgHom.congr_fun (MvPolynomial.algHom_ext (f := rename j)
      (g := aeval (fun v => (X (j v) : MvPolynomial W F))) (fun x => by simp)) p
  rw [e]
  exact computes_subst _ (fun v => Or.inl ⟨j v, rfl⟩) h

/-! ### Degrees -/

theorem totalDegree_aeval_le {V W : Type} (τ : V → MvPolynomial W F) (hτ : ∀ v, (τ v).totalDegree ≤ 1)
    (p : MvPolynomial V F) : (aeval τ p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  have h0 : (algebraMap F (MvPolynomial W F) (coeff d p)).totalDegree = 0 := totalDegree_C _
  rw [h0, zero_add]
  refine (totalDegree_finset_prod _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd)
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hτ i))

/-! ### The two classes -/

theorem polyBounded_of_le {f : ℕ → ℕ} (A a : ℕ) (h : ∀ n, f n ≤ A * (n ^ a + a)) :
    PolynomiallyBounded f := by
  refine ⟨A * (1 + a), a, 1, fun n hn => (h n).trans ?_⟩
  have : 1 ≤ n ^ a := Nat.one_le_pow _ _ hn
  have : n ^ a + a ≤ (1 + a) * n ^ a := by nlinarith
  calc A * (n ^ a + a) ≤ A * ((1 + a) * n ^ a) := Nat.mul_le_mul_left _ this
    _ = A * (1 + a) * n ^ a := by ring

/-- A polynomially bounded function is bounded everywhere by `n ^ b + b`. -/
theorem le_pow_add_of_polyBounded {f : ℕ → ℕ} (h : PolynomiallyBounded f) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ n, f n ≤ n ^ b + b := by
  obtain ⟨A, d, N, hN⟩ := h
  set M := (Finset.range (max N (A + 2))).sup f with hM
  refine ⟨max M (d + 1), fun b hb n => ?_⟩
  by_cases hn : n < max N (A + 2)
  · have : f n ≤ M := Finset.le_sup (f := f) (Finset.mem_range.2 hn)
    omega
  · have h1 : N ≤ n := by omega
    have h2 : A ≤ n := by omega
    have h3 : 1 ≤ n := by omega
    calc f n ≤ A * n ^ d := hN n h1
      _ ≤ n * n ^ d := Nat.mul_le_mul_right _ h2
      _ = n ^ (d + 1) := by ring
      _ ≤ n ^ b := Nat.pow_le_pow_right h3 (by omega)
      _ ≤ n ^ b + b := Nat.le_add_right _ _

end Q547Bridge

open Q547Bridge OAI.Computability.VPVNP.Valiant.Project in
theorem solution (F : Type u) [Field F] :
    (OAI.Computability.VPVNP.Valiant.Project.IsVP :
      OAI.Computability.VPVNP.Valiant.Project.Family F (fun n => Fin n × Bool) → Prop) ≠
      OAI.Computability.VPVNP.Valiant.Project.IsVNP := by
  classical
  intro heq
  obtain ⟨f, hfNP, hfP⟩ := Set.exists_of_ssubset (VpVnp.separation F)
  apply hfP
  obtain ⟨r, H, ⟨a, ha⟩, hsum⟩ := hfNP
  have hcard : ∀ m, Fintype.card (f.vars m) + r m ≤ m ^ a + a := fun m => by
    have := (ha m).1
    change Fintype.card (f.vars m ⊕ Fin (r m)) ≤ _ at this
    simpa [Fintype.card_sum] using this
  have hHdeg : ∀ m, (H m).totalDegree ≤ m ^ a + a := fun m => (ha m).2.1
  have hHcomp : ∀ m, VpVnp.Computes (H m) (m ^ a + a) := fun m => (ha m).2.2
  -- the witness sum
  let S : {W : Type} → (t : ℕ) → MvPolynomial (W ⊕ Fin t) F → MvPolynomial W F := fun t p =>
    ∑ y : Fin t → Bool, eval₂Hom C (Sum.elim X (fun i => C (if y i then 1 else 0))) p
  have hS : ∀ m, f.poly m = S (r m) (H m) := fun m => by
    rw [hsum m]
    refine Finset.sum_congr rfl fun e _ => ?_
    have : (Sum.elim X fun i => if e i then 1 else 0 : f.vars m ⊕ Fin (r m) → MvPolynomial (f.vars m) F)
        = Sum.elim X (fun i => C (if e i then 1 else 0)) := by
      funext x; rcases x with x | x
      · rfl
      · simp only [Sum.elim_inr]; split <;> simp
    rw [this, aeval_eq_eval₂Hom, MvPolynomial.algebraMap_eq]
  have hτ01 : ∀ m (y : Fin (r m) → Bool) (x : f.vars m ⊕ Fin (r m)),
      (Sum.elim X (fun i => C (if y i then 1 else 0)) x : MvPolynomial (f.vars m) F).totalDegree ≤ 1 := by
    intro m y x
    rcases x with x | x
    · simp [totalDegree_X]
    · simp only [Sum.elim_inr, totalDegree_C]; exact Nat.zero_le _
  have hfdeg : ∀ m, (f.poly m).totalDegree ≤ m ^ a + a := fun m => by
    rw [hS m]
    refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun y _ => ?_)
    have := totalDegree_aeval_le (F := F) _ (hτ01 m y) (H m)
    rw [aeval_eq_eval₂Hom, MvPolynomial.algebraMap_eq] at this
    exact this.trans (hHdeg m)
  -- index map and variable embedding
  let N : ℕ → ℕ := fun m => (m + 2) ^ (a + 1)
  have hNmono : StrictMono N := fun x y h => Nat.pow_lt_pow_left (by omega) (by omega)
  have hmN : ∀ m, m ≤ N m := fun m => hNmono.id_le m
  have hsize : ∀ m, m ^ a + a ≤ N m := fun m => by
    have h1 : m ^ a ≤ (m + 2) ^ a := Nat.pow_le_pow_left (by omega) _
    have h2 : a < (m + 2) ^ a := lt_of_lt_of_le a.lt_two_pow_self (Nat.pow_le_pow_left (by omega) _)
    have h3 : (m + 2) ^ a * 2 ≤ (m + 2) ^ (a + 1) := by
      rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    show m ^ a + a ≤ (m + 2) ^ (a + 1)
    omega
  have hmono_le : ∀ m n : ℕ, m ≤ n → m ^ a + a ≤ n ^ a + a := fun m n h =>
    Nat.add_le_add_right (Nat.pow_le_pow_left h _) _
  have hemb : ∀ m, Nonempty (f.vars m ↪ Fin (N m)) := fun m =>
    Function.Embedding.nonempty_of_card_le (by
      have := hcard m; have := hsize m; rw [Fintype.card_fin]; omega)
  let ι : ∀ m n, N m = n → f.vars m → Fin n × Bool := fun m n h x =>
    ((finCongr h) ((hemb m).some x), false)
  have hι : ∀ m n h, Function.Injective (ι m n h) := fun m n h x y e => by
    simp only [ι, Prod.mk.injEq, and_true] at e
    exact (hemb m).some.injective ((finCongr h).injective e)
  let D : ∀ n : ℕ, Σ t : ℕ, MvPolynomial ((Fin n × Bool) ⊕ Fin t) F := fun n =>
    if h : ∃ m, N m = n then
      ⟨r h.choose, rename (Sum.map (ι h.choose n h.choose_spec) id) (H h.choose)⟩
    else ⟨0, 0⟩
  let g : OAI.Computability.VPVNP.Valiant.Project.Family F (fun n => Fin n × Bool) :=
    fun n => S (D n).1 (D n).2
  -- the witness sum commutes with renaming
  have hSren : ∀ {V W : Type} (j : V → W) (t : ℕ) (p : MvPolynomial (V ⊕ Fin t) F),
      S t (rename (Sum.map j id) p) = rename j (S t p) := by
    intro V W j t p
    simp only [S, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : (eval₂Hom C (Sum.elim X fun i => C (if y i then (1:F) else 0))).comp
          (rename (R := F) (Sum.map j id)).toRingHom
        = (rename (R := F) j).toRingHom.comp
          (eval₂Hom C (Sum.elim X fun i => C (if y i then (1:F) else 0))) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro x
        rcases x with x | x <;> simp
    exact RingHom.congr_fun this p
  have hg : ∀ n m (h : N m = n), g n = rename (ι m n h) (f.poly m) := by
    intro n m h
    have hex : ∃ m, N m = n := ⟨m, h⟩
    have key : ∀ m' (h' : N m' = n),
        S (r m') (rename (Sum.map (ι m' n h') id) (H m')) = rename (ι m n h) (f.poly m) := by
      intro m' h'
      have : m' = m := hNmono.injective (h'.trans h.symm)
      subst this
      rw [hSren, hS m']
    have : D n = ⟨r hex.choose, rename (Sum.map (ι hex.choose n hex.choose_spec) id) (H hex.choose)⟩ :=
      dif_pos hex
    show S (D n).1 (D n).2 = _
    rw [this]
    exact key _ _
  -- `g` lies in VNP
  have hD : ∀ n, (D n).1 ≤ n ^ a + a ∧ (D n).2.totalDegree ≤ n ^ a + a ∧
      OAI.Computability.VPVNP.Valiant.Project.Computes (n ^ a + a) (D n).2 := by
    intro n
    by_cases h : ∃ m, N m = n
    · have e : D n = ⟨r h.choose, rename (Sum.map (ι h.choose n h.choose_spec) id) (H h.choose)⟩ :=
        dif_pos h
      rw [e]
      dsimp only
      have hle : h.choose ≤ n := (hmN _).trans h.choose_spec.le
      refine ⟨?_, ?_, ?_⟩
      · have := hcard h.choose; have := hmono_le _ _ hle; omega
      · exact (totalDegree_rename_le _ _).trans ((hHdeg _).trans (hmono_le _ _ hle))
      · refine computes_mono (hmono_le _ _ hle) ?_
        exact computes_rename _ (computes_of_vpvnp (hHcomp _))
    · have e : D n = ⟨0, 0⟩ := dif_neg h
      rw [e]
      exact ⟨Nat.zero_le _, by simp, computes_mono (Nat.zero_le _) computes_zero⟩
  have hgdeg : ∀ n, (g n).totalDegree ≤ n ^ a + a := fun n => by
    by_cases h : ∃ m, N m = n
    · obtain ⟨m, hm⟩ := h
      rw [hg n m hm]
      exact (totalDegree_rename_le _ _).trans ((hfdeg m).trans (hmono_le _ _ ((hmN m).trans hm.le)))
    · have e : D n = ⟨0, 0⟩ := dif_neg h
      have : g n = 0 := by
        show S (D n).1 (D n).2 = 0
        rw [e]; simp [S]
      simp [this]
  have hcardBool : PolynomiallyBounded (fun n => Fintype.card (Fin n × Bool)) :=
    ⟨2, 1, 0, fun n _ => by simp [Fintype.card_prod, Nat.mul_comm]⟩
  have hgVNP : OAI.Computability.VPVNP.Valiant.Project.IsVNP g := by
    refine ⟨⟨hcardBool, polyBounded_of_le 1 a (fun n => by simpa using hgdeg n)⟩,
      fun n => Fin (D n).1, fun n => inferInstance, fun n => (D n).2, ?_, ?_, fun n => ?_⟩
    · exact polyBounded_of_le 1 a (fun n => by simpa using (hD n).1)
    · refine ⟨⟨?_, polyBounded_of_le 1 a (fun n => by simpa using (hD n).2.1)⟩,
        fun n => n ^ a + a, polyBounded_of_le 1 a (fun n => by simp), fun n => (hD n).2.2⟩
      refine polyBounded_of_le 3 (a + 1) (fun n => ?_)
      have h1 := (hD n).1
      have h2 : n ^ a ≤ n ^ (a + 1) + 1 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rcases a with _ | a <;> simp
        · exact (Nat.pow_le_pow_right hn (Nat.le_succ a)).trans (Nat.le_add_right _ _)
      have h3 : n ≤ n ^ (a + 1) := Nat.le_self_pow (by omega) n
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      omega
    · show S (D n).1 (D n).2 = _
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      exact Finset.ext (fun x => by simp only [Finset.mem_univ])

  -- hence `g` lies in VP, and so does `f`
  have hgVP : OAI.Computability.VPVNP.Valiant.Project.IsVP g := by
    rw [heq]; exact hgVNP
  obtain ⟨-, s, hs, hcomp⟩ := hgVP
  obtain ⟨b, hb⟩ := le_pow_add_of_polyBounded hs
  have hfcomp : ∀ m, VpVnp.Computes (f.poly m) (5 * s (N m) + 1) := fun m => by
    let τ : Fin (N m) × Bool → MvPolynomial (f.vars m) F := fun y =>
      if h : ∃ x, ι m (N m) rfl x = y then X h.choose else C 0
    have hτ : ∀ x, τ (ι m (N m) rfl x) = X x := fun x => by
      have h : ∃ x', ι m (N m) rfl x' = ι m (N m) rfl x := ⟨x, rfl⟩
      simp only [τ, dif_pos h]
      rw [hι _ _ _ h.choose_spec]
    have e : aeval τ (g (N m)) = f.poly m := by
      rw [hg (N m) m rfl, aeval_rename]
      have : τ ∘ ι m (N m) rfl = X := funext hτ
      rw [this, aeval_X_left_apply]
    rw [← e]
    refine computes_to_vpvnp (computes_subst τ (fun y => ?_) (hcomp (N m)))
    by_cases h : ∃ x, ι m (N m) rfl x = y
    · exact Or.inl ⟨h.choose, by simp only [τ, dif_pos h]⟩
    · exact Or.inr ⟨0, by simp only [τ, dif_neg h]⟩
  -- one exponent for everything
  have hNpoly : PolynomiallyBounded (fun m => 5 * s (N m) + 1) := by
    obtain ⟨A, d, M, hA⟩ := hs
    refine ⟨5 * A * 3 ^ ((a + 1) * d) + 1, (a + 1) * d, M + 1, fun m hm => ?_⟩
    have h1 : N m ≤ (3 * m) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
    have h2 : s (N m) ≤ A * (3 ^ ((a + 1) * d) * m ^ ((a + 1) * d)) := by
      refine (hA _ (le_trans (by omega) (hmN m))).trans (Nat.mul_le_mul_left _ ?_)
      calc N m ^ d ≤ ((3 * m) ^ (a + 1)) ^ d := Nat.pow_le_pow_left h1 _
        _ = _ := by rw [← pow_mul, mul_pow]
    have h3 : 1 ≤ m ^ ((a + 1) * d) := Nat.one_le_pow _ _ (by omega)
    calc 5 * s (N m) + 1 ≤ 5 * (A * (3 ^ ((a + 1) * d) * m ^ ((a + 1) * d)))
          + m ^ ((a + 1) * d) := by omega
      _ = _ := by ring
  obtain ⟨c, hc⟩ := le_pow_add_of_polyBounded hNpoly
  obtain ⟨c', hc'⟩ := le_pow_add_of_polyBounded (polyBounded_of_le (f := fun m => m ^ a + a) 1 a
    (fun n => by simp))
  refine ⟨max c c', fun m => ?_⟩
  have h2 := hc' (max c c') (le_max_right _ _) m
  refine ⟨?_, (hfdeg m).trans h2, ?_⟩
  · have := hcard m; omega
  · obtain ⟨l, hl, k, hk, e⟩ := hfcomp m
    have h1 := hc (max c c') (le_max_left _ _) m
    refine ⟨fun i => if i < 5 * s (N m) + 1 then l i else C 0, fun i _ => ?_,
      k, hk.trans_le h1, (if_pos hk).trans e⟩
    by_cases hi : i < 5 * s (N m) + 1
    · rcases hl i hi with ⟨v, e⟩ | ⟨v, e⟩ | ⟨x, hx, y, hy, e⟩ | ⟨x, hx, y, hy, e⟩
      · exact Or.inl ⟨v, by simp only [if_pos hi]; exact e⟩
      · exact Or.inr (Or.inl ⟨v, by simp only [if_pos hi]; exact e⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨x, hx, y, hy, by
          simp only [if_pos hi, if_pos (hx.trans hi), if_pos (hy.trans hi)]; exact e⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨x, hx, y, hy, by
          simp only [if_pos hi, if_pos (hx.trans hi), if_pos (hy.trans hi)]; exact e⟩))
    · exact Or.inr (Or.inl ⟨0, by simp only [if_neg hi]⟩)
