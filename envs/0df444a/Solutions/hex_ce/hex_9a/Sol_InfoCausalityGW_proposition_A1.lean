-- Prove2me | solution 1 for InfoCausalityGW.proposition_A1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:56:42.320862+00:00
-- url     : https://prove2.me/submissions/ddcae544-4da1-4795-9eb5-460ae0783794

import Mathlib
import Definitions.hex_cb.hex_da.Def_InfoCausalityGW_Ghostworld
import Theorems.hex_12.hex_b1.Thm_InfoCausalityGW_eq_A1

open InfoCausalityGW
open scoped BigOperators
open Classical

namespace InfoCausalityGW.PropA1

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]

/-- `∑_β ∏_{y'} f(y', β y') [β y = b] = f(y, b)` when every `f(y', ·)` sums to one. -/
lemma prod_sum_ind (f : IB → OB → ℝ) (hf : ∀ y', ∑ c, f y' c = 1) (y : IB) (b : OB) :
    ∑ β : IB → OB, (∏ y', f y' (β y')) * (if b = β y then 1 else 0) = f y b := by
  have h1 : ∀ β : IB → OB, (∏ y', f y' (β y')) * (if b = β y then 1 else 0) =
      ∏ y', (if y' = y then (if b = β y' then (1 : ℝ) else 0) else 1) * f y' (β y') := by
    intro β
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp only [Finset.mem_univ, if_true]
    ring
  have h2 : ∀ y', ∑ c : OB, (if y' = y then (if b = c then (1 : ℝ) else 0) else 1) * f y' c =
      if y' = y then f y b else 1 := by
    intro y'
    by_cases h : y' = y
    · subst h
      simp
    · simp [h, hf y']
  rw [Finset.sum_congr rfl (fun β _ => h1 β)]
  rw [← Fintype.prod_sum (fun y' c => (if y' = y then (if b = c then (1 : ℝ) else 0) else 1) * f y' c)]
  simp only [h2, Finset.prod_ite_eq', Finset.mem_univ, if_true]

/-- A finite local hidden-variable model with deterministic Alice and stochastic Bob gives a
local behaviour (a convex combination of deterministic behaviours). -/
lemma local_of_LHV {Λ : Type} [Fintype Λ] (p : Λ → ℝ) (hp : ∀ l, 0 ≤ p l) (hp1 : ∑ l, p l = 1)
    (α : Λ → IA → OA) (r : Λ → IB → OB → ℝ) (hr : ∀ l y b, 0 ≤ r l y b)
    (hr1 : ∀ l y, ∑ b, r l y b = 1) (P : Behavior IA IB OA OB)
    (hP : ∀ a b x y, P a b x y = ∑ l, p l * ((if a = α l x then 1 else 0) * r l y b)) :
    P ∈ LocalSet := by
  have hPsum : P = ∑ lβ : Λ × (IB → OB),
      (p lβ.1 * ∏ y, r lβ.1 y (lβ.2 y)) • detBehavior (α lβ.1) lβ.2 := by
    funext a b x y
    rw [hP]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, detBehavior, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← prod_sum_ind (r l) (hr1 l) y b, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    ring
  rw [hPsum]
  apply (convex_convexHull ℝ _).sum_mem
  · intro lβ _
    exact mul_nonneg (hp _) (Finset.prod_nonneg fun y _ => hr _ _ _)
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Fintype.prod_sum, hr1, Finset.prod_const_one, mul_one, hp1]
  · intro lβ _
    exact subset_convexHull ℝ _ ⟨(α lβ.1, lβ.2), rfl⟩

/-- The local set is closed under exchanging the parties. -/
lemma local_swap (P : Behavior IA IB OA OB) (hP : P ∈ LocalSet) :
    P.swap ∈ (LocalSet : Set (Behavior IB IA OB OA)) := by
  have hconv : Convex ℝ
      {P : Behavior IA IB OA OB | P.swap ∈ (LocalSet : Set (Behavior IB IA OB OA))} := by
    intro P1 h1 P2 h2 s t hs ht hst
    have : (s • P1 + t • P2).swap = s • P1.swap + t • P2.swap := by
      funext b a y x
      rfl
    show (s • P1 + t • P2).swap ∈ LocalSet
    rw [this]
    exact (convex_convexHull ℝ _) h1 h2 hs ht hst
  refine convexHull_min ?_ hconv hP
  rintro _ ⟨⟨α, β⟩, rfl⟩
  show (detBehavior α β).swap ∈ LocalSet
  have : (detBehavior α β).swap = detBehavior β α := by
    funext b a y x
    simp only [Behavior.swap, detBehavior, mul_comm]
  rw [this]
  exact subset_convexHull ℝ _ ⟨(β, α), rfl⟩

/-- **Core of Proposition A1.** If `P` has a symmetric non-signalling extension with `n+1`
copies of Alice, then the behaviour obtained by feeding Alice the inputs `g x`, where `x` ranges
over a type injecting into the copies, is local. -/
lemma core [Nonempty IA] [Nonempty IB] [Nonempty OB] (n : ℕ) (P : Behavior IA IB OA OB)
    (Q : ExtBehavior n IA IB OA OB) (hQ : IsSymNSExtension Q P)
    {XX : Type} [Fintype XX] (g : XX → IA) (ι : XX → Fin (n + 1)) (hι : Function.Injective ι) :
    (fun a b x y => P a b (g x) y : Behavior XX IB OA OB) ∈ LocalSet := by
  obtain ⟨⟨hnn, hnorm, hc, hd⟩, hsym, hext⟩ := hQ
  set xb : Fin (n + 1) → IA := fun j =>
    if h : ∃ x, ι x = j then g h.choose else Classical.arbitrary IA with hxbdef
  have hxb : ∀ x, xb (ι x) = g x := by
    intro x
    have h : ∃ x', ι x' = ι x := ⟨x, rfl⟩
    rw [hxbdef]
    simp only [dif_pos h]
    rw [hι h.choose_spec]
  have hmarg : ∀ (j : Fin (n + 1)) (a' : OA) (b : OB) (y : IB),
      (∑ a, if a j = a' then Q a b xb y else 0) = P a' b (xb j) y := by
    intro j a' b y
    have h := hext a' b (xb ∘ Equiv.swap 0 j) y
    simp only [Function.comp_apply, Equiv.swap_apply_left] at h
    rw [← h]
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.swap 0 j) (Equiv.refl OA)) _ _
      (fun a => ?_)
    have e1 : (Equiv.arrowCongr (Equiv.swap 0 j) (Equiv.refl OA)) a = a ∘ Equiv.swap 0 j := by
      funext i
      simp [Equiv.arrowCongr_apply, Equiv.symm_swap]
    rw [e1, hsym (Equiv.swap 0 j) a b xb y]
    simp only [Function.comp_apply, Equiv.swap_apply_left]
  set y₀ : IB := Classical.arbitrary IB
  set w : (Fin (n + 1) → OA) → ℝ := fun a => ∑ b, Q a b xb y₀ with hwdef
  have hw_indep : ∀ a y, ∑ b, Q a b xb y = w a := by
    intro a y
    have h := hd Finset.univ xb xb (fun _ _ => rfl) a y y₀
    have hcond : ∀ a' : Fin (n + 1) → OA, (∀ i ∈ Finset.univ, a' i = a i) ↔ a' = a := by
      intro a'
      simp [funext_iff]
    simp only [hcond] at h
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact h
  set b₀ : OB := Classical.arbitrary OB
  set r : (Fin (n + 1) → OA) → IB → OB → ℝ := fun a y b =>
    if w a = 0 then (if b = b₀ then 1 else 0) else Q a b xb y / w a with hrdef
  have hwnn : ∀ a, 0 ≤ w a := fun a => Finset.sum_nonneg fun b _ => hnn _ _ _ _
  have hQr : ∀ a b y, Q a b xb y = w a * r a y b := by
    intro a b y
    by_cases h : w a = 0
    · rw [hrdef]
      simp only [h, if_true, zero_mul]
      have hs : ∑ b', Q a b' xb y = 0 := by rw [hw_indep]; exact h
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ => hnn _ _ _ _)).mp hs b
        (Finset.mem_univ _)
    · rw [hrdef]
      simp only [h, if_false]
      field_simp
  refine local_of_LHV w hwnn ?_ (fun a x => a (ι x)) r ?_ ?_ _ ?_
  · exact hnorm xb y₀
  · intro a y b
    rw [hrdef]
    dsimp only
    split_ifs with h h'
    · norm_num
    · norm_num
    · exact div_nonneg (hnn _ _ _ _) (hwnn a)
  · intro a y
    rw [hrdef]
    dsimp only
    split_ifs with h
    · simp
    · rw [← Finset.sum_div, hw_indep, div_self h]
  · intro a' b x y
    show P a' b (g x) y = _
    rw [← hxb x, ← hmarg (ι x) a' b y]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hQr a b y]
    by_cases h : a (ι x) = a'
    · rw [if_pos h, if_pos h.symm]
      ring
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
      ring

end InfoCausalityGW.PropA1

open InfoCausalityGW.PropA1

/-- **Proposition A1** (Convergence at finite level; arXiv:2610.06604v1, p. 13). In a Bell
scenario with `mA = |IA|`, `mB = |IB|` inputs, `GW_n = L` if `n + 1 ≥ min{mA, mB}` (A2). More
generally, every restriction of a behaviour in `GW_n` to at most `n + 1` inputs for either party
is local. -/
theorem solution {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB] :
    (∀ n : ℕ, min (Fintype.card IA) (Fintype.card IB) ≤ n + 1 →
      (GW n : Set (Behavior IA IB OA OB)) = LocalSet) ∧
    (∀ n : ℕ, ∀ P ∈ (GW n : Set (Behavior IA IB OA OB)),
      (∀ X' : Finset IA, X'.card ≤ n + 1 → restrictA P X' ∈ LocalSet) ∧
      (∀ Y' : Finset IB, Y'.card ≤ n + 1 → restrictB P Y' ∈ LocalSet)) := by
  refine ⟨fun n hn => ?_, fun n P hP => ⟨fun X' hX' => ?_, fun Y' hY' => ?_⟩⟩
  · apply Set.Subset.antisymm
    · intro P hP
      obtain ⟨⟨QA, hA⟩, ⟨QB, hB⟩⟩ := hP
      rcases min_le_iff.mp hn with h | h
      · obtain ⟨ι⟩ : Nonempty (IA ↪ Fin (n + 1)) :=
          Function.Embedding.nonempty_of_card_le (by simpa using h)
        exact core n P QA hA id ι ι.injective
      · obtain ⟨ι⟩ : Nonempty (IB ↪ Fin (n + 1)) :=
          Function.Embedding.nonempty_of_card_le (by simpa using h)
        have h2 := local_swap _ (core n P.swap QB hB id ι ι.injective)
        have heq : Behavior.swap (fun a b x y => P.swap a b (id x) y : Behavior IB IA OB OA) = P := by
          funext a b x y
          rfl
        rw [heq] at h2
        exact h2
    · exact (InfoCausalityGW.eq_A1).1 n
  · obtain ⟨⟨QA, hA⟩, _⟩ := hP
    obtain ⟨ι⟩ : Nonempty (↥X' ↪ Fin (n + 1)) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hX')
    exact core n P QA hA Subtype.val ι ι.injective
  · obtain ⟨_, ⟨QB, hB⟩⟩ := hP
    obtain ⟨ι⟩ : Nonempty (↥Y' ↪ Fin (n + 1)) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hY')
    have h2 := local_swap _ (core n P.swap QB hB Subtype.val ι ι.injective)
    have heq : Behavior.swap (fun a b x y => P.swap a b x.1 y : Behavior Y' IA OB OA) =
        restrictB P Y' := by
      funext a b x y
      rfl
    rw [heq] at h2
    exact h2
