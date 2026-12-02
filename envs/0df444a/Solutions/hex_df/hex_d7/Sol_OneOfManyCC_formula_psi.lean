-- Prove2me | solution 1 for OneOfManyCC.formula_psi
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:46:32.147285+00:00
-- url     : https://prove2.me/submissions/9099b167-5fa5-4804-a170-45384d94fb24

import Mathlib
import Definitions.hex_ab.hex_2b.Def_OneOfManyCC_CC
import Definitions.hex_35.hex_f0.Def_OneOfManyCC_OneOut
import Definitions.hex_6b.hex_cf.Def_OneOfManyCC_Formula
import Definitions.hex_cb.hex_4a.Def_OneOfManyCC_rectFn
import Theorems.hex_9d.hex_61.Thm_OneOfManyCC_lemma_3_7
import Theorems.hex_d8.hex_22.Thm_OneOfManyCC_covering_distribution

section
namespace OneOfManyCC
namespace Dev.Prot

open Protocol

/-- Relabel a protocol: precompose inputs, postcompose outputs. -/
def pmap {A B O A' B' O' : Type} (e : A → A') (e' : B → B') (h : O' → O) :
    Protocol A' B' O' → Protocol A B O
  | Protocol.leaf o => Protocol.leaf (h o)
  | Protocol.alice f p₀ p₁ => Protocol.alice (f ∘ e) (pmap e e' h p₀) (pmap e e' h p₁)
  | Protocol.bob g p₀ p₁ => Protocol.bob (g ∘ e') (pmap e e' h p₀) (pmap e e' h p₁)

theorem pmap_eval {A B O A' B' O' : Type} (e : A → A') (e' : B → B') (h : O' → O)
    (P : Protocol A' B' O') (x : A) (y : B) :
    (pmap e e' h P).eval x y = h (P.eval (e x) (e' y)) := by
  induction P with
  | leaf o => rfl
  | alice f p₀ p₁ ih₀ ih₁ =>
    simp only [pmap, Protocol.eval, Function.comp]
    split_ifs <;> simp_all
  | bob g p₀ p₁ ih₀ ih₁ =>
    simp only [pmap, Protocol.eval, Function.comp]
    split_ifs <;> simp_all

theorem pmap_depth {A B O A' B' O' : Type} (e : A → A') (e' : B → B') (h : O' → O)
    (P : Protocol A' B' O') : (pmap e e' h P).depth = P.depth := by
  induction P with
  | leaf o => rfl
  | alice f p₀ p₁ ih₀ ih₁ => simp [pmap, Protocol.depth, ih₀, ih₁]
  | bob g p₀ p₁ ih₀ ih₁ => simp [pmap, Protocol.depth, ih₀, ih₁]

def chainB {A B O : Type} [DecidableEq B] (o₀ : O) (oB : B → O) : List B → Protocol A B O
  | [] => Protocol.leaf o₀
  | b :: l => Protocol.bob (fun y => decide (y = b)) (chainB o₀ oB l) (Protocol.leaf (oB b))

theorem chainB_eval {A B O : Type} [DecidableEq B] (o₀ : O) (oB : B → O) (x : A) :
    ∀ (l : List B) (y : B), y ∈ l → (chainB (A := A) o₀ oB l).eval x y = oB y := by
  intro l
  induction l with
  | nil => intro y hy; simp at hy
  | cons b l ih =>
    intro y hy
    by_cases h : y = b
    · subst h; simp [chainB, Protocol.eval]
    · have : y ∈ l := by simpa [h] using hy
      simp [chainB, Protocol.eval, h, ih y this]

def chainA {A B O : Type} [DecidableEq A] (o₀ : O) (sub : A → Protocol A B O) : List A →
    Protocol A B O
  | [] => Protocol.leaf o₀
  | a :: l => Protocol.alice (fun x => decide (x = a)) (chainA o₀ sub l) (sub a)

theorem chainA_eval {A B O : Type} [DecidableEq A] (o₀ : O) (sub : A → Protocol A B O) (y : B) :
    ∀ (l : List A) (x : A), x ∈ l → (chainA o₀ sub l).eval x y = (sub x).eval x y := by
  intro l
  induction l with
  | nil => intro y hy; simp at hy
  | cons b l ih =>
    intro x hx
    by_cases h : x = b
    · subst h; simp [chainA, Protocol.eval]
    · have : x ∈ l := by simpa [h] using hx
      simp [chainA, Protocol.eval, h, ih x this]

theorem exists_protocol {A B O : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (R : A → B → O → Prop) (hR : IsTotal R) :
    ∃ P : Protocol A B O, P.SolvesOn R Set.univ Set.univ := by
  classical
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  obtain ⟨o₀, -⟩ := hR a₀ b₀
  refine ⟨chainA o₀ (fun a => chainB o₀ (fun b => Classical.choose (hR a b))
    (Finset.univ : Finset B).toList) (Finset.univ : Finset A).toList, ?_⟩
  intro x _ y _
  rw [chainA_eval _ _ _ _ x (by simp), chainB_eval _ _ _ _ y (by simp)]
  exact Classical.choose_spec (hR x y)

theorem exists_opt {A B O : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (R : A → B → O → Prop) (hR : IsTotal R) :
    ∃ P : Protocol A B O, P.SolvesOn R Set.univ Set.univ ∧ P.depth = CC R := by
  obtain ⟨P, hP⟩ := exists_protocol R hR
  have hne : {d | ∃ P : Protocol A B O, P.SolvesOn R Set.univ Set.univ ∧ P.depth = d}.Nonempty :=
    ⟨P.depth, P, hP, rfl⟩
  exact Nat.sInf_mem hne

/-- Totality of `OneOut k R` for `1 ≤ k`. -/
theorem oneOut_total {A B O : Type} (R : A → B → O → Prop) (hR : IsTotal R) (k : ℕ) (hk : 1 ≤ k) :
    IsTotal (OneOut k R) := by
  intro X Y
  obtain ⟨o, ho⟩ := hR (X ⟨0, hk⟩) (Y ⟨0, hk⟩)
  exact ⟨(⟨0, hk⟩, o), ho⟩

end Dev.Prot

namespace Dev.Prot

def Formula.map {L L' : Type} (g : L → L') : Formula L → Formula L'
  | Formula.leaf l => Formula.leaf (g l)
  | Formula.and φ ψ => Formula.and (Formula.map g φ) (Formula.map g ψ)
  | Formula.or φ ψ => Formula.or (Formula.map g φ) (Formula.map g ψ)

theorem Formula.map_depth {L L' : Type} (g : L → L') (φ : Formula L) :
    (Formula.map g φ).depth = φ.depth := by
  induction φ with
  | leaf l => rfl
  | and φ ψ ih₁ ih₂ => simp [Formula.map, Formula.depth, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [Formula.map, Formula.depth, ih₁, ih₂]

theorem Formula.map_eval {L L' Z : Type} (g : L → L') (v : L' → Z → Bool) (φ : Formula L) (z : Z) :
    (Formula.map g φ).eval v z = φ.eval (fun l => v (g l)) z := by
  induction φ with
  | leaf l => rfl
  | and φ ψ ih₁ ih₂ => simp [Formula.map, Formula.eval, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [Formula.map, Formula.eval, ih₁, ih₂]

end Dev.Prot
end OneOfManyCC
end

section
namespace OneOfManyCC
namespace Dev.Psi

theorem solvable_one {A B O : Type} [Fintype A] [Fintype B] [Fintype O] [Nonempty A] [Nonempty B]
    (R : A → B → O → Prop) (hR : IsTotal R) : Solvable 1 R Set.univ Set.univ := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  haveI : Nonempty (Fin 1 ↪ A) := ⟨⟨fun _ => a₀, fun i j _ => Subsingleton.elim i j⟩⟩
  haveI : Nonempty (Fin 1 ↪ B) := ⟨⟨fun _ => b₀, fun i j _ => Subsingleton.elim i j⟩⟩
  obtain ⟨P', hP', hd⟩ := Dev.Prot.exists_opt (OneOut 1 R) (Dev.Prot.oneOut_total R hR 1 le_rfl)
  let eA : A → (Fin 1 ↪ A) := fun x => ⟨fun _ => x, fun i j _ => Subsingleton.elim i j⟩
  let eB : B → (Fin 1 ↪ B) := fun y => ⟨fun _ => y, fun i j _ => Subsingleton.elim i j⟩
  refine ⟨Dev.Prot.pmap eA eB Prod.snd P', ?_, ?_⟩
  · rw [Dev.Prot.pmap_depth, hd]; exact le_max_left _ _
  · intro x _ y _
    rw [Dev.Prot.pmap_eval]
    exact hP' (eA x) (Set.mem_univ _) (eB y) (Set.mem_univ _)

end Dev.Psi

theorem chk_formula_psi :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B O : Type) [Fintype A] [Fintype B] [Fintype O]
      (R : A → B → O → Prop), IsTotal R →
      ∀ (n k : ℕ), Fintype.card A ≤ 2 ^ n → Fintype.card B ≤ 2 ^ n →
        1 ≤ k → k ≤ min (Fintype.card A) (Fintype.card B) →
        ∃ Ψ : Formula (SolvableRect k R),
          (Ψ.depth : ℝ) ≤ C * (Real.logb 2 k + Real.logb 2 n) ∧
          (∀ x : A, Ψ.eval rectFn (Sum.inl x) = false) ∧
          (∀ y : B, Ψ.eval rectFn (Sum.inr y) = true) := by
  classical
  obtain ⟨C₀, hC₀, h37⟩ := OneOfManyCC.lemma_3_7
  refine ⟨5 * C₀, by positivity, ?_⟩
  intro A B O _ _ _ R hR n k hA hB hk1 hk
  have hkA : 1 ≤ Fintype.card A := hk1.trans (hk.trans (min_le_left _ _))
  have hkB : 1 ≤ Fintype.card B := hk1.trans (hk.trans (min_le_right _ _))
  haveI : Nonempty A := Fintype.card_pos_iff.mp hkA
  haveI : Nonempty B := Fintype.card_pos_iff.mp hkB
  have hlogn : 0 ≤ Real.logb 2 (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact Real.logb_nonneg one_lt_two (by exact_mod_cast h)
  by_cases hk1' : k = 1
  · subst hk1'
    refine ⟨Formula.leaf (Subtype.mk (Set.univ, Set.univ) (Dev.Psi.solvable_one R hR)), ?_, ?_, ?_⟩
    · simp only [Formula.depth, Nat.cast_zero, Nat.cast_one, Real.logb_one, zero_add]
      exact mul_nonneg (by positivity) hlogn
    · intro x; simp [Formula.eval, rectFn]
    · intro y; simp [Formula.eval, rectFn]
  have hk2 : 2 ≤ k := by omega
  have hn1 : 1 ≤ n := by
    by_contra hn
    have : n = 0 := by omega
    subst this
    simp at hA
    omega
  obtain ⟨Λ, hΛ, hx, hy⟩ := OneOfManyCC.covering_distribution R hR k hk1 hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hεle : (k : ℝ)⁻¹ ^ 2 ≤ 1 := by
    have h1 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hkr
    have h2 : (0 : ℝ) ≤ (k : ℝ)⁻¹ := by positivity
    nlinarith
  let f : A ⊕ B → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let F : Set (A ⊕ B → Bool) := Set.range (rectFn (R := R) (k := k))
  obtain ⟨Hstar, hdepth, heval⟩ := h37 (A ⊕ B) f F ((k : ℝ)⁻¹ ^ 2 / 4) 0 (SolvableRect k R) Λ
    (fun r => Formula.leaf (⟨rectFn r, r, rfl⟩ : F))
    (by positivity) (by linarith) hΛ (fun _ => le_rfl) (by
      intro z
      rcases z with x | y
      · have hset : {i : SolvableRect k R | (Formula.leaf (⟨rectFn i, i, rfl⟩ : F)).eval
            (fun l => l.1) (Sum.inl x) = f (Sum.inl x)} = {r | x ∈ r.1.1} := by
          ext r; simp [Formula.eval, rectFn, f]
        rw [hset]
        have := hx x
        linarith
      · have hset : {i : SolvableRect k R | (Formula.leaf (⟨rectFn i, i, rfl⟩ : F)).eval
            (fun l => l.1) (Sum.inr y) = f (Sum.inr y)} = {r | y ∈ r.1.2} := by
          ext r; simp [Formula.eval, rectFn, f]
        rw [hset]
        have := hy y
        linarith)
  let g : F → SolvableRect k R := fun l => Classical.choose l.2
  have hg : ∀ l : F, rectFn (g l) = l.1 := fun l => Classical.choose_spec l.2
  refine ⟨Dev.Prot.Formula.map g Hstar, ?_, ?_, ?_⟩
  · rw [Dev.Prot.Formula.map_depth]
    refine hdepth.trans ?_
    -- arithmetic
    have hL : 1 ≤ Real.logb 2 (k : ℝ) := by
      have := Real.logb_le_logb_of_le one_lt_two (by norm_num) (show (2:ℝ) ≤ k by exact_mod_cast hk2)
      simpa using this
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4:ℝ) = 2 ^ (2:ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
      norm_num
    have h1e : Real.logb 2 (1 / ((k : ℝ)⁻¹ ^ 2 / 4)) = 2 + 2 * Real.logb 2 k := by
      have : 1 / ((k : ℝ)⁻¹ ^ 2 / 4) = 4 * (k : ℝ) ^ 2 := by field_simp
      rw [this, Real.logb_mul (by norm_num) (by positivity), h4, Real.logb_pow]
      push_cast; ring
    have hN : Fintype.card (A ⊕ B) ≤ 2 ^ (n + 1) := by
      rw [Fintype.card_sum, pow_succ]; omega
    have hN2 : 2 ≤ Fintype.card (A ⊕ B) := by rw [Fintype.card_sum]; omega
    have hNr : (2 : ℝ) ≤ (Fintype.card (A ⊕ B) : ℝ) := by exact_mod_cast hN2
    have hlN1 : 1 ≤ Real.logb 2 (Fintype.card (A ⊕ B) : ℝ) := by
      have := Real.logb_le_logb_of_le one_lt_two (by norm_num) hNr
      simpa using this
    have hlN2 : Real.logb 2 (Fintype.card (A ⊕ B) : ℝ) ≤ (n : ℝ) + 1 := by
      have h := Real.logb_le_logb_of_le one_lt_two (by linarith) (show (Fintype.card (A ⊕ B) : ℝ) ≤ 2 ^ (n + 1) by exact_mod_cast hN)
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two] at h
      push_cast at h
      linarith
    have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hll : Real.logb 2 (Real.logb 2 (Fintype.card (A ⊕ B) : ℝ)) ≤ 1 + Real.logb 2 n := by
      have h := Real.logb_le_logb_of_le one_lt_two (by linarith) (hlN2.trans (by linarith : (n:ℝ) + 1 ≤ 2 * n))
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one one_lt_two] at h
      exact h
    simp only [Nat.cast_zero, zero_add]
    rw [h1e]
    nlinarith [mul_le_mul_of_nonneg_left (show 2 + 2 * Real.logb 2 (k : ℝ) + Real.logb 2 (Real.logb 2 (Fintype.card (A ⊕ B) : ℝ)) ≤ 5 * (Real.logb 2 k + Real.logb 2 n) by linarith) hC₀.le]
  · intro x
    rw [Dev.Prot.Formula.map_eval]
    have := heval (Sum.inl x)
    simp only [f, Sum.elim_inl] at this
    simpa [hg] using this
  · intro y
    rw [Dev.Prot.Formula.map_eval]
    have := heval (Sum.inr y)
    simp only [f, Sum.elim_inr] at this
    simpa [hg] using this

end OneOfManyCC
end

theorem solution : type_of% @OneOfManyCC.chk_formula_psi := @OneOfManyCC.chk_formula_psi
