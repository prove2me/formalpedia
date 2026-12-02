-- Prove2me | solution 1 for AuctionMatroidInt.lemma_5_14
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:07:07.658993+00:00
-- url     : https://prove2.me/submissions/374768e0-f850-417b-9d95-f3630be43730

import Mathlib
import Theorems.hex_92.hex_e1.Thm_AuctionMatroidInt_lemma_2_4_1
import Definitions.hex_55.hex_5d.Def_CombOpt_MatroidPolytope_IsMatroid
import Definitions.hex_ae.hex_23.Def_AuctionMatroidInt_Loopless
import Definitions.hex_ba.hex_dc.Def_AuctionMatroidInt_QueryTree
import Definitions.hex_0b.hex_ae.Def_AuctionMatroidInt_utility
import Definitions.hex_86.hex_c4.Def_AuctionMatroidInt_fundCircuitErase

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Tree

open AuctionMatroidInt

variable {ι ι' α β γ : Type}

/-- sequential composition of query trees -/
def tbind : QueryTree ι α β → (β → QueryTree ι α γ) → QueryTree ι α γ
  | .ret b, f => f b
  | .query i S k, f => .query i S (fun b => tbind (k b) f)

lemma run_tbind (O : ι → Finset α → Bool) (t : QueryTree ι α β) (f : β → QueryTree ι α γ) :
    (tbind t f).run O = (f (t.run O)).run O := by
  induction t with
  | ret b => rfl
  | query i S k ih => simp only [tbind, QueryTree.run, ih]

lemma queries_tbind (O : ι → Finset α → Bool) (t : QueryTree ι α β)
    (f : β → QueryTree ι α γ) :
    (tbind t f).queries O = t.queries O + (f (t.run O)).queries O := by
  induction t with
  | ret b => simp [tbind, QueryTree.queries, QueryTree.run]
  | query i S k ih =>
    simp only [tbind, QueryTree.queries, QueryTree.run, ih]; omega

end AuctionMatroidInt.Dev.Tree

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Tree

theorem chk_lemma_5_14 :
    ∃ C : ℝ, ∀ {α : Type} [Fintype α] [DecidableEq α] (ε : ℝ) (w : α → ℝ) (X : Finset α)
      (π : α → ℝ) (e : α), 0 < ε → ε < 1 → (∀ a, 0 < w a) →
      ∃ A : QueryTree Unit α ℝ, ∀ I₂ : Finset α → Prop,
        CombOpt.MatroidPolytope.IsMatroid I₂ → Loopless I₂ → I₂ X →
        A.run (indepOracle fun _ => I₂) = price ε w I₂ X π e ∧
          (A.queries (indepOracle fun _ => I₂) : ℝ) ≤ C * Real.log (X.card + 2) := by
  classical
  obtain ⟨C₂, hC₂⟩ := AuctionMatroidInt.lemma_2_4_1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max C₂ 0 + 1 / Real.log 2, ?_⟩
  intro α _ _ ε w X π e hε hε1 hw
  have hlogX : Real.log 2 ≤ Real.log ((X.card : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by have : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _; linarith)
  have hone : (1 : ℝ) ≤ 1 / Real.log 2 * Real.log ((X.card : ℝ) + 2) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hl2]; linarith
  have hC0 : 0 ≤ (max C₂ 0 + 1 / Real.log 2) * Real.log ((X.card : ℝ) + 2) := by
    have : 0 < Real.log ((X.card : ℝ) + 2) := lt_of_lt_of_le hl2 hlogX
    have : 0 ≤ 1 / Real.log 2 := by positivity
    positivity
  by_cases he : e ∈ X
  · refine ⟨QueryTree.ret (π e), ?_⟩
    intro I hI hL hX
    refine ⟨?_, ?_⟩
    · simp [QueryTree.run, price, he]
    · simpa [QueryTree.queries] using hC0
  · obtain ⟨A₂, hA₂⟩ := hC₂ π X X e (Finset.Subset.refl _) he
    refine ⟨QueryTree.query () (insert e X) (fun b =>
      if b then QueryTree.ret (ε * w e) else
        tbind A₂ (fun o => QueryTree.ret (match o with
          | some u => π u + ε * w e
          | none => ε * w e))), ?_⟩
    intro I hI hL hX
    obtain ⟨h1, h2, h3⟩ := hA₂ I hI hX
    have hpr : price ε w I X π e = pbar I X π e + ε * w e := by
      unfold price; rw [if_neg he]
    by_cases hins : I (insert e X)
    · have hp : pbar I X π e = 0 := by
        unfold pbar; rw [if_neg he, if_pos hins]
      refine ⟨?_, ?_⟩
      · simp [QueryTree.run, indepOracle, hins, hpr, hp]
      · simp only [QueryTree.queries, QueryTree.run, indepOracle, hins, decide_true, if_true,
          Nat.zero_add, Nat.cast_one]
        have : (X.card : ℕ) = X.card := rfl
        calc (1 : ℝ) ≤ 1 / Real.log 2 * Real.log ((X.card : ℝ) + 2) := hone
          _ ≤ _ := by
            have hm : 0 ≤ Real.log ((X.card : ℝ) + 2) := le_trans hl2.le hlogX
            nlinarith [le_max_right C₂ 0]
    · refine ⟨?_, ?_⟩
      · simp only [QueryTree.run, indepOracle, hins, decide_false, Bool.false_eq_true, if_false,
          run_tbind]
        rcases hr : A₂.run (indepOracle fun _ => I) with _ | u
        · simp only [hr]
          have hno := h2 hr
          have hemp : ¬ (fundCircuitErase I X e).Nonempty := by
            rintro ⟨f, hf⟩
            exact hno f (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2
          have hp : pbar I X π e = 0 := by
            unfold pbar; rw [if_neg he, if_neg hins, dif_neg hemp]
          simp [QueryTree.run, hpr, hp]
        · simp only [hr]
          obtain ⟨hu1, hu2, hu3⟩ := h1 u hr
          have hmem : u ∈ fundCircuitErase I X e := Finset.mem_filter.mpr ⟨hu1, hu2⟩
          have hp : pbar I X π e = π u := by
            unfold pbar; rw [if_neg he, if_neg hins, dif_pos ⟨u, hmem⟩]
            apply le_antisymm
            · exact Finset.inf'_le _ hmem
            · apply Finset.le_inf'
              intro f hf
              exact hu3 f (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2
          simp [QueryTree.run, hpr, hp]
      · simp only [QueryTree.queries, indepOracle, hins, decide_false, Bool.false_eq_true,
          if_false, queries_tbind]
        have hq := h3
        simp only [QueryTree.queries, Nat.add_zero]
        push_cast
        have hm : 0 ≤ Real.log ((X.card : ℝ) + 2) := le_trans hl2.le hlogX
        have : max C₂ 0 * Real.log ((X.card : ℝ) + 2) ≥ C₂ * Real.log ((X.card : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hm
        nlinarith

end AuctionMatroidInt
end

theorem solution : type_of% @AuctionMatroidInt.chk_lemma_5_14 := @AuctionMatroidInt.chk_lemma_5_14
