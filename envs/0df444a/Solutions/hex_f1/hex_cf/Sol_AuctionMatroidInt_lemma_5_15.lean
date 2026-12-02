-- Prove2me | solution 1 for AuctionMatroidInt.lemma_5_15
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:09:59.762155+00:00
-- url     : https://prove2.me/submissions/8854c11b-002d-431d-a2b6-f39d04574cc1

import Mathlib
import Theorems.hex_92.hex_e1.Thm_AuctionMatroidInt_lemma_2_4_1
import Definitions.hex_55.hex_5d.Def_CombOpt_MatroidPolytope_IsMatroid
import Definitions.hex_ae.hex_23.Def_AuctionMatroidInt_Loopless
import Definitions.hex_ba.hex_dc.Def_AuctionMatroidInt_QueryTree
import Definitions.hex_0b.hex_ae.Def_AuctionMatroidInt_utility
import Definitions.hex_86.hex_c4.Def_AuctionMatroidInt_fundCircuitErase
import Theorems.hex_ce.hex_c0.Thm_AuctionMatroidInt_lemma_5_14
import Definitions.hex_38.hex_0b.Def_AuctionMatroidInt_IsMaxBase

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

/-- reindex the oracles of a query tree -/
def trel (g : ι → ι') : QueryTree ι α β → QueryTree ι' α β
  | .ret b => .ret b
  | .query i S k => .query (g i) S (fun b => trel g (k b))

lemma run_trel (g : ι → ι') (O : ι' → Finset α → Bool) (t : QueryTree ι α β) :
    (trel g t).run O = t.run (fun i => O (g i)) := by
  induction t with
  | ret b => rfl
  | query i S k ih => simp only [trel, QueryTree.run, ih]

lemma queries_trel (g : ι → ι') (O : ι' → Finset α → Bool) (t : QueryTree ι α β) :
    (trel g t).queries O = t.queries (fun i => O (g i)) := by
  induction t with
  | ret b => rfl
  | query i S k ih => simp only [trel, QueryTree.queries, ih]

end AuctionMatroidInt.Dev.Tree

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Tree

end AuctionMatroidInt
end

section
set_option autoImplicit false

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Tree

theorem chk_lemma_5_15 :
    ∃ C : ℝ, ∀ {α : Type} [Fintype α] [DecidableEq α] (ε : ℝ) (w : α → ℝ) (Xs : Finset α)
      (πs : α → ℝ) (Z Y : Finset α) (e : α) (qZ : α → ℝ), 0 < ε → ε < 1 → (∀ a, 0 < w a) →
      ∃ A : QueryTree (Fin 2) α (Option α), ∀ I : Fin 2 → Finset α → Prop,
        CombOpt.MatroidPolytope.IsMatroid (I 0) → CombOpt.MatroidPolytope.IsMatroid (I 1) →
        Loopless (I 0) → Loopless (I 1) → I 1 Xs →
        IsMaxBase (I 0) (utility ε w (I 1) Xs πs) Z → Y ⊆ Z → e ∉ Y →
        (∀ z ∈ Z, qZ z = utility ε w (I 1) Xs πs z) →
        (∀ e', A.run (indepOracle I) = some e' →
          e' ∈ Z \ Y ∧ I 0 (insert e (Z.erase e')) ∧
            utility ε w (I 1) Xs πs e' = utility ε w (I 1) Xs πs e) ∧
        (A.run (indepOracle I) = none →
          ¬ ∃ e' ∈ Z \ Y, I 0 (insert e (Z.erase e')) ∧
            utility ε w (I 1) Xs πs e' = utility ε w (I 1) Xs πs e) ∧
        (A.queries (indepOracle I) : ℝ) ≤ C * Real.log (Xs.card + Z.card + 2) := by
  classical
  obtain ⟨C₁, hC₁⟩ := AuctionMatroidInt.lemma_5_14
  obtain ⟨C₂, hC₂⟩ := AuctionMatroidInt.lemma_2_4_1
  refine ⟨max C₁ 0 + max C₂ 0, ?_⟩
  intro α _ _ ε w Xs πs Z Y e qZ hε hε1 hw
  have hlogpos : 0 < Real.log ((Xs.card : ℝ) + Z.card + 2) :=
    Real.log_pos (by have : (0 : ℝ) ≤ Xs.card := Nat.cast_nonneg _
                     have : (0 : ℝ) ≤ Z.card := Nat.cast_nonneg _
                     linarith)
  have hC0 : 0 ≤ (max C₁ 0 + max C₂ 0) * Real.log ((Xs.card : ℝ) + Z.card + 2) :=
    mul_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) hlogpos.le
  by_cases he : e ∈ Z
  · refine ⟨QueryTree.ret (some e), ?_⟩
    intro I hI0 hI1 hL0 hL1 hX hZ hYZ heY hq
    refine ⟨?_, ?_, ?_⟩
    · intro e' h
      simp only [QueryTree.run, Option.some.injEq] at h
      subst h
      refine ⟨Finset.mem_sdiff.mpr ⟨he, heY⟩, ?_, rfl⟩
      rw [Finset.insert_erase he]; exact hZ.1.2.1
    · intro h; simp [QueryTree.run] at h
    · simpa [QueryTree.queries] using hC0
  · have key : ∀ T : Finset α, ∃ A₂ : QueryTree Unit α (Option α), T ⊆ Z →
        ∀ I : Finset α → Prop, CombOpt.MatroidPolytope.IsMatroid I → I Z →
        (∀ u, A₂.run (indepOracle fun _ => I) = some u →
          u ∈ T ∧ I ((insert e Z).erase u) ∧
            ∀ u' ∈ T, I ((insert e Z).erase u') → (fun _ : α => (0 : ℝ)) u ≤ (fun _ : α => (0 : ℝ)) u') ∧
        (A₂.run (indepOracle fun _ => I) = none → ∀ u ∈ T, ¬ I ((insert e Z).erase u)) ∧
        (A₂.queries (indepOracle fun _ => I) : ℝ) ≤ C₂ * Real.log (T.card + 2) := by
      intro T
      by_cases hTZ : T ⊆ Z
      · obtain ⟨A₂, hA₂⟩ := hC₂ (fun _ => (0 : ℝ)) Z T e hTZ he
        exact ⟨A₂, fun _ I hI hZI => hA₂ I hI hZI⟩
      · exact ⟨QueryTree.ret none, fun h => absurd h hTZ⟩
    choose A₂ hA₂ using key
    obtain ⟨A₁, hA₁⟩ := hC₁ ε w Xs πs e hε hε1 hw
    refine ⟨tbind (trel (fun _ => (1 : Fin 2)) A₁) (fun p =>
      trel (fun _ => (0 : Fin 2)) (A₂ ((Z \ Y).filter (fun e' => qZ e' = roundUp ε (w e - p))))), ?_⟩
    intro I hI0 hI1 hL0 hL1 hX hZ hYZ heY hq
    have hO1 : (fun i : Unit => indepOracle I ((fun _ : Unit => (1 : Fin 2)) i)) =
        indepOracle fun _ : Unit => I 1 := rfl
    have hO0 : (fun i : Unit => indepOracle I ((fun _ : Unit => (0 : Fin 2)) i)) =
        indepOracle fun _ : Unit => I 0 := rfl
    obtain ⟨hp, hqA⟩ := hA₁ (I 1) hI1 hL1 hX
    set p := A₁.run (indepOracle fun _ => I 1) with hpdef
    set T := (Z \ Y).filter (fun e' => qZ e' = roundUp ε (w e - p)) with hT
    have hTZ : T ⊆ Z := fun x hx =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
    have hqe : roundUp ε (w e - p) = utility ε w (I 1) Xs πs e := by
      unfold utility; rw [hp]
    obtain ⟨s1, s2, s3⟩ := hA₂ T hTZ (I 0) hI0 hZ.1.2.1
    have hrun : (tbind (trel (fun _ => (1 : Fin 2)) A₁) (fun p =>
        trel (fun _ => (0 : Fin 2)) (A₂ ((Z \ Y).filter
          (fun e' => qZ e' = roundUp ε (w e - p)))))).run (indepOracle I) =
        (A₂ T).run (indepOracle fun _ : Unit => I 0) := by
      rw [run_tbind, run_trel, run_trel, hO1, hO0]
    have hEq : ∀ u ∈ Z, (insert e Z).erase u = insert e (Z.erase u) := fun u hu =>
      Finset.erase_insert_of_ne (by rintro rfl; exact he hu)
    refine ⟨?_, ?_, ?_⟩
    · intro e' h
      rw [hrun] at h
      obtain ⟨u1, u2, -⟩ := s1 e' h
      have hu := Finset.mem_filter.mp u1
      have hu' := Finset.mem_sdiff.mp hu.1
      refine ⟨hu.1, ?_, ?_⟩
      · rw [← hEq e' hu'.1]; exact u2
      · rw [← hqe, ← hu.2, hq e' hu'.1]
    · intro h
      rw [hrun] at h
      rintro ⟨e', he', hI, hu⟩
      apply s2 h e'
      · refine Finset.mem_filter.mpr ⟨he', ?_⟩
        rw [hqe, ← hu]
        exact (hq e' (Finset.mem_sdiff.mp he').1)
      · rw [hEq e' (Finset.mem_sdiff.mp he').1]; exact hI
    · have hrun1 : QueryTree.run (indepOracle I) (trel (fun _ => (1 : Fin 2)) A₁) = p := by
        rw [run_trel, hO1]
      rw [queries_tbind, queries_trel, queries_trel, hO1, hO0, hrun1]
      push_cast
      have hm1 : Real.log ((Xs.card : ℝ) + 2) ≤ Real.log ((Xs.card : ℝ) + Z.card + 2) :=
        Real.log_le_log (by have : (0 : ℝ) ≤ Xs.card := Nat.cast_nonneg _; linarith)
          (by have : (0 : ℝ) ≤ Z.card := Nat.cast_nonneg _; linarith)
      have hTc : (T.card : ℝ) ≤ Z.card := by exact_mod_cast Finset.card_le_card hTZ
      have hm2 : Real.log ((T.card : ℝ) + 2) ≤ Real.log ((Xs.card : ℝ) + Z.card + 2) :=
        Real.log_le_log (by have : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _; linarith)
          (by have : (0 : ℝ) ≤ Xs.card := Nat.cast_nonneg _; linarith)
      have hl1 : 0 ≤ Real.log ((Xs.card : ℝ) + 2) :=
        Real.log_nonneg (by have : (0 : ℝ) ≤ Xs.card := Nat.cast_nonneg _; linarith)
      have hl2 : 0 ≤ Real.log ((T.card : ℝ) + 2) :=
        Real.log_nonneg (by have : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _; linarith)
      have e1 : C₁ * Real.log ((Xs.card : ℝ) + 2) ≤
          max C₁ 0 * Real.log ((Xs.card : ℝ) + Z.card + 2) :=
        calc C₁ * Real.log ((Xs.card : ℝ) + 2) ≤ max C₁ 0 * Real.log ((Xs.card : ℝ) + 2) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hl1
          _ ≤ _ := mul_le_mul_of_nonneg_left hm1 (le_max_right _ _)
      have e2 : C₂ * Real.log ((T.card : ℝ) + 2) ≤
          max C₂ 0 * Real.log ((Xs.card : ℝ) + Z.card + 2) :=
        calc C₂ * Real.log ((T.card : ℝ) + 2) ≤ max C₂ 0 * Real.log ((T.card : ℝ) + 2) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hl2
          _ ≤ _ := mul_le_mul_of_nonneg_left hm2 (le_max_right _ _)
      nlinarith [hqA, s3]

end AuctionMatroidInt
end

theorem solution : type_of% @AuctionMatroidInt.chk_lemma_5_15 := @AuctionMatroidInt.chk_lemma_5_15
