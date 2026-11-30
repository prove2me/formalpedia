-- Prove2me | solution 1 for ForestPersuasion.Symmetric.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:35.445353+00:00
-- url     : https://prove2.me/submissions/43d134c0-b6b0-4113-86f8-e469da391d0e

import Theorems.hex_26.hex_a4.Thm_ForestPersuasion_Symmetric_lemma_2
import Theorems.hex_65.hex_89.Thm_ForestPersuasion_Compact_feasible_iff_cfeas
import Theorems.hex_6b.hex_2a.Thm_ForestPersuasion_Compact_scheme_to_cfeas
import Theorems.hex_d4.hex_be.Thm_ForestPersuasion_Compact_cfeas_to_scheme
import Theorems.hex_0b.hex_21.Thm_ForestPersuasion_Compact_lp_value_computable

open scoped NNReal ENNReal
open ForestPersuasion.Symmetric ForestPersuasion.Compact

namespace ForestPersuasion.MainAux

/-- Assemble a point of the integer LP from its readable components. -/
def assemble {n : ℕ} (val : ℝ)
    (W : Fin (n + 1) → Fin (n + 1) → St n → Fin (n + 1) → ℝ)
    (Y : Fin (n + 1) → Fin n → St n → Fin (n + 1) → St n → ℝ) : Var n → ℝ :=
  Sum.elim (fun _ => val) (Sum.elim (fun w => W w.1 w.2.1 w.2.2.1 w.2.2.2)
    (fun y => Y y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2))

theorem utility_monotone (I : Instance) : MonotoneUtility I.utility := by
  intro S T hST
  unfold Instance.utility symmetricUtility
  have hc : S.card ≤ T.card := Finset.card_le_card hST
  have hm := I.property.2.2
  have : I.val.senderUtility ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩ ≤
      I.val.senderUtility ⟨T.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ T)⟩ :=
    hm (Fin.mk_le_mk.mpr hc)
  show ((I.val.senderUtility _ : ℝ)) ≤ ((I.val.senderUtility _ : ℝ))
  exact_mod_cast this

/-- The trivial scheme sending one fixed signal. -/
noncomputable def trivialScheme (n : ℕ) : Scheme n Unit := fun _ => PMF.pure (fun _ => ())

/-- Every scheme value is the objective of some feasible point of the integer LP, after
discretization. -/
theorem exists_feasible_ge (I : Instance) {M : Type} (σ : Scheme I.val.n M) :
    ∃ x, Feasible I.val x ∧ value I.val.model I.utility σ ≤ x vVal := by
  obtain ⟨M', σ', hgrid, hle⟩ :=
    lemma_2 I.val.model I.property.1 I.utility (utility_monotone I) σ
  obtain ⟨W, Y, hC⟩ := scheme_to_cfeas I σ' hgrid
  refine ⟨assemble (value I.val.model I.utility σ') W Y, ?_, ?_⟩
  · exact (feasible_iff_cfeas I _).mpr hC
  · exact hle

theorem sum_root_mass (I : Instance) (val : ℝ)
    (W : Fin (I.val.n + 1) → Fin (I.val.n + 1) → St I.val.n → Fin (I.val.n + 1) → ℝ)
    (Y : Fin (I.val.n + 1) → Fin I.val.n → St I.val.n → Fin (I.val.n + 1) → St I.val.n → ℝ)
    (h : CFeas I.val val W Y) :
    ∑ a : St I.val.n, W (Fin.last I.val.n) 0 a 0 = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hgrid, h1, h0, -⟩ := h
  rw [Fintype.sum_prod_type,
    Fin.sum_univ_succ (f := fun g : Fin (I.val.n + 2) => ∑ κ, W (Fin.last I.val.n) 0 (g, κ) 0),
    Fin.sum_univ_succ (f := fun g : Fin (I.val.n + 1) => ∑ κ, W (Fin.last I.val.n) 0 (g.succ, κ) 0)]
  have hrest : ∑ g : Fin I.val.n, ∑ κ, W (Fin.last I.val.n) 0 (g.succ.succ, κ) 0 = 0 := by
    apply Finset.sum_eq_zero
    intro g _
    apply Finset.sum_eq_zero
    intro κ _
    apply hgrid
    simp
  rw [hrest]
  have e1 : (Fin.succ (0 : Fin (I.val.n + 1)) : Fin (I.val.n + 2)) = 1 := rfl
  simp only [e1]
  rw [h0, h1]
  ring

theorem cfeas_val_le (I : Instance) (val : ℝ)
    (W : Fin (I.val.n + 1) → Fin (I.val.n + 1) → St I.val.n → Fin (I.val.n + 1) → ℝ)
    (Y : Fin (I.val.n + 1) → Fin I.val.n → St I.val.n → Fin (I.val.n + 1) → St I.val.n → ℝ)
    (h : CFeas I.val val W Y) :
    val ≤ ∑ k, ((I.val.senderUtility k : ℚ) : ℝ) := by
  have hmass := sum_root_mass I val W Y h
  obtain ⟨-, hW, -, -, -, -, -, -, -, -, -, -, -, -, hval⟩ := h
  rw [hval]
  calc ∑ a : St I.val.n, ((I.val.senderUtility a.2 : ℚ) : ℝ) * W (Fin.last I.val.n) 0 a 0
      ≤ ∑ a : St I.val.n, (∑ k, ((I.val.senderUtility k : ℚ) : ℝ)) * W (Fin.last I.val.n) 0 a 0 := by
        apply Finset.sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_right _ (hW _ _ _ _)
        have hnn : ∀ k, (0 : ℝ) ≤ ((I.val.senderUtility k : ℚ) : ℝ) := fun k => by
          exact_mod_cast I.property.2.1 k
        exact Finset.single_le_sum (f := fun k => ((I.val.senderUtility k : ℚ) : ℝ))
          (fun k _ => hnn k) (Finset.mem_univ a.2)
    _ = ∑ k, ((I.val.senderUtility k : ℚ) : ℝ) := by
        rw [← Finset.mul_sum, hmass, mul_one]

end ForestPersuasion.MainAux

open ForestPersuasion.MainAux in
theorem solution :
    ∃ g : Instance → ℚ,
      Nonempty (Turing.TM2ComputableInPolyTime encodeInstance encodeRat g) ∧
      ∀ I : Instance,
        (attainableValues I.val.model I.utility).Nonempty ∧
        BddAbove (attainableValues I.val.model I.utility) ∧
        (g I : ℝ) = Vstar I.val.model I.utility := by
  obtain ⟨g, hg, hopt⟩ := lp_value_computable
  refine ⟨g, hg, fun I => ?_⟩
  have hfeas : ∃ x, Feasible I.val x := by
    obtain ⟨x, hx, -⟩ := exists_feasible_ge I (trivialScheme I.val.n)
    exact ⟨x, hx⟩
  have hbdd : ∃ C : ℝ, ∀ x, Feasible I.val x → x vVal ≤ C := by
    refine ⟨∑ k, ((I.val.senderUtility k : ℚ) : ℝ), fun x hx => ?_⟩
    exact cfeas_val_le I _ _ _ ((feasible_iff_cfeas I x).mp hx)
  have hG := hopt I hfeas hbdd
  have hgreat : IsGreatest (attainableValues I.val.model I.utility) (g I : ℝ) := by
    constructor
    · obtain ⟨x, hx, hxv⟩ := hG.1
      obtain ⟨M, σ, hσ⟩ := cfeas_to_scheme I _ _ _ ((feasible_iff_cfeas I x).mp hx)
      exact ⟨M, σ, hσ.trans hxv⟩
    · rintro v ⟨M, σ, rfl⟩
      obtain ⟨x, hx, hle⟩ := exists_feasible_ge I σ
      exact hle.trans (hG.2 ⟨x, hx, rfl⟩)
  exact ⟨⟨_, hgreat.1⟩, ⟨_, hgreat.2⟩, hgreat.csSup_eq.symm⟩
