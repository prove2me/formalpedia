-- Prove2me | Theorems.hex_0b.hex_aa.Thm_MixedPB_proposition_7_mes_style_violation_after_greedy
-- name    : MixedPB.proposition_7_mes_style_violation_after_greedy
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:51.848488+00:00
-- url     : https://prove2.me/theorems/0baa40f8-32f1-5f48-8dc3-341c827ccf18
-- title:
--   Proposition 7 (corrected: Table 4 supporter range) — MES-Style violates EJRk after Greedy
-- statement:
--   For every $k\ge1$, the exact 100-voter construction makes Greedy (tie-breaking in favor of large projects) followed by MES MES-Style violate half-budget EJRk, for every MES-Style order.
--
--   Differences from the source:
--   - correction: Table 4's caption restricts type-2 supporters to $\{1,\ldots,40\}$ → every 10-subset of $\{1,\ldots,50\}$; reason: the surrounding text and proof require the order-dependent set $N^*$ to have type-2 projects.
--   - encoding: $\lambda=\lceil k/4\rceil$ and project families → `(k+3)/4` and finite indexed constructors; reason: exact natural-number ceiling and identical supports/costs.
-- source:
--   arXiv:2606.23320v2, Proposition 7, PDF p. 28

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle

set_option autoImplicit false

noncomputable section

namespace MixedPB

attribute [local instance] Classical.propDecidable

def prop7Lambda (k : ℕ) : ℕ := (k + 3) / 4

abbrev TenSet := {S : Finset (Fin 50) // S.card = 10}
abbrev FortySet := {S : Finset (Fin 50) // S.card = 40}

inductive Prop7Project (k : ℕ)
  | type1 : Fin 50 → Prop7Project k
  | type2 : TenSet → Fin (5 * prop7Lambda k) → Prop7Project k
  | type3 : FortySet → Fin (40 * prop7Lambda k) → Prop7Project k
  | type4 : Prop7Project k
  deriving DecidableEq, Fintype

def prop7Cost (k : ℕ) : Prop7Project k → ℝ
  | .type1 _ => 1
  | .type2 _ _ => 1 / (prop7Lambda k : ℝ)
  | .type3 _ _ => 39 / (40 * prop7Lambda k : ℝ)
  | .type4 => 11

def prop7Approvals (k : ℕ) (i : Fin 100) : Finset (Prop7Project k) :=
  Finset.univ.filter fun p => match p with
    | .type1 j => i.val = j.val ∨ 61 ≤ i.val
    | .type2 S _ => ∃ h : i.val < 50, (⟨i.val, h⟩ : Fin 50) ∈ S.1
    | .type3 S _ => ∃ h : i.val < 50, (⟨i.val, h⟩ : Fin 50) ∈ S.1
    | .type4 => 50 ≤ i.val ∧ i.val ≤ 60

def prop7Preselected (k : ℕ) : Finset (Prop7Project k) :=
  Finset.univ.filter fun p => match p with | .type1 _ => True | _ => False

/-- Proposition 7, PDFs 28–30.  Type-2 projects range over every 10-subset of
`{1,…,50}` (the text, correcting Table 4's caption).  Greedy breaks ties in favor of
large projects, as printed.  The conclusion is uniform over every MES-Style ordering. -/
theorem proposition_7_mes_style_violation_after_greedy
    (k : ℕ) (hk : 0 < k) :
    ∃ (I : Instance 100 (Prop7Project k)) (GreedyOut : Finset (Prop7Project k)),
      I.budget = 100 ∧ I.cost = prop7Cost k ∧ I.approvals = prop7Approvals k ∧
      GreedyOut = prop7Preselected k ∧
      IsLargeTieGreedyOutcome I 50 ∅ GreedyOut ∧
      (∀ π b : Fin 100 → ℝ,
        IsMESStylePayment I 100 GreedyOut π →
        IsPreallocationProfile I GreedyOut (1 / 2) π b →
          ∃ Pstar, IsCostMESOutcome I GreedyOut b Pstar ∧
            ¬ EJRk I (1 / 2) k Pstar) := by sorry

end MixedPB
