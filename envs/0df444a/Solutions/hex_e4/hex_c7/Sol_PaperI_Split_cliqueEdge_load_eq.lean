-- Prove2me | solution 1 for PaperI.Split.cliqueEdge_load_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:52:49.339299+00:00
-- url     : https://prove2.me/submissions/fca72023-003d-4462-9841-33999651413f

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_af.hex_15.Thm_PaperI_Split_lambdaE_mul_kappa
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution (e : CliqueEdge G) :
    (∑ T ∈ Finset.univ.filter (fun T => edgeMem G (Sum.inl e) T), w1 G T)
      = min (kappa G e) 1 := by
  set_option backward.isDefEq.respectTransparency false in
  -- By definition of `w1`, we can split the sum into clique-triangle and mixed-triangle parts.
  have h_split : ∑ T with G.edgeMem (Sum.inl e) T, G.w1 T = ∑ v ∈ Finset.univ.filter (fun v => e.val.1 ∈ G.N v ∧ e.val.2 ∈ G.N v), (G.lambdaE e) / (((G.N v).card : ℝ) - 1) := by
    rw [ Finset.sum_filter, Finset.sum_filter ];
    rw [ ← Finset.sum_subset ( Finset.subset_univ ( Finset.image ( fun v : { v : G.ι // ( e.val.1 ∈ G.N v ∧ e.val.2 ∈ G.N v ) } => Sum.inr ⟨ ( v.val, e.val.1, e.val.2 ), by
      exact e.2, by
      exact v.2 ⟩ ) Finset.univ ) ) ];
    · rw [ Finset.sum_image ] <;> simp +decide [ Finset.sum_ite ];
      · refine' Finset.sum_bij ( fun x hx => x ) _ _ _ _ <;> simp +decide [ Split.edgeMem ];
        unfold Split.w1; aesop;
      · intro v w; aesop;
    · rintro ( x | x ) <;> simp +decide [ Split.edgeMem ];
      · exact fun h => rfl;
      · grind;
  rw [ h_split, ← lambdaE_mul_kappa ];
  simp +decide [ div_eq_mul_inv, Finset.mul_sum _ _ _, Split.kappa ]
end PaperI.Split
