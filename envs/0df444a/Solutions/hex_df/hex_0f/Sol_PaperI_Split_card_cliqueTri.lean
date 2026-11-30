-- Prove2me | solution 1 for PaperI.Split.card_cliqueTri
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:55:13.705166+00:00
-- url     : https://prove2.me/submissions/7245d390-b7da-401f-ad47-4f1445622e6c

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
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
theorem _root_.solution : Fintype.card (CliqueTri G) = Nat.choose G.p 3 := by
  convert Finset.card_powersetCard 3 ( Finset.univ : Finset ( Fin G.p ) ) using 1;
  · refine' Finset.card_bij _ _ _ _;
    use fun a _ => { a.val.1, a.val.2.1, a.val.2.2 };
    · grind;
    · simp +decide [ Finset.Subset.antisymm_iff, Finset.subset_iff ];
      grind;
    · intro b hb; rw [ Finset.mem_powersetCard ] at hb; obtain ⟨ a, b, c, hab, hbc, hac ⟩ := Finset.card_eq_three.mp hb.2; simp_all +decide [ Finset.ext_iff ] ;
      cases lt_or_gt_of_ne hab <;> cases lt_or_gt_of_ne hbc <;> cases lt_or_gt_of_ne hac.1 <;> first | exact ⟨ _, _, _, ⟨ by assumption, by assumption ⟩, by tauto ⟩ | skip;
      · grind +extAll;
      · grind;
      · exact ⟨ c, a, b, ⟨ by assumption, by assumption ⟩, by tauto ⟩;
      · exact ⟨ b, a, c, ⟨ by assumption, by assumption ⟩, by tauto ⟩;
  · rw [ Finset.card_univ, Fintype.card_fin ]
end PaperI.Split
