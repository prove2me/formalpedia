-- Prove2me | solution 1 for ThreeSum.LightSignedFiniteTable.stores_ends
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:41:11.539351+00:00
-- url     : https://prove2.me/submissions/0374a094-b488-47cb-9d63-fb6f2cc472a4

import Definitions.hex_e6.hex_53.Def_Submission_ThreeSum_LightFiniteTable
import Definitions.hex_8d.hex_5a.Def_Submission_ThreeSum_LightSignedFiniteTable
import Theorems.hex_0d.hex_4d.Thm_Light_Ends_mono
import Theorems.hex_4f.hex_fd.Thm_Light_Ends_skip
import Theorems.hex_63.hex_c0.Thm_Light_Ends_storeTo
import Theorems.hex_c5.hex_33.Thm_Light_LocalsBut_update
import Theorems.hex_7f.hex_25.Thm_Light_Meets_mono
import Theorems.hex_7e.hex_a9.Thm_Light_SameOn_mono
import Theorems.hex_bb.hex_fa.Thm_Light_SameOn_refl
import Theorems.hex_91.hex_c9.Thm_Light_SameOutside2_refl
import Theorems.hex_f9.hex_af.Thm_Light_SameOutside_mono
import Theorems.hex_79.hex_26.Thm_Light_SameOutside_refl
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Definitions.hex_b6.hex_d7.Def_WeightedCache3SUM_Alias_3f3326597d4f4ccd
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero
set_option autoImplicit false
open ThreeSum ThreeSum.LightSignedFiniteTable
open Light
variable {lim : Limits} {P : Program} {d : ℕ}
namespace ThreeSum.LightSignedFiniteTable
theorem _root_.solution (xs : List ℤ) (base offset : ℕ) (μ : ℕ → ℤ) (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : base + offset + xs.length ≤ lim.space) (hvalues : ∀ x ∈ xs, |x| ≤ lim.word) :
    Ends lim P d (stores offset xs) ⟨frame [base], μ⟩ (7 * xs.length)
      (fun σ => σ.loc = frame [base] ∧ Seg σ.mem (base + offset) xs ∧ SameOutside μ σ.mem (base + offset) xs.length) :=
  by
  induction xs generalizing offset μ with
  | nil => exact Ends.skip ⟨rfl, Seg.nil, SameOutside.refl⟩
  | cons x xs
    ih =>
    have haddr : base + offset < lim.space := by simp only [List.length_cons] at hspace; omega
    have haddrWord : ((base + offset : ℕ) : ℤ) ≤ lim.word := by
      exact (show ((base + offset : ℕ) : ℤ) ≤ (lim.space : ℤ) by exact_mod_cast (Nat.le_of_lt haddr)).trans hw
    have hoffWord : (offset : ℤ) ≤ lim.word := by omega
    have hxWord := hvalues x (by simp)
    have hpos : (x.toNat : ℤ) ≤ lim.word := by have h := le_abs_self x; omega
    have hneg : ((-x).toNat : ℤ) ≤ lim.word := by have h := neg_le_abs x; omega
    have hx : (x.toNat : ℤ) - ((-x).toNat : ℤ) = x := Int.toNat_sub_toNat_neg x
    rw [stores]
    refine Ends.seq 7 (7 * xs.length) ?_ (by simp; omega)
    refine
      Ends.storeTo (base + offset) x ?_
        (by (
            (try have := _root_.Light.Std.space_le (by assumption))
            (try have := _root_.Light.Std.const_le (by assumption))
            simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, literal, haddrWord, hoffWord, hxWord, haddr,
                hpos, hneg, hx] <;>
              omega))
        (by
          first
          | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
                _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, literal]
              first
              | omega
              | (ring_nf; omega))
          | omega
          |
            (simp [literal] <;>
                first
                | omega
                | (ring_nf; omega)))
    · have hh :=
        ih (offset + 1) (Function.update μ (base + offset) x) (by simp only [List.length_cons] at hspace; omega)
          (fun y hy => hvalues y (by simp [hy]))
      apply hh.mono le_rfl
      rintro σ ⟨hloc, hseg, hsame⟩
      refine ⟨hloc, ?_, ?_⟩
      · rw [seg_cons]
        constructor
        · have ha := hsame (base + offset) (Or.inl (by omega))
          simpa using ha
        · simpa only [Nat.add_assoc] using hseg
      · intro a ha
        have houtside : a < base + (offset + 1) ∨ base + (offset + 1) + xs.length ≤ a := by
          simp only [List.length_cons] at ha; omega
        rw [hsame a houtside]
        exact Function.update_of_ne (by simp only [List.length_cons] at ha; omega) _ _
end ThreeSum.LightSignedFiniteTable
