-- Prove2me | solution 1 for Light.Merge.takeLeft
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:27:26.82353+00:00
-- url     : https://prove2.me/submissions/7205ab0b-1944-436d-b3fc-a9dbc5395e36

import Definitions.hex_6c.hex_66.Def_Submission_ThreeSumApsp_Lang_Lib_Seg
import Definitions.hex_97.hex_c7.Def_Submission_ThreeSumApsp_Lang_Tactics
import Definitions.hex_45.hex_d0.Def_Submission_ThreeSumApsp_Lang_Lib_Merge
import Theorems.hex_c5.hex_33.Thm_Light_LocalsBut_update
import Theorems.hex_6b.hex_21.Thm_Light_SegN_snoc
import Theorems.hex_64.hex_c7.Thm_Light_Seg_get
import Theorems.hex_35.hex_a4.Thm_Light_Seg_snoc
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
set_option autoImplicit false
section
open Light
variable {lim : Limits} {P : Program} {d : ℕ}
open Light.Merge
variable {μ : ℕ → ℤ} {a b dst : ℕ} {l r : List ℤ} {i j : ℕ}
namespace Light.Merge
theorem _root_.solution (C : Pre lim μ a b dst l r) {σ : State} (h : Inv μ a b dst l r i j σ) (hi : i < l.length)
    (hm : (l.drop i).merge (r.drop j) = l[i] :: (l.drop (i + 1)).merge (r.drop j)) :
    mergeTakeLeft.Runs lim σ (Taken μ a b dst l r (i + j + 1)) :=
  by
  obtain ⟨μ', out, rfl, -, hj, same, hlen, seg, hout⟩ := h
  (obtain ⟨⟩ := _root_.id C)
  have hread : μ' (a + i) = l[i] := (same _ (by omega)).trans (C.segL.get hi)
  have haddr : ((dst : ℤ) + i + j).toNat = dst + out.length := by omega
  refine
    ⟨by (
        (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, mergeTakeLeft] <;> omega), i + 1, j, by omega,
      Function.update μ' (dst + out.length) l[i], out ++ [l[i]], ?_, hi, hj, same.update ⟨by omega, by omega⟩ _, by
      simp only [List.length_append, List.length_singleton]; omega, seg.snoc _, by rw [← hout, hm]; simp⟩
  simp [mergeTakeLeft, update_frame_setLocal, haddr, hread]
end Light.Merge
