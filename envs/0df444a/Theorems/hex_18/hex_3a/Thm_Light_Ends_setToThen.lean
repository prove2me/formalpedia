-- Prove2me | Theorems.hex_18.hex_3a.Thm_Light_Ends_setToThen
-- name    : Light.Ends.setToThen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T07:30:37.227578+00:00
-- url     : https://prove2.me/theorems/183ab16c-a120-4617-a89e-8db1ae91a75c
-- title:
--   Ends: set To Then
-- statement:
--   `x := e ; s`, where e gives z.  The rest s of the text gets the steps that are left.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Frames.lean#L121-L126
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Frames.lean#L121-L126

module
public import Definitions.hex_85.hex_6a.Def_Submission_ThreeSumApsp_Lang_Assigns
public import Definitions.hex_8a.hex_e0.Def_Submission_ThreeSumApsp_Lang_Rules
public import Definitions.hex_fb.hex_8c.Def_Submission_ThreeSumApsp_Lang_Frames
public import Theorems.hex_b6.hex_8e.Thm_Light_Ends_set
set_option autoImplicit false
public section
open Light
variable {lim : Limits} {P : Program} {d : ℕ}
variable {l : List ℤ} {μ : ℕ → ℤ} {T : ℕ} {Q : State → Prop}

theorem Light.Ends.setToThen {x : ℕ} {e : Expr} {s : Stmt} (z : ℤ)
    (h : Ends lim P d s ⟨frame (setLocal l x z), μ⟩ (T - (e.cost + 1)) Q)
    (he : e.Gives lim ⟨frame l, μ⟩ z := by
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega))
    (hT : e.cost + 1 ≤ T := by
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, ]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [] <;>
            first
            | omega
            | (ring_nf; omega))) :
    Ends lim P d (_root_.Light.Stmt.seq (.set x e) s) ⟨frame l, μ⟩ T Q := by sorry
