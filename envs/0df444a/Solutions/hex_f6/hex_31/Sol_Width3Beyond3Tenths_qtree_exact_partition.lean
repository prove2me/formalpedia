-- Prove2me | solution 1 for Width3Beyond3Tenths.qtree_exact_partition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:30:13.353624+00:00
-- url     : https://prove2.me/submissions/af3afa81-199a-4647-8de2-0663e1f8cf49

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG
import Theorems.hex_23.hex_7d.Thm_Width3Beyond3Tenths_countCovering_append
import Theorems.hex_a0.hex_4a.Thm_Width3Beyond3Tenths_qtree_count_out

open Width3Beyond3Tenths

theorem solution (t : QTree) :
    ∀ u0 u1 v0 v1 x y, qtreeValid t u0 u1 v0 v1 = true →
    u0 ≤ x → x < u1 → v0 ≤ y → y < v1 → countCovering x y (qtreeLeaves t) = 1 := by
  induction t with
  | leaf a b c d =>
    intro u0 u1 v0 v1 x y hv hx0 hx1 hy0 hy1
    simp only [qtreeValid, Bool.and_eq_true, beq_iff_eq] at hv
    cases hv with | intro h1 h4 =>
    cases h1 with | intro h2 h3 =>
    cases h2 with | intro ha hb =>
    subst a; subst b; subst c; subst d
    simp only [qtreeLeaves, countCovering, Nat.add_zero]
    split
    · rfl
    · rename_i hcond
      exfalso; apply hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hx0, hx1⟩, hy0⟩, hy1⟩
  | split a m b c n d q00 q10 q01 q11 ih00 ih10 ih01 ih11 =>
    intro u0 u1 v0 v1 x y hv hx0 hx1 hy0 hy1
    simp only [qtreeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    cases hv with | intro p11 h11 =>
    cases p11 with | intro p10 h01 =>
    cases p10 with | intro p9 h10 =>
    cases p9 with | intro p8 h00 =>
    cases p8 with | intro p7 hnv =>
    cases p7 with | intro p6 hvn =>
    cases p6 with | intro p5 hmu =>
    cases p5 with | intro p4 hum =>
    cases p4 with | intro p3 hd =>
    cases p3 with | intro p2 hc =>
    cases p2 with | intro ha hb =>
    subst a; subst b; subst c; subst d
    simp only [qtreeLeaves, countCovering_append]
    match Nat.decLt x m with
    | isTrue hx =>
      match Nat.decLt y n with
      | isTrue hy =>
        rw [ih00 u0 m v0 n x y h00 hx0 hx hy0 hy,
            qtree_count_out q10 m u1 v0 n x y h10 (Or.inl hx),
            qtree_count_out q01 u0 m n v1 x y h01 (Or.inr (Or.inr (Or.inl hy))),
            qtree_count_out q11 m u1 n v1 x y h11 (Or.inl hx)]
      | isFalse hy =>
        rw [qtree_count_out q00 u0 m v0 n x y h00 (Or.inr (Or.inr (Or.inr (by omega)))),
            qtree_count_out q10 m u1 v0 n x y h10 (Or.inl hx),
            ih01 u0 m n v1 x y h01 hx0 hx (by omega) hy1,
            qtree_count_out q11 m u1 n v1 x y h11 (Or.inl hx)]
    | isFalse hx =>
      match Nat.decLt y n with
      | isTrue hy =>
        rw [qtree_count_out q00 u0 m v0 n x y h00 (Or.inr (Or.inl (by omega))),
            ih10 m u1 v0 n x y h10 (by omega) hx1 hy0 hy,
            qtree_count_out q01 u0 m n v1 x y h01 (Or.inr (Or.inl (by omega))),
            qtree_count_out q11 m u1 n v1 x y h11 (Or.inr (Or.inr (Or.inl hy)))]
      | isFalse hy =>
        rw [qtree_count_out q00 u0 m v0 n x y h00 (Or.inr (Or.inl (by omega))),
            qtree_count_out q10 m u1 v0 n x y h10 (Or.inr (Or.inr (Or.inr (by omega)))),
            qtree_count_out q01 u0 m n v1 x y h01 (Or.inr (Or.inl (by omega))),
            ih11 m u1 n v1 x y h11 (by omega) hx1 (by omega) hy1]
