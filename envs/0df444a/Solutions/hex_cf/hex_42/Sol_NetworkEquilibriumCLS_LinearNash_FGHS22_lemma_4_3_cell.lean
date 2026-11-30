-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3_cell
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:04:39.346828+00:00
-- url     : https://prove2.me/submissions/3e2b7695-5963-4369-8400-3741525cefc2

import Mathlib
import Definitions.hex_bc.hex_66.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Check
import Theorems.hex_15.hex_10.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3_group1
import Theorems.hex_15.hex_4b.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3_group2
import Theorems.hex_51.hex_c9.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3_group3
import Theorems.hex_9e.hex_09.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3_group4
import Theorems.hex_c9.hex_08.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3_symmetry
import Theorems.hex_51.hex_d9.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3_boundary

namespace NetworkEquilibriumCLS.LinearNash.FGHS22
namespace L43C

def sv (ng : Bool) (N X Y : ℤ) (c : ACorner) : ℤ :=
  (if ng then -1 else 1) * c.col.val N (X + c.dx) (Y + c.dy)

noncomputable def rC (ng : Bool) (N X Y : ℤ) (c : ACorner) : Corner :=
  ⟨(sv ng N X Y c : ℝ), (c.gx : ℝ) / 2, (c.gy : ℝ) / 2⟩

noncomputable def realize (N X Y : ℤ) (t : ASq) : Sq :=
  ⟨rC t.neg N X Y t.c00, rC t.neg N X Y t.c01, rC t.neg N X Y t.c10, rC t.neg N X Y t.c11⟩

def Off (c : ACorner) : Prop := (c.dx = 0 ∨ c.dx = 1) ∧ (c.dy = 0 ∨ c.dy = 1)

def AllOff (t : ASq) : Prop := Off t.c00 ∧ Off t.c01 ∧ Off t.c10 ∧ Off t.c11

theorem allOff_reflY (t : ASq) : AllOff t.reflY ↔ AllOff t :=
  ⟨fun ⟨a, b, c, d⟩ => ⟨b, a, d, c⟩, fun ⟨a, b, c, d⟩ => ⟨b, a, d, c⟩⟩
theorem allOff_swap (t : ASq) : AllOff t.swap ↔ AllOff t :=
  ⟨fun ⟨a, b, c, d⟩ => ⟨a, c, b, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, c, b, d⟩⟩
theorem allOff_negate (t : ASq) : AllOff t.negate ↔ AllOff t :=
  ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

theorem realize_reflY (N X Y : ℤ) (t : ASq) : realize N X Y t.reflY = (realize N X Y t).reflY := by
  obtain ⟨a, b, c, d, ng⟩ := t
  cases ng <;> simp [realize, ASq.reflY, Sq.reflY, rC, ACorner.fy, sv, neg_div]

theorem realize_swap (N X Y : ℤ) (t : ASq) : realize N X Y t.swap = (realize N X Y t).swap := by
  obtain ⟨a, b, c, d, ng⟩ := t
  cases ng <;> simp [realize, ASq.swap, Sq.swap, rC, ACorner.sw, sv]

theorem realize_negate (N X Y : ℤ) (t : ASq) : realize N X Y t.negate = (realize N X Y t).neg := by
  obtain ⟨a, b, c, d, ng⟩ := t
  cases ng <;> simp [realize, ASq.negate, Sq.neg, rC, ACorner.ng, sv, neg_div]

theorem Sq.reflY_reflY (s : Sq) : s.reflY.reflY = s := by
  obtain ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩⟩ := s; simp [Sq.reflY]
theorem Sq.swap_swap (s : Sq) : s.swap.swap = s := by
  obtain ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩⟩ := s; simp [Sq.swap]
theorem Sq.neg_neg (s : Sq) : s.neg.neg = s := by
  obtain ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩⟩ := s; simp [Sq.neg]

theorem good_reflY (s : Sq) : s.reflY.Good ↔ s.Good :=
  ⟨fun h => by have := (lemma_4_3_symmetry _ h).1; rwa [Sq.reflY_reflY] at this,
   fun h => (lemma_4_3_symmetry _ h).1⟩
theorem good_swap (s : Sq) : s.swap.Good ↔ s.Good :=
  ⟨fun h => by have := (lemma_4_3_symmetry _ h).2.1; rwa [Sq.swap_swap] at this,
   fun h => (lemma_4_3_symmetry _ h).2.1⟩
theorem good_neg (s : Sq) : s.neg.Good ↔ s.Good :=
  ⟨fun h => by have := (lemma_4_3_symmetry _ h).2.2; rwa [Sq.neg_neg] at this,
   fun h => (lemma_4_3_symmetry _ h).2.2⟩

theorem geK_sound (ng : Bool) (N X Y : ℤ) (A B : ACorner) (hA : Off A) (hB : Off B)
    (hX0 : 0 ≤ X) (hXN : X + 1 ≤ N) (hY0 : 0 ≤ Y) (hYN : Y + 1 ≤ N) (k : ℤ) (hk : k ≤ 1)
    (h : geK ng A B k = true) : sv ng N X Y B + k ≤ sv ng N X Y A := by
  obtain ⟨cA, dxA, dyA, gxA, gyA⟩ := A
  obtain ⟨cB, dxB, dyB, gxB, gyB⟩ := B
  simp only [Off] at hA hB
  cases ng <;> cases cA <;> cases cB <;>
    simp [geK, sv, Colour.val, Colour.rank, Colour.coefX, Colour.coefY] at h ⊢ <;> omega

end L43C
end NetworkEquilibriumCLS.LinearNash.FGHS22

namespace NetworkEquilibriumCLS.LinearNash.FGHS22
namespace L43C

theorem rC_right (ng : Bool) (N X Y : ℤ) (c : ACorner) (h : (c.gx, c.gy) = ((-1 : ℤ), (0 : ℤ))) :
    rC ng N X Y c = mkCorner (sv ng N X Y c : ℝ) .right := by
  simp only [Prod.mk.injEq] at h
  simp [rC, mkCorner, Arrow.gx, Arrow.gy, h.1, h.2]

theorem rC_up (ng : Bool) (N X Y : ℤ) (c : ACorner) (h : (c.gx, c.gy) = ((0 : ℤ), (-1 : ℤ))) :
    rC ng N X Y c = mkCorner (sv ng N X Y c : ℝ) .up := by
  simp only [Prod.mk.injEq] at h
  simp [rC, mkCorner, Arrow.gx, Arrow.gy, h.1, h.2]

theorem canon_good (N X Y : ℤ) (t : ASq) (ht : AllOff t)
    (hX0 : 0 ≤ X) (hXN : X + 1 ≤ N) (hY0 : 0 ≤ Y) (hYN : Y + 1 ≤ N) (h : t.canon = true) :
    (realize N X Y t).Good := by
  obtain ⟨c, a, d, b, ng⟩ := t
  obtain ⟨oc, oa, od, ob⟩ := ht
  have G : ∀ (A B : ACorner), Off A → Off B → ∀ k : ℤ, k ≤ 1 → geK ng A B k = true →
      (sv ng N X Y B : ℝ) + k ≤ sv ng N X Y A := fun A B hA hB k hk hg => by
    exact_mod_cast geK_sound ng N X Y A B hA hB hX0 hXN hY0 hYN k hk hg
  simp only [ASq.canon, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [realize]
  rcases h with ((⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩) |
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩) | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · rw [rC_right _ _ _ _ _ h1, rC_right _ _ _ _ _ h2, rC_right _ _ _ _ _ h3, rC_right _ _ _ _ _ h4]
    have e1 := G a b oa ob 1 le_rfl h5
    have e2 := G c d oc od 1 le_rfl h6
    push_cast at e1 e2
    exact lemma_4_3_group1 _ _ _ _ e1 e2
  · rw [rC_up _ _ _ _ _ h1, rC_right _ _ _ _ _ h2, rC_up _ _ _ _ _ h3, rC_right _ _ _ _ _ h4]
    have e1 := G a b oa ob 1 le_rfl h5
    have e2 := G c a oc oa 1 le_rfl h6
    have e3 := G d b od ob 1 le_rfl h7
    have e4 := G c d oc od (-1) (by norm_num) h8
    push_cast at e1 e2 e3 e4
    exact lemma_4_3_group2 _ _ _ _ e1 e2 e3 (by linarith)
  · rw [rC_up _ _ _ _ _ h1, rC_right _ _ _ _ _ h2, rC_up _ _ _ _ _ h3, rC_up _ _ _ _ _ h4]
    have e1 := G a b oa ob 1 le_rfl h5
    have e2 := G c a oc oa 1 le_rfl h6
    have e3 := G d b od ob 1 le_rfl h7
    have e4 := G c d oc od (-1) (by norm_num) h8
    push_cast at e1 e2 e3 e4
    exact lemma_4_3_group3 _ _ _ _ e1 e2 e3 (by linarith)
  · rw [rC_right _ _ _ _ _ h1, rC_up _ _ _ _ _ h2, rC_up _ _ _ _ _ h3, rC_up _ _ _ _ _ h4]
    have e1 := G c a oc oa 1 le_rfl h5
    have e2 := G d b od ob 1 le_rfl h6
    have e3 := G c d oc od 1 le_rfl h7
    have e4 := G a b oa ob (-1) (by norm_num) h8
    push_cast at e1 e2 e3 e4
    exact lemma_4_3_group4 _ _ _ _ e1 e2 e3 (by linarith)

def T5 (a b d e f : Bool) (s : ASq) : ASq :=
  let t1 := if a then s.reflY else s
  let t2 := if b then t1.swap else t1
  let t3 := if d then t2.reflY else t2
  let t4 := if e then t3.swap else t3
  if f then t4.negate else t4

theorem grp_iff (s : ASq) : s.grp = true ↔ ∃ a b d e f : Bool, (T5 a b d e f s).canon = true := by
  simp only [ASq.grp, T5, Bool.exists_bool, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true]

theorem T5_off (a b d e f : Bool) (s : ASq) (h : AllOff s) : AllOff (T5 a b d e f s) := by
  cases a <;> cases b <;> cases d <;> cases e <;> cases f <;>
    simp only [T5, Bool.false_eq_true, if_false, if_true, allOff_reflY, allOff_swap,
      allOff_negate] <;> exact h

theorem T5_good (N X Y : ℤ) (a b d e f : Bool) (s : ASq) (h : (realize N X Y (T5 a b d e f s)).Good) :
    (realize N X Y s).Good := by
  cases a <;> cases b <;> cases d <;> cases e <;> cases f <;>
    simp only [T5, Bool.false_eq_true, if_false, if_true, realize_reflY, realize_swap,
      realize_negate, good_reflY, good_swap, good_neg] at h <;> exact h

theorem grp_good (N X Y : ℤ) (s : ASq) (hs : AllOff s)
    (hX0 : 0 ≤ X) (hXN : X + 1 ≤ N) (hY0 : 0 ≤ Y) (hYN : Y + 1 ≤ N) (h : s.grp = true) :
    (realize N X Y s).Good := by
  obtain ⟨a, b, d, e, f, hc⟩ := (grp_iff s).1 h
  exact T5_good N X Y a b d e f s (canon_good N X Y _ (T5_off a b d e f s hs) hX0 hXN hY0 hYN hc)

end L43C
end NetworkEquilibriumCLS.LinearNash.FGHS22

namespace NetworkEquilibriumCLS.LinearNash.FGHS22
namespace L43C

theorem reflY_fx (s : Sq) (x y : ℝ) : s.reflY.fx x y = s.fx x (1 - y) := by
  simp only [Sq.reflY, Sq.fx, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
theorem reflY_fy (s : Sq) (x y : ℝ) : s.reflY.fy x y = -s.fy x (1 - y) := by
  simp only [Sq.reflY, Sq.fy, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
theorem swap_fx (s : Sq) (x y : ℝ) : s.swap.fx x y = s.fy y x := by
  simp only [Sq.swap, Sq.fx, Sq.fy, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
theorem swap_fy (s : Sq) (x y : ℝ) : s.swap.fy x y = s.fx y x := by
  simp only [Sq.swap, Sq.fx, Sq.fy, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring

theorem corner_grads (s : Sq) :
    s.fx 0 0 = s.c00.gx ∧ s.fy 0 0 = s.c00.gy ∧ s.fx 0 1 = s.c01.gx ∧ s.fy 0 1 = s.c01.gy ∧
    s.fx 1 0 = s.c10.gx ∧ s.fy 1 0 = s.c10.gy ∧ s.fx 1 1 = s.c11.gx ∧ s.fy 1 1 = s.c11.gy := by
  simp only [Sq.fx, Sq.fy, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; norm_num

def EdgeL (S : Sq) : Prop :=
  ∀ v : ℝ, 0 ≤ v → v ≤ 1 → S.fx 0 v < -(1 / 100) ∨ 1 / 100 < |S.fy 0 v|

def leftCase (u : ASq) : Bool :=
  let c := u.c00
  let a := u.c01
  ((c.gx, c.gy) = ((-1 : ℤ), (0 : ℤ)) ∧ (a.gx, a.gy) = ((-1 : ℤ), (0 : ℤ))) ||
  ((c.gx, c.gy) = ((0 : ℤ), (-1 : ℤ)) ∧ (a.gx, a.gy) = ((0 : ℤ), (-1 : ℤ)) ∧ geK u.neg c a 1) ||
  ((c.gx, c.gy) = ((0 : ℤ), (-1 : ℤ)) ∧ (a.gx, a.gy) = ((-1 : ℤ), (0 : ℤ)) ∧ geK u.neg c a 1)

theorem leftOK_eq (s : ASq) : s.leftOK = (leftCase s || leftCase s.reflY) := by
  simp [ASq.leftOK, leftCase]

theorem edge_one (N X Y : ℤ) (u : ASq) (hu : AllOff u)
    (hX0 : 0 ≤ X) (hXN : X + 1 ≤ N) (hY0 : 0 ≤ Y) (hYN : Y + 1 ≤ N) (h : leftCase u = true) :
    EdgeL (realize N X Y u) := by
  obtain ⟨c, a, d, b, ng⟩ := u
  obtain ⟨oc, oa, -, -⟩ := hu
  simp only [leftCase, Bool.or_eq_true, decide_eq_true_eq] at h
  intro v hv0 hv1
  simp only [realize]
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩
  · rw [rC_right _ _ _ _ _ h1, rC_right _ _ _ _ _ h2]
    exact Or.inl ((lemma_4_3_boundary _ _ _ _).1 v hv0 hv1)
  · rw [rC_up _ _ _ _ _ h1, rC_up _ _ _ _ _ h2]
    have e : (sv ng N X Y a : ℝ) + 1 ≤ sv ng N X Y c := by
      exact_mod_cast geK_sound ng N X Y c a oc oa hX0 hXN hY0 hYN 1 le_rfl h3
    have := (lemma_4_3_boundary _ _ (rC ng N X Y d) (rC ng N X Y b)).2.1 e v hv0 hv1
    exact Or.inr (lt_abs.2 (Or.inr (by linarith)))
  · rw [rC_up _ _ _ _ _ h1, rC_right _ _ _ _ _ h2]
    have e : (sv ng N X Y a : ℝ) + 1 ≤ sv ng N X Y c := by
      exact_mod_cast geK_sound ng N X Y c a oc oa hX0 hXN hY0 hYN 1 le_rfl h3
    rcases (lemma_4_3_boundary _ _ (rC ng N X Y d) (rC ng N X Y b)).2.2 e v hv0 hv1 with h | h
    · exact Or.inl h
    · exact Or.inr (lt_abs.2 (Or.inr (by linarith)))

theorem edgeL_of_reflY (S : Sq) (h : EdgeL S.reflY) : EdgeL S := by
  intro v hv0 hv1
  have := h (1 - v) (by linarith) (by linarith)
  rw [reflY_fx, reflY_fy, abs_neg, sub_sub_cancel] at this
  exact this

theorem leftOK_edge (N X Y : ℤ) (s : ASq) (hs : AllOff s)
    (hX0 : 0 ≤ X) (hXN : X + 1 ≤ N) (hY0 : 0 ≤ Y) (hYN : Y + 1 ≤ N) (h : s.leftOK = true) :
    EdgeL (realize N X Y s) := by
  rw [leftOK_eq, Bool.or_eq_true] at h
  rcases h with h | h
  · exact edge_one N X Y s hs hX0 hXN hY0 hYN h
  · apply edgeL_of_reflY
    rw [← realize_reflY]
    exact edge_one N X Y _ ((allOff_reflY s).2 hs) hX0 hXN hY0 hYN h

theorem edge_right (S : Sq) (h : EdgeL S.swap.reflY.swap) :
    ∀ v : ℝ, 0 ≤ v → v ≤ 1 → 1 / 100 < S.fx 1 v ∨ 1 / 100 < |S.fy 1 v| := by
  intro v hv0 hv1
  have := h v hv0 hv1
  simp only [swap_fx, swap_fy, reflY_fx, reflY_fy, sub_zero] at this
  rcases this with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr h

theorem edge_bottom (S : Sq) (h : EdgeL S.swap) :
    ∀ v : ℝ, 0 ≤ v → v ≤ 1 → S.fy v 0 < -(1 / 100) ∨ 1 / 100 < |S.fx v 0| := by
  intro v hv0 hv1
  have := h v hv0 hv1
  simpa only [swap_fx, swap_fy] using this

theorem edge_top (S : Sq) (h : EdgeL S.reflY.swap) :
    ∀ v : ℝ, 0 ≤ v → v ≤ 1 → 1 / 100 < S.fy v 1 ∨ 1 / 100 < |S.fx v 1| := by
  intro v hv0 hv1
  have := h v hv0 hv1
  simp only [swap_fx, swap_fy, reflY_fx, reflY_fy, sub_zero] at this
  rcases this with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr h

theorem arrow_gx (a : Arrow) : a.gx = (a.gx2 : ℝ) / 2 := by cases a <;> norm_num [Arrow.gx, Arrow.gx2]
theorem arrow_gy (a : Arrow) : a.gy = (a.gy2 : ℝ) / 2 := by cases a <;> norm_num [Arrow.gy, Arrow.gy2]

theorem sq_eq (N X Y : ℤ) (p00 p01 p10 p11 : Colour × Arrow) :
    (⟨ptCorner p00 N X Y, ptCorner p01 N X (Y + 1), ptCorner p10 N (X + 1) Y,
      ptCorner p11 N (X + 1) (Y + 1)⟩ : Sq) = realize N X Y (ASq.ofLabels p00 p01 p10 p11) := by
  simp [realize, ASq.ofLabels, rC, sv, ACorner.mk', ptCorner, mkCorner, arrow_gx, arrow_gy]

theorem ofLabels_off (p00 p01 p10 p11 : Colour × Arrow) : AllOff (ASq.ofLabels p00 p01 p10 p11) := by
  simp [AllOff, Off, ASq.ofLabels, ACorner.mk']

end L43C
end NetworkEquilibriumCLS.LinearNash.FGHS22

namespace NetworkEquilibriumCLS.LinearNash.FGHS22
namespace L43C

theorem main (N X Y : ℤ) (p00 p01 p10 p11 : Colour × Arrow) (hX0 : 0 ≤ X) (hXN : X + 1 ≤ N)
    (hY0 : 0 ≤ Y) (hYN : Y + 1 ≤ N)
    (h : labCheck p00 p01 p10 p11 (decide (X = 0)) (decide (X + 1 = N)) (decide (Y = 0))
      (decide (Y + 1 = N)) = true) :
    CellNoKKT ⟨ptCorner p00 N X Y, ptCorner p01 N X (Y + 1), ptCorner p10 N (X + 1) Y,
      ptCorner p11 N (X + 1) (Y + 1)⟩ X Y N := by
  have hs : AllOff (ASq.ofLabels p00 p01 p10 p11) := ofLabels_off _ _ _ _
  simp only [labCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, Bool.and_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hg, hL⟩, hR⟩, hB⟩, hT⟩, cLB⟩, cLT⟩, cRB⟩, cRT⟩ := h
  have Xr0 : (0 : ℝ) ≤ X := by exact_mod_cast hX0
  have XrN : (X : ℝ) + 1 ≤ N := by exact_mod_cast hXN
  have Yr0 : (0 : ℝ) ≤ Y := by exact_mod_cast hY0
  have YrN : (Y : ℝ) + 1 ≤ N := by exact_mod_cast hYN
  have good0 := grp_good N X Y _ hs hX0 hXN hY0 hYN hg
  have eQ := sq_eq N X Y p00 p01 p10 p11
  generalize hQ : (⟨ptCorner p00 N X Y, ptCorner p01 N X (Y + 1), ptCorner p10 N (X + 1) Y,
      ptCorner p11 N (X + 1) (Y + 1)⟩ : Sq) = Q at eQ ⊢
  obtain ⟨g00x, g00y, g01x, g01y, g10x, g10y, g11x, g11y⟩ := corner_grads Q
  have q00x : Q.c00.gx = p00.2.gx := by rw [← hQ]; rfl
  have q00y : Q.c00.gy = p00.2.gy := by rw [← hQ]; rfl
  have q01x : Q.c01.gx = p01.2.gx := by rw [← hQ]; rfl
  have q01y : Q.c01.gy = p01.2.gy := by rw [← hQ]; rfl
  have q10x : Q.c10.gx = p10.2.gx := by rw [← hQ]; rfl
  have q10y : Q.c10.gy = p10.2.gy := by rw [← hQ]; rfl
  have q11x : Q.c11.gx = p11.2.gx := by rw [← hQ]; rfl
  have q11y : Q.c11.gy = p11.2.gy := by rw [← hQ]; rfl
  rw [q00x] at g00x; rw [q00y] at g00y; rw [q01x] at g01x; rw [q01y] at g01y
  rw [q10x] at g10x; rw [q10y] at g10y; rw [q11x] at g11x; rw [q11y] at g11y
  have good : Q.Good := eQ ▸ good0
  have EL : X = 0 → EdgeL Q := fun hx => by
    rw [eQ]; exact leftOK_edge N X Y _ hs hX0 hXN hY0 hYN ((hL.resolve_left (not_not.2 hx)))
  have ER : X + 1 = N → ∀ v : ℝ, 0 ≤ v → v ≤ 1 → 1 / 100 < Q.fx 1 v ∨ 1 / 100 < |Q.fy 1 v| :=
    fun hx => by
      apply edge_right; rw [eQ, ← realize_swap, ← realize_reflY, ← realize_swap]
      exact leftOK_edge N X Y _ ((allOff_swap _).2 ((allOff_reflY _).2 ((allOff_swap _).2 hs)))
        hX0 hXN hY0 hYN (hR.resolve_left (not_not.2 hx))
  have EB : Y = 0 → ∀ v : ℝ, 0 ≤ v → v ≤ 1 → Q.fy v 0 < -(1 / 100) ∨ 1 / 100 < |Q.fx v 0| :=
    fun hy => by
      apply edge_bottom; rw [eQ, ← realize_swap]
      exact leftOK_edge N X Y _ ((allOff_swap _).2 hs) hX0 hXN hY0 hYN (hB.resolve_left (not_not.2 hy))
  have ET : Y + 1 = N → ∀ v : ℝ, 0 ≤ v → v ≤ 1 → 1 / 100 < Q.fy v 1 ∨ 1 / 100 < |Q.fx v 1| :=
    fun hy => by
      apply edge_top; rw [eQ, ← realize_reflY, ← realize_swap]
      exact leftOK_edge N X Y _ ((allOff_swap _).2 ((allOff_reflY _).2 hs)) hX0 hXN hY0 hYN
        (hT.resolve_left (not_not.2 hy))
  intro u v hu0 hu1 hv0 hv1 ⟨k1, k2, k3, k4⟩
  have aL : ∀ (p : Colour × Arrow) (t : ℝ), (p.2 = .right → t = p.2.gx → t = -1 / 2) ∧
      (p.2 = .up → t = p.2.gy → t = -1 / 2) ∧ (p.2 = .left → t = p.2.gx → t = 1 / 2) ∧
      (p.2 = .down → t = p.2.gy → t = 1 / 2) := by
    intro p t
    refine ⟨fun h e => ?_, fun h e => ?_, fun h e => ?_, fun h e => ?_⟩ <;> rw [e, h] <;>
      norm_num [Arrow.gx, Arrow.gy]
  have abs_ok : ∀ w : ℝ, (-(1 / 100) ≤ w) → w ≤ 1 / 100 → ¬ (1 / 100 < |w|) := by
    intro w h1 h2 h3; rw [lt_abs] at h3; rcases h3 with h3 | h3 <;> linarith
  -- position cases
  by_cases hl : (X : ℝ) + u = 0
  · have hX : X = 0 := by
      have : (X : ℝ) = 0 := by linarith
      exact_mod_cast this
    have hu : u = 0 := by linarith
    subst hu
    have k2' := k2 (by linarith)
    by_cases hb : (Y : ℝ) + v = 0
    · have hY : Y = 0 := by have : (Y : ℝ) = 0 := by linarith
                            exact_mod_cast this
      have hv : v = 0 := by linarith
      subst hv
      have k4' := k4 (by linarith)
      rcases cLB with ((h | h) | h) | h
      · exact h hX
      · exact h hY
      · have := (aL p00 _).1 h g00x; linarith
      · have := (aL p00 _).2.1 h g00y; linarith
    by_cases ht : (Y : ℝ) + v = N
    · have hv : v = 1 := by linarith
      subst hv
      have hY : Y + 1 = N := by exact_mod_cast ht
      have k3' := k3 (by linarith)
      rcases cLT with ((h | h) | h) | h
      · exact h hX
      · exact h hY
      · have := (aL p01 _).1 h g01x; linarith
      · have := (aL p01 _).2.2.2 h g01y; linarith
    have k3' := k3 (by
      rcases lt_or_eq_of_le (add_nonneg Yr0 hv0) with h | h
      · exact h
      · exact absurd h.symm hb)
    have k4' := k4 (by
      rcases lt_or_eq_of_le (show (Y : ℝ) + v ≤ N by linarith) with h | h
      · exact h
      · exact absurd h ht)
    rcases EL hX v hv0 hv1 with h | h
    · linarith
    · exact abs_ok _ k4' k3' h
  by_cases hr : (X : ℝ) + u = N
  · have hu : u = 1 := by linarith
    subst hu
    have hX : X + 1 = N := by exact_mod_cast hr
    have k1' := k1 (by linarith)
    by_cases hb : (Y : ℝ) + v = 0
    · have hY : Y = 0 := by have : (Y : ℝ) = 0 := by linarith
                            exact_mod_cast this
      have hv : v = 0 := by linarith
      subst hv
      have k4' := k4 (by linarith)
      rcases cRB with ((h | h) | h) | h
      · exact h hX
      · exact h hY
      · have := (aL p10 _).2.2.1 h g10x; linarith
      · have := (aL p10 _).2.1 h g10y; linarith
    by_cases ht : (Y : ℝ) + v = N
    · have hv : v = 1 := by linarith
      subst hv
      have hY : Y + 1 = N := by exact_mod_cast ht
      have k3' := k3 (by linarith)
      rcases cRT with ((h | h) | h) | h
      · exact h hX
      · exact h hY
      · have := (aL p11 _).2.2.1 h g11x; linarith
      · have := (aL p11 _).2.2.2 h g11y; linarith
    have k3' := k3 (by
      rcases lt_or_eq_of_le (add_nonneg Yr0 hv0) with h | h
      · exact h
      · exact absurd h.symm hb)
    have k4' := k4 (by
      rcases lt_or_eq_of_le (show (Y : ℝ) + v ≤ N by linarith) with h | h
      · exact h
      · exact absurd h ht)
    rcases ER hX v hv0 hv1 with h | h
    · linarith
    · exact abs_ok _ k4' k3' h
  have k1' := k1 (by
    rcases lt_or_eq_of_le (add_nonneg Xr0 hu0) with h | h
    · exact h
    · exact absurd h.symm hl)
  have k2' := k2 (by
    rcases lt_or_eq_of_le (show (X : ℝ) + u ≤ N by linarith) with h | h
    · exact h
    · exact absurd h hr)
  by_cases hb : (Y : ℝ) + v = 0
  · have hY : Y = 0 := by have : (Y : ℝ) = 0 := by linarith
                          exact_mod_cast this
    have hv : v = 0 := by linarith
    subst hv
    have k4' := k4 (by linarith)
    rcases EB hY u hu0 hu1 with h | h
    · linarith
    · exact abs_ok _ k2' k1' h
  by_cases ht : (Y : ℝ) + v = N
  · have hv : v = 1 := by linarith
    subst hv
    have hY : Y + 1 = N := by exact_mod_cast ht
    have k3' := k3 (by linarith)
    rcases ET hY u hu0 hu1 with h | h
    · linarith
    · exact abs_ok _ k2' k1' h
  have k3' := k3 (by
    rcases lt_or_eq_of_le (add_nonneg Yr0 hv0) with h | h
    · exact h
    · exact absurd h.symm hb)
  have k4' := k4 (by
    rcases lt_or_eq_of_le (show (Y : ℝ) + v ≤ N by linarith) with h | h
    · exact h
    · exact absurd h ht)
  rcases good u v hu0 hu1 hv0 hv1 with h | h
  · exact abs_ok _ k2' k1' h
  · exact abs_ok _ k4' k3' h

end L43C
end NetworkEquilibriumCLS.LinearNash.FGHS22

open NetworkEquilibriumCLS.LinearNash.FGHS22

theorem solution (N X Y : ℤ) (p00 p01 p10 p11 : Colour × Arrow) (hX0 : 0 ≤ X) (hXN : X + 1 ≤ N)
    (hY0 : 0 ≤ Y) (hYN : Y + 1 ≤ N)
    (h : labCheck p00 p01 p10 p11 (decide (X = 0)) (decide (X + 1 = N)) (decide (Y = 0))
      (decide (Y + 1 = N)) = true) :
    CellNoKKT ⟨ptCorner p00 N X Y, ptCorner p01 N X (Y + 1), ptCorner p10 N (X + 1) Y,
      ptCorner p11 N (X + 1) (Y + 1)⟩ X Y N :=
  L43C.main N X Y p00 p01 p10 p11 hX0 hXN hY0 hYN h
