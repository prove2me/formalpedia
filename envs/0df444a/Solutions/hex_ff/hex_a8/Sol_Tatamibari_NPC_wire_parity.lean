-- Prove2me | solution 1 for Tatamibari.NPC.wire_parity
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T02:36:20.708232+00:00
-- url     : https://prove2.me/submissions/0d884825-8866-4014-94f9-ce4592b4aa9d

import Definitions.hex_0b.hex_0c.Def_Tatamibari_NPC_ClauseSemantics

set_option autoImplicit false

open Tatamibari.NPC

namespace TatamibariWire

private theorem mem_cells (r : Rectangle) (x y : Nat) :
    (x, y) ∈ r.cells ↔ r.left ≤ x ∧ x < r.right ∧ r.top ≤ y ∧ y < r.bottom := by
  simp only [Rectangle.cells, Rectangle.width, Rectangle.height, List.mem_flatMap,
    List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨dy, hdy, dx, hdx, rfl, rfl⟩
    omega
  · rintro ⟨hl, hr, ht, hb⟩
    exact ⟨y - r.top, by omega, x - r.left, by omega, by omega, by omega⟩

private theorem contains_iff (r : Rectangle) (x y : Nat) :
    r.contains (x, y) = true ↔
      r.left ≤ x ∧ x < r.right ∧ r.top ≤ y ∧ y < r.bottom := by
  simp only [Rectangle.contains, Bool.and_eq_true, decide_eq_true_eq]
  tauto

private theorem legal_of_mem {b : Board} {rs : List Rectangle} {r : Rectangle}
    (h : b.isSolution rs = true) (hr : r ∈ rs) : b.legalRectangle r = true := by
  simp only [Board.isSolution, Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1.1.1.2 r hr

private theorem solution_cover {b : Board} {rs : List Rectangle}
    (h : b.isSolution rs = true) {x y : Nat} (hx : x < b.width) (hy : y < b.height) :
    ∃ r ∈ rs, r.contains (x,y) = true := by
  simp only [Board.isSolution, Bool.and_eq_true] at h
  exact List.any_eq_true.mp (List.all_eq_true.mp h.1.2 (x,y)
    ((mem_cells b.area x y).mpr ⟨Nat.zero_le _, hx, Nat.zero_le _, hy⟩))

private theorem solution_disjoint {b : Board} {rs : List Rectangle} {r s : Rectangle}
    (h : b.isSolution rs = true) (hr : r ∈ rs) (hs : s ∈ rs) (hne : r ≠ s) :
    r.right ≤ s.left ∨ s.right ≤ r.left ∨ r.bottom ≤ s.top ∨ s.bottom ≤ r.top := by
  simp only [Board.isSolution, Bool.and_eq_true] at h
  obtain ⟨i, hi, hir⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨j, hj, hjs⟩ := List.mem_iff_getElem.mp hs
  have hii : (r,i) ∈ rs.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getElem?_eq_getElem hi, hir]
  have hjj : (s,j) ∈ rs.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getElem?_eq_getElem hj, hjs]
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h.1.1.2 _ hii) _ hjj
  have hij : i ≠ j := by
    rintro rfl
    exact hne (hir.symm.trans hjs)
  simp [Rectangle.disjoint, hij, Bool.or_eq_true] at hh
  tauto

private theorem same_of_overlap {b : Board} {rs : List Rectangle} {r s : Rectangle}
    (h : b.isSolution rs = true) (hr : r ∈ rs) (hs : s ∈ rs) {x y : Nat}
    (hp : r.contains (x,y) = true) (hq : s.contains (x,y) = true) : r = s := by
  by_contra hne
  have hd := solution_disjoint h hr hs hne
  have hp' := (contains_iff r x y).mp hp
  have hq' := (contains_iff s x y).mp hq
  omega

private theorem clue_mem {b : Board} {r : Rectangle} {x y : Nat}
    (hl : b.legalRectangle r = true) (hc : r.contains (x,y) = true)
    (hne : b.at (x,y) ≠ .empty) : (x,y) ∈ b.cluesIn r := by
  have hh := (contains_iff r x y).mp hc
  unfold Board.legalRectangle at hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  have hr := hl.1.1.2
  have hb := hl.1.2
  simp [Board.cluesIn, Board.clues, hc, hne, mem_cells, Board.area, show x < b.width by omega,
    show y < b.height by omega]

private theorem clue_fits {b : Board} {r : Rectangle} {x y : Nat}
    (hl : b.legalRectangle r = true) (hc : r.contains (x,y) = true)
    (hne : b.at (x,y) ≠ .empty) : (b.at (x,y)).fits r = true := by
  have hm := clue_mem hl hc hne
  unfold Board.legalRectangle at hl
  simp only [Bool.and_eq_true] at hl
  split at hl
  · rename_i p hp
    simp [hp] at hm
    simpa [← hm] using hl.2
  · simp at hl

private theorem unique_clue {b : Board} {r : Rectangle} {x y x' y' : Nat}
    (hl : b.legalRectangle r = true) (hc : r.contains (x,y) = true)
    (hd : r.contains (x',y') = true) (hne : b.at (x,y) ≠ .empty)
    (hne' : b.at (x',y') ≠ .empty) : (x,y) = (x',y') := by
  have hm := clue_mem hl hc hne
  have hm' := clue_mem hl hd hne'
  unfold Board.legalRectangle at hl
  simp only [Bool.and_eq_true] at hl
  split at hl
  · rename_i p hp
    simp [hp] at hm hm'
    exact hm.trans hm'.symm
  · simp at hl

private theorem forbid_corners {b : Board} {rs : List Rectangle} (hs : b.isSolution rs = true)
    (p : Cell) {a c d e : Rectangle} (ha : a ∈ rs) (hc : c ∈ rs) (hd : d ∈ rs) (he : e ∈ rs)
    (hpa : p ∈ a.corners) (hpc : p ∈ c.corners) (hpd : p ∈ d.corners) (hpe : p ∈ e.corners)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    False := by
  simp only [Board.isSolution, Bool.and_eq_true] at hs
  have hb := List.all_eq_true.mp hs.2 p (List.mem_flatMap.mpr ⟨a, ha, hpa⟩)
  simp only [decide_eq_true_eq] at hb
  have hn : [a,c,d,e].Nodup := by simp [hac, had, hae, hcd, hce, hde]
  have hh : [a,c,d,e] ⊆ rs.filter (fun r => r.corners.contains p) := by
    have h₁ : a ∈ rs.filter (fun r => r.corners.contains p) := by simp [ha, hpa]
    have h₂ : c ∈ rs.filter (fun r => r.corners.contains p) := by simp [hc, hpc]
    have h₃ : d ∈ rs.filter (fun r => r.corners.contains p) := by simp [hd, hpd]
    have h₄ : e ∈ rs.filter (fun r => r.corners.contains p) := by simp [he, hpe]
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> assumption
  have hk := hn.length_le_of_subset hh
  simp only [List.length_cons, List.length_nil] at hk
  omega

private theorem own_clue {b : Board} {rs : List Rectangle} (hs : b.isSolution rs = true)
    {x y : Nat} (hc : b.at (x,y) ≠ .empty) : ∃ r ∈ rs, r.contains (x,y) = true := by
  have harea : b.area.contains (x,y) = true := by
    cases e : b.area.contains (x,y)
    · exact False.elim (hc (by simp [Board.at, e]))
    · rfl
  have hxy := (contains_iff b.area x y).mp harea
  exact solution_cover hs hxy.2.1 hxy.2.2.2

/-- If three of the cells at a grid vertex are clues in different rectangles,
    the fourth cell must share a rectangle with an adjacent clue. -/
private theorem missing_corner {b : Board} {rs : List Rectangle} (hs : b.isSolution rs = true)
    (x y : Nat) {a c d e : Rectangle} (ha : a ∈ rs) (hc : c ∈ rs) (hd : d ∈ rs) (he : e ∈ rs)
    (hpa : a.contains (x,y) = true) (hpc : c.contains (x+1,y) = true)
    (hpd : d.contains (x,y+1) = true) (hpe : e.contains (x+1,y+1) = true) :
    a = c ∨ a = d ∨ c = e ∨ d = e := by
  by_contra! hne
  obtain ⟨hac, had, hce, hde⟩ := hne
  have hca := (contains_iff a _ _).mp hpa
  have hcc := (contains_iff c _ _).mp hpc
  have hcd := (contains_iff d _ _).mp hpd
  have hce' := (contains_iff e _ _).mp hpe
  have hac' := solution_disjoint hs ha hc hac
  have had' := solution_disjoint hs ha hd had
  have hce'' := solution_disjoint hs hc he hce
  have hde' := solution_disjoint hs hd he hde
  have har : a.right = x+1 := by omega
  have hab : a.bottom = y+1 := by omega
  have hcl : c.left = x+1 := by omega
  have hcb : c.bottom = y+1 := by omega
  have hdr : d.right = x+1 := by omega
  have hdt : d.top = y+1 := by omega
  have hel : e.left = x+1 := by omega
  have het : e.top = y+1 := by omega
  have hae : a ≠ e := by intro eq; rw [eq] at har; omega
  have hdc : c ≠ d := by intro eq; rw [eq] at hcl; omega
  apply forbid_corners hs (x+1,y+1) ha hc hd he _ _ _ _ hac had hae hdc hce hde
  · simp [Rectangle.corners, har, hab]
  · simp [Rectangle.corners, hcl, hcb]
  · simp [Rectangle.corners, hdr, hdt]
  · simp [Rectangle.corners, hel, het]

private theorem cannot_contain_other {b : Board} {rs : List Rectangle} (hs : b.isSolution rs = true)
    {r : Rectangle} (hr : r ∈ rs) {x y u v : Nat} (hc : r.contains (x,y) = true)
    (hx : b.at (x,y) ≠ .empty) (hu : b.at (u,v) ≠ .empty) (hne : (x,y) ≠ (u,v)) :
    r.contains (u,v) = false := by
  cases hh : r.contains (u,v)
  · rfl
  · exact False.elim (hne (unique_clue (legal_of_mem hs hr) hc hh hx hu))

private theorem clue_rects_ne {b : Board} {rs : List Rectangle} (hs : b.isSolution rs = true)
    {r s : Rectangle} (hr : r ∈ rs) {x y u v : Nat}
    (hc : r.contains (x,y) = true) (hd : s.contains (u,v) = true)
    (hx : b.at (x,y) ≠ .empty) (hu : b.at (u,v) ≠ .empty) (hne : (x,y) ≠ (u,v)) : r ≠ s := by
  rintro rfl
  exact hne (unique_clue (legal_of_mem hs hr) hc hd hx hu)

/-- The short free strips place horizontal clues immediately outside a vertical
    chain. The corner rule forces the end sheath rectangles towards each other. -/
private theorem sheath_obstruction {b : Board} {rs : List Rectangle} (hs : b.isSolution rs = true)
    (x y : Nat) (horizTop : b.at (x,y+1) = .horizontal)
    (vertTop : b.at (x,y+2) = .vertical) (vertBottom : b.at (x,y+18) = .vertical)
    (horizBottom : b.at (x,y+19) = .horizontal)
    (sheath : ∀ i < 10, b.at (x+1,y+2*i+1) = .vertical) : False := by
  have nonempty (i : Nat) (hi : i < 10) : b.at (x+1,y+2*i+1) ≠ .empty := by
    simp [sheath i hi]
  choose r hrs hrc using fun i : Fin 10 => own_clue hs (nonempty i i.isLt)
  have inrect (i : Fin 10) := (contains_iff (r i) _ _).mp (hrc i)
  have tall (i : Fin 10) : (r i).bottom ≥ (r i).top + 2 := by
    have fit := clue_fits (legal_of_mem hs (hrs i)) (hrc i) (nonempty i i.isLt)
    simp only [sheath i i.isLt, Clue.fits, Rectangle.width, Rectangle.height] at fit
    change decide ((r i).right - (r i).left < (r i).bottom - (r i).top) = true at fit
    rw [decide_eq_true_eq] at fit
    have hi := inrect i
    omega
  have ordered (i : Nat) (hi : i < 9) : (r ⟨i, by omega⟩).bottom ≤ (r ⟨i+1, by omega⟩).top := by
    let k : Fin 10 := ⟨i, by omega⟩
    let l : Fin 10 := ⟨i+1, by omega⟩
    have hne := clue_rects_ne hs (hrs k) (hrc k) (hrc l)
      (nonempty k k.isLt) (nonempty l l.isLt) (by simp [k, l]; omega)
    have hdis := solution_disjoint hs (hrs k) (hrs l) hne
    have ck := inrect k
    have cl := inrect l
    change (r k).bottom ≤ (r l).top
    dsimp [k, l] at ck cl hdis ⊢
    omega
  have width : x+1 < b.width := by
    have a := inrect 0
    have h0 := legal_of_mem hs (hrs 0)
    simp only [Board.legalRectangle, Bool.and_eq_true, decide_eq_true_eq] at h0
    exact Nat.lt_of_lt_of_le a.2.1 h0.1.1.2
  have height : y+19 < b.height := by
    have a := inrect 9
    have h9 := legal_of_mem hs (hrs 9)
    simp only [Board.legalRectangle, Bool.and_eq_true, decide_eq_true_eq] at h9
    exact Nat.lt_of_lt_of_le a.2.2.2 h9.1.2
  have topForced : (r 0).bottom ≥ y+3 := by
    have ha0 : b.at (x,y+1) ≠ .empty := by rw [horizTop]; decide
    have hd0 : b.at (x,y+2) ≠ .empty := by rw [vertTop]; decide
    obtain ⟨a, ha, hpa⟩ := own_clue hs ha0
    obtain ⟨d, hd, hpd⟩ := own_clue hs hd0
    obtain ⟨e, he, hpe⟩ := solution_cover hs width (show y+2 < b.height by omega)
    have hpc : (r 0).contains (x+1,y+1) = true := hrc 0
    have h01 : r 0 ≠ a := clue_rects_ne hs (hrs 0) hpc hpa (nonempty 0 (by decide)) ha0 (by simp)
    have h02 : a ≠ d := clue_rects_ne hs ha hpa hpd ha0 hd0 (by simp)
    have hor := missing_corner hs x (y+1) ha (hrs 0) hd he hpa hpc hpd hpe
    have heq : r 0 = e := by
      rcases hor with h | h | h | h
      · exact (h01 h.symm).elim
      · exact (h02 h).elim
      · exact h
      · subst e
        have fit := clue_fits (legal_of_mem hs hd) hpd hd0
        have ca := (contains_iff d _ _).mp hpd
        have cb := (contains_iff d _ _).mp hpe
        have hno := cannot_contain_other hs hd hpd hd0 ha0 (by simp)
        have hdtop : y+2 ≤ d.top := by
          by_contra! hh
          have : d.contains (x,y+1) = true := (contains_iff d _ _).mpr (by omega)
          simp [this] at hno
        have cv := (contains_iff d (x+1) (y+2)).mp hpe
        have bad : d.contains (x+1,y+3) = true := (contains_iff d _ _).mpr (by
          rw [vertTop] at fit
          change decide (d.right - d.left < d.bottom - d.top) = true at fit
          rw [decide_eq_true_eq] at fit
          omega)
        have hnot := cannot_contain_other hs hd hpd hd0 (nonempty 1 (by decide)) (by simp)
        simp [bad] at hnot
    rw [heq]
    exact (contains_iff e _ _).mp hpe |>.2.2.2
  have bottomForced : (r 9).top ≤ y+18 := by
    have hd0 : b.at (x,y+19) ≠ .empty := by rw [horizBottom]; decide
    have ha0 : b.at (x,y+18) ≠ .empty := by rw [vertBottom]; decide
    obtain ⟨a, ha, hpa⟩ := own_clue hs ha0
    obtain ⟨d, hd, hpd⟩ := own_clue hs hd0
    obtain ⟨c, hc, hpc⟩ := solution_cover hs width (show y+18 < b.height by omega)
    have hpe : (r 9).contains (x+1,y+19) = true := hrc 9
    have h01 : d ≠ r 9 := clue_rects_ne hs hd hpd hpe hd0 (nonempty 9 (by decide)) (by simp)
    have h02 : a ≠ d := clue_rects_ne hs ha hpa hpd ha0 hd0 (by simp)
    have hor := missing_corner hs x (y+18) ha hc hd (hrs 9) hpa hpc hpd hpe
    have heq : c = r 9 := by
      rcases hor with h | h | h | h
      · subst c
        have fit := clue_fits (legal_of_mem hs ha) hpa ha0
        have ca := (contains_iff a _ _).mp hpa
        have cb := (contains_iff a _ _).mp hpc
        have hno := cannot_contain_other hs ha hpa ha0 hd0 (by simp)
        have habot : a.bottom ≤ y+19 := by
          by_contra! hh
          have : a.contains (x,y+19) = true := (contains_iff a _ _).mpr (by omega)
          simp [this] at hno
        have cv := (contains_iff a (x+1) (y+18)).mp hpc
        have bad : a.contains (x+1,y+17) = true := (contains_iff a _ _).mpr (by
          rw [vertBottom] at fit
          change decide (a.right - a.left < a.bottom - a.top) = true at fit
          rw [decide_eq_true_eq] at fit
          omega)
        have hnot := cannot_contain_other hs ha hpa ha0 (nonempty 8 (by decide)) (by simp)
        simp [bad] at hnot
      · exact (h02 h).elim
      · exact h
      · exact (h01 h).elim
    rw [← heq]
    exact (contains_iff c _ _).mp hpc |>.2.2.1
  have push (i : Nat) (hi : i ≤ 8) : y + 3 + 2*i ≤ (r ⟨i, by omega⟩).bottom := by
    induction i with
    | zero => exact topForced
    | succ i ih =>
      have h₁ := ih (by omega)
      have h₂ := ordered i (by omega)
      have h₃ := tall ⟨i+1, by omega⟩
      omega
  have hi := push 8 (by decide)
  have ho : (r 8).bottom ≤ (r 9).top := ordered 8 (by decide)
  have hi' : y+19 ≤ (r 8).bottom := hi
  omega


private theorem row_major_get (w h x y : Nat) (hx : x < w) (hy : y < h) :
    ((Rectangle.mk 0 0 w h).cells)[y*w+x]? = some (x,y) := by
  have list_rows (l : List Nat) (i : Nat) (hi : i < l.length) :
      (l.flatMap (fun j => (List.range w).map (fun k => (k,j))))[i*w+x]? = some (x,l[i]) := by
    induction l generalizing i with
    | nil => simp at hi
    | cons j l ih =>
      cases i with
      | zero =>
        simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
        rw [List.getElem?_append_left (by simpa)]
        simp [List.getElem?_range hx]
      | succ i =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem?_append_right (by simp; rw [Nat.succ_mul]; omega)]
        simp only [List.length_map, List.length_range, Nat.succ_mul]
        rw [show i*w+w+x-w = i*w+x by omega]
        exact ih i (by simpa using hi)
  have hh := list_rows (List.range h) y (by simpa using hy)
  rw [List.getElem_range] at hh
  simpa [Rectangle.cells, Rectangle.width, Rectangle.height] using hh

private theorem board_reduction_at (d : Drawing) (hd : d.valid = true) (x y : Nat)
    (hx : x < d.boardWidth) (hy : y < d.boardHeight) :
    (reduction d).at (x,y) =
      ((d.allClues.find? fun c => c.1 == (x,y)).map Prod.snd).getD .empty := by
  have hm := row_major_get d.boardWidth d.boardHeight x y hx hy
  have ha : (Rectangle.mk 0 0 d.boardWidth d.boardHeight).contains (x,y) = true :=
    (contains_iff _ _ _).mpr ⟨Nat.zero_le _, hx, Nat.zero_le _, hy⟩
  simp [reduction, hd, Board.at, Board.area, ha, List.getD_eq_getElem?_getD, hm]

private theorem base_succ (d : Drawing) (v : Nat) :
    d.base (v+1) = d.base v + d.branches v := by
  simp [Drawing.base, List.range_succ, List.map_append, List.sum_append]

private theorem branches_pos (d : Drawing) (v : Nat) : 0 < d.branches v := by
  unfold Drawing.branches
  omega

private theorem base_strict (d : Drawing) {u v : Nat} (huv : u < v) : d.base u < d.base v := by
  induction v with
  | zero => omega
  | succ v ih =>
    rw [base_succ]
    have hp := branches_pos d v
    rcases Nat.eq_or_lt_of_le (show u ≤ v by omega) with h | h
    · subst u; omega
    · have := ih h
      omega

private theorem base_le (d : Drawing) {u v : Nat} (huv : u ≤ v) : d.base u ≤ d.base v := by
  rcases Nat.eq_or_lt_of_le huv with h | h
  · simp [h]
  · exact Nat.le_of_lt (base_strict d h)

private theorem center_ge (d : Drawing) : 128 ≤ d.center := by unfold Drawing.center; omega

private theorem valid_vars (d : Drawing) (hd : d.valid = true) {e : Nat}
    (he : e < 3*d.clauses.length) : d.variableOf e < d.vars := by
  unfold Drawing.valid at hd
  simp only [Bool.and_eq_true] at hd
  have hCL : d.clauses.all (fun c => c.vars.length == 3 && c.vars.all (· < d.vars)) = true :=
    hd.1.1.1.1.1.1
  have hj : e/3 < d.clauses.length := by omega
  have hc : d.clauses.getD (e/3) default ∈ d.clauses := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact List.getElem_mem _
  have hh := List.all_eq_true.mp hCL _ hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hh
  unfold Drawing.variableOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show e%3 < _ by omega)]
  exact of_decide_eq_true (List.all_eq_true.mp hh.2 _ (List.getElem_mem _))

private theorem valid_order (d : Drawing) (hd : d.valid = true) {e : Nat} (he : e ∈ d.order) :
    e < 3*d.clauses.length := by
  unfold Drawing.valid at hd
  simp only [Bool.and_eq_true] at hd
  exact of_decide_eq_true (List.all_eq_true.mp hd.1.1.1.1.2 _ he)

private theorem order_complete (d : Drawing) (hd : d.valid = true) {e : Nat}
    (he : e < 3*d.clauses.length) : e ∈ d.order := by
  unfold Drawing.valid at hd
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
  have nodup := hd.1.1.1.2
  have hlen := hd.1.1.1.1.1.2
  by_contra hmissing
  have hsub : d.order ⊆ (List.range (3*d.clauses.length)).filter (· != e) := by
    intro a ha
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (of_decide_eq_true (List.all_eq_true.mp hd.1.1.1.1.2 a ha)),
      by simpa using (show a ≠ e from fun eq => hmissing (eq ▸ ha))⟩
  have hl := nodup.length_le_of_subset hsub
  have hs : ((List.range (3*d.clauses.length)).filter (· != e)).length <
      (List.range (3*d.clauses.length)).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨e, List.mem_range.mpr he, by simp⟩
  simp only [List.length_range] at hs
  omega

private theorem slot_bounds (d : Drawing) (hd : d.valid = true) {e : Nat}
    (he : e < 3*d.clauses.length) :
    d.variableOf e < d.vars ∧ d.base (d.variableOf e) ≤ d.slot e ∧
      d.slot e + 4 ≤ d.base (d.variableOf e + 1) := by
  have hv := valid_vars d hd he
  have ho := order_complete d hd he
  have hocc : e ∈ d.occurrences (d.variableOf e) := by simp [Drawing.occurrences, ho]
  have hi := List.idxOf_lt_length_of_mem hocc
  have hh : 4*(d.occurrences (d.variableOf e)).length ≤ d.branches (d.variableOf e) := by
    unfold Drawing.branches
    omega
  refine ⟨hv, Nat.le_add_right .., ?_⟩
  rw [base_succ]
  unfold Drawing.slot
  omega

private theorem layer_bounds (d : Drawing) (j : Nat) : 1 ≤ d.layer j ∧
    d.layer j ≤ d.clauses.length + 1 := by
  unfold Drawing.layer
  have h := List.length_filter_le (fun i =>
    d.sameSide i j && decide (d.lo j < d.lo i) && decide (d.hi i < d.hi j))
    (List.range d.clauses.length)
  simp only [List.length_range] at h
  omega


private theorem locate_last (d : Drawing) (hv : 0 < d.vars) :
    let v := d.vars-1
    let k := d.base d.vars-1
    d.base v ≤ k ∧ k = d.base v + (d.branches v-1) := by
  dsimp
  have h := base_succ d (d.vars-1)
  rw [show d.vars-1+1 = d.vars by omega] at h
  have hp := branches_pos d (d.vars-1)
  omega

private theorem slot_before_last (d : Drawing) (hd : d.valid = true) (e : Nat)
    (he : e < 3*d.clauses.length) : d.slot e + 4 ≤ d.base d.vars := by
  obtain ⟨hv, _, hs⟩ := slot_bounds d hd he
  have hb := base_le d (show d.variableOf e + 1 ≤ d.vars by omega)
  omega

private theorem mem_translation_area (g : Gadget) (q p : Cell) :
    p ∈ (g.translate q).area ↔ ∃ c ∈ g.area, translateCell q c = p := by
  simp [Gadget.area, Gadget.translate, List.mem_map]
  aesop

private theorem mem_translation_clues (g : Gadget) (q p : Cell) (c : Clue) :
    (p,c) ∈ (g.translate q).clues ↔ ∃ a, (a,c) ∈ g.clues ∧ translateCell q a = p := by
  simp only [Gadget.translate, List.mem_map]
  constructor
  · rintro ⟨⟨a,b⟩, ha, he⟩
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨he, rfl⟩
    exact ⟨a, ha, he⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(a,c), ha, rfl⟩

private theorem mem_reflect_area (g : Gadget) (p : Cell) :
    p ∈ g.reflect.area ↔ ∃ c ∈ g.area, (c.1,g.height-1-c.2) = p := by
  simp [Gadget.area, Gadget.reflect, List.mem_map]
  aesop

private theorem mem_reflect_clues (g : Gadget) (p : Cell) (c : Clue) :
    (p,c) ∈ g.reflect.clues ↔ ∃ a, (a,c) ∈ g.clues ∧ (a.1,g.height-1-a.2) = p := by
  simp only [Gadget.reflect, List.mem_map]
  constructor
  · rintro ⟨⟨a,b⟩, ha, he⟩
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨he, rfl⟩
    exact ⟨a, ha, he⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(a,c), ha, rfl⟩

private theorem diagram_clue_in_area (rows : List String) (ports : List Char)
    (hp : ∀ c ∈ ports, characterClue c = .empty) (p : Cell) (cl : Clue)
    (hc : (p,cl) ∈ (diagram rows ports).clues) : p ∈ (diagram rows ports).area := by
  simp only [diagram, List.mem_filterMap] at hc
  obtain ⟨⟨q,c⟩, hq, he⟩ := hc
  change (if characterClue c != .empty then some (q, characterClue c) else none) = some (p,cl) at he
  split at he
  · rename_i hn
    have hne : characterClue c ≠ .empty := by simpa using hn
    have hport : c ∉ ports := fun hm => hne (hp c hm)
    have hspace : c ≠ ' ' := by rintro rfl; exact hne (by decide)
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨(q,c), List.mem_filter.mpr ⟨hq, by simp [hspace, hport]⟩, rfl⟩
  · contradiction

private theorem diagram_area_row (rows : List String) (ports : List Char) (p : Cell)
    (hp : p ∈ (diagram rows ports).area) : p.2 < rows.length := by
  have row_bound (c : Char) (hc : (p,c) ∈ rows.zipIdx.flatMap (fun (row,y) =>
      row.toList.zipIdx.map (fun (c,x) => ((x,y),c)))) : p.2 < rows.length := by
    obtain ⟨⟨r,j⟩, hj, hm⟩ := List.mem_flatMap.mp hc
    obtain ⟨⟨a,i⟩, _, hi⟩ := List.mem_map.mp hm
    have hj' := (List.mem_zipIdx' hj).1
    simp only [Prod.mk.injEq] at hi
    exact (congrArg Prod.snd hi.1) ▸ hj'
  simp only [Gadget.area, diagram, List.mem_append, List.mem_flatten, List.mem_map] at hp
  rcases hp with ⟨⟨q,c⟩, hc, rfl⟩ | ⟨t, ⟨c, _, rfl⟩, ht⟩
  · exact row_bound c (List.mem_of_mem_filter hc)
  · obtain ⟨⟨q,a⟩, ha, rfl⟩ := List.mem_map.mp ht
    exact row_bound a (List.mem_of_mem_filter ha)

private theorem clause_area_row (a b : Nat) (neg : Bool) (p : Cell)
    (hp : p ∈ (clauseGadget a b neg).area) : p.2 < 22 := by
  unfold clauseGadget at hp
  split at hp
  · obtain ⟨q, hq, he⟩ := (mem_reflect_area _ _).mp hp
    have h22 : (diagram (clauseRows.zipIdx.map fun (s,y) =>
        let cs := s.toList
        String.ofList (cs.take 10 ++ List.replicate a (extensionChar true y) ++
          (cs.drop 10).take 6 ++ List.replicate b (extensionChar false y) ++ cs.drop 16))
        ['a','b','c']).height = 22 := by simp only [diagram, List.length_map, List.length_zipIdx]; decide
    have he' := congrArg Prod.snd he
    change _ - 1 - q.2 = p.2 at he'
    rw [h22] at he'
    omega
  · have h := diagram_area_row _ _ _ hp
    simpa only [List.length_map, List.length_zipIdx, show clauseRows.length = 22 by decide] using h

private theorem clause_clue_in_area (a b : Nat) (neg : Bool) (p : Cell) (c : Clue)
    (hc : (p,c) ∈ (clauseGadget a b neg).clues) : p ∈ (clauseGadget a b neg).area := by
  have hport : ∀ c ∈ ['a','b','c'], characterClue c = .empty := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  unfold clauseGadget at hc ⊢
  cases neg <;> simp only [Bool.false_eq_true, if_false, if_true] at hc ⊢
  · exact diagram_clue_in_area _ _ hport _ _ hc
  · obtain ⟨q,hq,he⟩ := (mem_reflect_clues _ _ _).mp hc
    exact (mem_reflect_area _ _).mpr ⟨q, diagram_clue_in_area _ _ hport _ _ hq, he⟩

private theorem placed_clause_far (d : Drawing) (j : Nat) (p : Cell)
    (hy : d.center ≤ p.2) (hy' : p.2 ≤ d.center+20) :
    p ∉ (d.placedClause j).area := by
  intro h
  obtain ⟨q,hq,he⟩ := (mem_translation_area _ _ _).mp h
  have hrow := clause_area_row _ _ _ _ hq
  have hly := layer_bounds d j
  have he' := congrArg Prod.snd he
  change (d.clauseOffset j).2 + q.2 = p.2 at he'
  unfold Drawing.clauseOffset at he'
  have hcenter := center_ge d
  split at he' <;> omega

private theorem wire_area_x (n : Nat) (p : Cell) (hp : p ∈ (wire n).area) : p.1 < 4 := by
  simp only [Gadget.area, wire, List.mem_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h
  · exact ((mem_cells _ _ _).mp (List.mem_of_mem_filter h)).2.1
  · rcases h with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> (dsimp; decide)

private theorem wire_clue_x (n : Nat) (p : Cell) (c : Clue) (hp : (p,c) ∈ (wire n).clues) : p.1 < 4 := by
  simp only [wire, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨i,_,h⟩ := hp
  rcases h with h | h | h <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj h <;> (dsimp; decide)

private theorem placed_wire_far (d : Drawing) (hd : d.valid = true) (e : Nat)
    (he : e < 3*d.clauses.length) (p : Cell) (hx : 20+6*(d.base d.vars-1) ≤ p.1+1) :
    p ∉ (d.placedWire e).area ∧ ∀ c, (p,c) ∉ (d.placedWire e).clues := by
  have hs := slot_before_last d hd e he
  have hoff : (d.wireOffset e).1 = 21+6*d.slot e := by simp [Drawing.wireOffset, Drawing.portX]
  have harea (neg : Bool) (q : Cell)
      (hq : q ∈ (if neg then (wire (d.wireLength e)).reflect else wire (d.wireLength e)).area) : q.1 < 4 := by
    split at hq
    · obtain ⟨a, ha, heq⟩ := (mem_reflect_area _ _).mp hq
      have hh := congrArg Prod.fst heq
      have hw := wire_area_x _ _ ha
      change a.1 = q.1 at hh
      omega
    · exact wire_area_x _ _ hq
  have hclue (neg : Bool) (q : Cell) (c : Clue)
      (hq : (q,c) ∈ (if neg then (wire (d.wireLength e)).reflect else wire (d.wireLength e)).clues) : q.1 < 4 := by
    split at hq
    · obtain ⟨a, ha, heq⟩ := (mem_reflect_clues _ _ _).mp hq
      have hh := congrArg Prod.fst heq
      have hw := wire_clue_x _ _ _ ha
      change a.1 = q.1 at hh
      omega
    · exact wire_clue_x _ _ _ hq
  constructor
  · intro h
    obtain ⟨q,hq,heq⟩ := (mem_translation_area _ _ _).mp h
    have hh := harea _ _ hq
    have hh' : (d.wireOffset e).1 + q.1 = p.1 := congrArg Prod.fst heq
    omega
  · intro c h
    obtain ⟨q,hq,heq⟩ := (mem_translation_clues _ _ _ _).mp h
    have hh := hclue _ _ _ hq
    have hh' : (d.wireOffset e).1 + q.1 = p.1 := congrArg Prod.fst heq
    omega


private theorem variable_area_info (n : Nat) (p : Cell) (hp : p ∈ (variableGadget n).area) :
    p.1 < 6*n ∧ (p.2 = 1 ∨ p.2 = 19 → p.1%6=1 ∨ p.1%6=2 ∨ p.1%6=3 ∨ p.1%6=4) := by
  have h' : (p.1,p.2) ∈ (variableGadget n).area := by simpa using hp
  simp [Gadget.area, variableGadget, List.mem_flatMap, List.mem_map, mem_cells] at h'
  rcases h' with h | ⟨i,hi,h⟩ | ⟨i,hi,h⟩ | ⟨i,hi,h⟩
  · omega
  all_goals rcases h with h | h | h | h <;> omega

private theorem variable_gap (n x j : Nat) (hx : x % 6 = 0 ∨ x % 6 = 5)
    (hj : j = 1 ∨ j = 19) : (x,j) ∉ (variableGadget n).area := by
  intro h
  have hh := (variable_area_info _ _ h).2 hj
  dsimp at hh
  omega

private theorem variable_clues_all (n : Nat) (p : Cell) (c : Clue)
    (h : (p,c) ∈ (variableGadget n).clues) :
    p.1 < 6*n ∧ (p.1 % 6 = 0 → p.2 = 2 ∨ p.2 = 8 ∨ p.2 = 12 ∨ p.2 = 18) ∧
    (p.1 % 6 = 1 → c = .vertical) ∧
    (p.1 % 6 = 0 → c = .vertical) := by
  rcases p with ⟨x,y⟩
  simp only [variableGadget, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ((⟨i, hi, ⟨j, hj, ⟨h₁,h₂⟩⟩ | ⟨j, hj, h | h⟩⟩ |
    ⟨i, hi, h | h | h | h⟩) | ⟨i, hi, h | h | h | h | h⟩)
  all_goals
    first | obtain ⟨h₁,h₂⟩ := h | skip
    obtain ⟨rfl,rfl⟩ := h₁
    subst c
    simp; omega

private theorem variable_clues_no_gap (n x j : Nat) (c : Clue) (hx : x%6=0)
    (hj : j=1 ∨ j=19) : ((x,j),c) ∉ (variableGadget n).clues := by
  intro h
  obtain ⟨_, he, _⟩ := variable_clues_all _ _ _ h
  have hp := he hx
  omega

private theorem variable_sheath_clue (n k i : Nat) (hk : k < n) (hi : i < 10) :
    ((6*k+1,2*i+1),.vertical) ∈ (variableGadget n).clues := by
  simp only [variableGadget, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  exact Or.inl (Or.inl ⟨k,hk,Or.inr ⟨i,hi,Or.inl ⟨⟨rfl,rfl⟩,True.intro⟩⟩⟩)

private theorem variable_outer_clue (n k j : Nat) (hk : k < n) (hj : j = 2 ∨ j = 18) :
    ((6*k,j),.vertical) ∈ (variableGadget n).clues := by
  simp only [variableGadget, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  rcases hj with rfl | rfl
  · exact Or.inl (Or.inr ⟨k,hk,Or.inl ⟨⟨rfl,rfl⟩,True.intro⟩⟩)
  · exact Or.inl (Or.inr ⟨k,hk,Or.inr (Or.inr (Or.inl ⟨⟨rfl,rfl⟩,True.intro⟩))⟩)

private theorem variable_sheath_area (n k j : Nat) (hk : k < n) (hj₁ : 1 ≤ j)
    (hj₂ : j ≤ 19) : (6*k+1,j) ∈ (variableGadget n).area := by
  simp only [Gadget.area, variableGadget, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_flatten, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  by_cases hj : 2 ≤ j ∧ j < 19
  · exact Or.inl (Or.inl ((mem_cells _ _ _).mpr ⟨by dsimp; omega, by dsimp; omega,hj⟩))
  · have h : j=1 ∨ j=19 := by omega
    rcases h with rfl | rfl
    · exact Or.inl (Or.inr ⟨k,hk,Or.inl rfl⟩)
    · exact Or.inl (Or.inr ⟨k,hk,Or.inr (Or.inr (Or.inl rfl))⟩)


private theorem term_clue_in_area (neg : Bool) (p : Cell) (c : Clue) :
    (p,c) ∈ (if neg then terminator.reflect else terminator).clues →
      p ∈ (if neg then terminator.reflect else terminator).area := by
  have htab : ∀ a ∈ terminator.clues, a.1 ∈ terminator.area := by decide
  cases neg
  · exact fun h => htab (p,c) h
  · intro h
    obtain ⟨q,hq,heq⟩ := (mem_reflect_clues terminator _ _).mp h
    exact (mem_reflect_area terminator _).mpr ⟨q, htab _ hq, heq⟩

private theorem term_rows (neg : Bool) (p : Cell)
    (hp : p ∈ (if neg then terminator.reflect else terminator).area) :
    p.2 ≤ 10 ∧ (p.2 = (if neg then 0 else 10) → p.1 = 2 ∨ p.1 = 3) := by
  have pos : ∀ q ∈ terminator.area, q.2 ≤ 10 ∧ (q.2 = 10 → q.1 = 2 ∨ q.1 = 3) := by decide
  have ref : ∀ q ∈ terminator.reflect.area, q.2 ≤ 10 ∧ (q.2 = 0 → q.1 = 2 ∨ q.1 = 3) := by decide
  cases neg
  · exact pos _ hp
  · exact ref _ hp

private theorem term_parts (d : Drawing) (g : Gadget) (hg : g ∈ d.terminators) :
    ∃ v < d.vars, ∃ i < d.branches v, ∃ neg : Bool,
      g = (if neg then terminator.reflect else terminator).translate
        (20+6*(d.base v+i), if neg then d.center+19 else d.center-9) := by
  simp only [Drawing.terminators, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hg
  obtain ⟨v, hv, i, hi, neg, _, he⟩ := hg
  refine ⟨v,hv,i,hi,neg,?_⟩
  split at he
  · contradiction
  · exact (Option.some.inj he).symm

private theorem term_far (d : Drawing) {g : Gadget} (hg : g ∈ d.terminators)
    (x j : Nat) (h₁ : 1 ≤ j) (h₂ : j ≤ 19) (hmod : x%6=1 ∨ x%6=2 ∨ x%6=3) :
    (x,d.center+j) ∉ g.area ∧ ∀ c, ((x,d.center+j),c) ∉ g.clues := by
  obtain ⟨v,_,i,_,neg,rfl⟩ := term_parts d _ hg
  have hc := center_ge d
  have no (q : Cell) (hq : q ∈ (if neg then terminator.reflect else terminator).area)
      (he : translateCell (20+6*(d.base v+i), if neg then d.center+19 else d.center-9) q =
        (x,d.center+j)) : False := by
    have h := term_rows neg q hq
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    change 20+6*(d.base v+i)+q.1 = x at hx
    change (if neg then d.center+19 else d.center-9)+q.2 = d.center+j at hy
    -- The input coordinates are shifted by 20 columns, so the two port
    -- columns occur at residues 4 and 5.
    have hbad (hq' : q.1 = 2 ∨ q.1 = 3) : False := by omega
    cases neg <;> simp at hy h
    · exact hbad (h.2 (by omega))
    · exact hbad (h.2 (by omega))
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := (mem_translation_area _ _ _).mp h
    exact no q hq he
  · intro c h
    obtain ⟨q,hq,he⟩ := (mem_translation_clues _ _ _ _).mp h
    exact no q (term_clue_in_area neg q c hq) he

private theorem no_outer_right (d : Drawing) (hd : d.valid = true) (p : Cell)
    (hx : 20+6*(d.base d.vars-1) ≤ p.1+1) : p ∉ d.outerCells := by
  intro hp
  unfold Drawing.outerCells at hp
  obtain ⟨e, he, hr⟩ := List.mem_flatMap.mp hp
  have hs := slot_before_last d hd e (valid_order d hd he)
  rcases List.mem_append.mp hr with hh | hh
  all_goals
    have h := ((mem_cells _ _ _).mp hh).2.1
    simp only [Drawing.portX] at h
    omega

private theorem last_term_reserved (d : Drawing) (hd : d.valid = true) (hv : 0 < d.vars) (neg : Bool) :
    (20+6*(d.base d.vars-1),d.center+(if neg then 20 else 0)) ∈ d.reserved := by
  let v := d.vars-1
  let i := d.branches v-1
  have hv' : v < d.vars := by dsimp [v]; omega
  have hi : i < d.branches v := by have := branches_pos d v; dsimp [i]; omega
  have hloc : d.base d.vars-1 = d.base v+i := (locate_last d hv).2
  have hu : (d.order.any fun e => d.slot e == d.base v+i &&
      (d.clauses.getD (e/3) default).negative == neg) = false := by
    cases h : d.order.any _
    · rfl
    · obtain ⟨e, he, hh⟩ := List.any_eq_true.mp h
      have hs := slot_before_last d hd e (valid_order d hd he)
      simp only [Bool.and_eq_true, beq_iff_eq] at hh
      omega
  let g := (if neg then terminator.reflect else terminator).translate
    (20+6*(d.base v+i), if neg then d.center+19 else d.center-9)
  have hg : g ∈ d.terminators := by
    unfold Drawing.terminators
    refine List.mem_flatMap.mpr ⟨v,List.mem_range.mpr hv',List.mem_flatMap.mpr
      ⟨i,List.mem_range.mpr hi,List.mem_filterMap.mpr ⟨neg, by cases neg <;> simp,?_⟩⟩⟩
    simp only [hu, Bool.false_eq_true, if_false]
    rfl
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨g, ?_, ?_⟩
  · simp only [Drawing.gadgets, List.mem_append]; exact Or.inr hg
  · apply (mem_translation_area _ _ _).mpr
    have hc := center_ge d
    cases neg
    · refine ⟨(0,9), by decide, ?_⟩
      simp only [translateCell, Nat.add_zero, Prod.mk.injEq, Bool.false_eq_true, if_false]
      omega
    · refine ⟨(0,1), by decide, ?_⟩
      simp only [translateCell, Nat.add_zero, Prod.mk.injEq, if_true]
      rw [hloc]
      exact ⟨rfl,True.intro⟩

private theorem gap_reserved (d : Drawing) (hd : d.valid = true)
    (j : Nat) (hj : j=1 ∨ j=19) (δ : Nat) (hδ : δ ≤ 1) :
    (20+6*(d.base d.vars-1)-δ,d.center+j) ∉ d.reserved := by
  let p : Cell := (20+6*(d.base d.vars-1)-δ,d.center+j)
  have hlarge : 20+6*(d.base d.vars-1) ≤ p.1+1 := by dsimp [p]; omega
  intro hr
  rcases List.mem_append.mp hr with hg | ho
  · obtain ⟨g,hg,hp⟩ := List.mem_flatMap.mp hg
    simp only [Drawing.gadgets, List.mem_append] at hg
    rcases hg with ((h | h) | h) | h
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      obtain ⟨q,hq,he⟩ := (mem_translation_area _ _ _).mp hp
      have hx : 20+6*d.base v+q.1 = p.1 := congrArg Prod.fst he
      have hy : d.center+q.2 = p.2 := congrArg Prod.snd he
      have hx' : q.1%6=0 ∨ q.1%6=5 := by dsimp [p] at hx; omega
      have hy' : q.2=j := by dsimp [p] at hy; omega
      subst j
      exact variable_gap _ _ _ hx' hj (by cases q; exact hq)
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
      exact placed_clause_far d k p (by dsimp [p]; omega) (by dsimp [p]; omega) hp
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact (placed_wire_far d hd e (List.mem_range.mp he) p hlarge).1 hp
    · have tt := term_far d h p.1 j (by omega) (by omega) (by dsimp [p]; omega)
      exact tt.1 hp
  · exact no_outer_right d hd p hlarge ho


private theorem right_branch_area (d : Drawing) (hv : 0 < d.vars) (j : Nat)
    (h₁ : 1 ≤ j) (h₂ : j ≤ 19) : (21+6*(d.base d.vars-1),d.center+j) ∈ d.reserved := by
  let v := d.vars-1
  let k := d.branches v-1
  have hi : v < d.vars := by dsimp [v]; omega
  have hk : k < d.branches v := by have := branches_pos d v; dsimp [k]; omega
  have he : d.base d.vars-1 = d.base v+k := (locate_last d hv).2
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨d.placedVariable v, ?_, ?_⟩
  · simp only [Drawing.gadgets, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨v, List.mem_range.mpr hi, rfl⟩)))
  · refine (mem_translation_area _ _ _).mpr ⟨(6*k+1,j), variable_sheath_area _ _ _ hk h₁ h₂, ?_⟩
    simp only [translateCell, Prod.mk.injEq]
    rw [he]
    exact ⟨by omega,True.intro⟩

private theorem last_middle_area (d : Drawing) (hv : 0 < d.vars) (j : Nat)
    (h₁ : 2 ≤ j) (h₂ : j < 19) : (20+6*(d.base d.vars-1),d.center+j) ∈ d.reserved := by
  let v := d.vars-1
  let k := d.branches v-1
  have hi : v < d.vars := by dsimp [v]; omega
  have hk : k < d.branches v := by have := branches_pos d v; dsimp [k]; omega
  have he : d.base d.vars-1 = d.base v+k := (locate_last d hv).2
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨d.placedVariable v, ?_, ?_⟩
  · simp only [Drawing.gadgets, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨v, List.mem_range.mpr hi, rfl⟩)))
  · refine (mem_translation_area _ _ _).mpr ⟨(6*k,j), ?_, ?_⟩
    · simp only [variableGadget, Gadget.area, List.mem_append]
      exact Or.inl (Or.inl ((mem_cells _ _ _).mpr ⟨by dsimp; omega, by dsimp; omega, h₁, h₂⟩))
    · simp only [translateCell, Prod.mk.injEq]
      rw [he]
      exact ⟨by omega,True.intro⟩

private theorem last_offset_bounds (d : Drawing) (j : Nat) (hj : j ≤ 20) :
    21+6*(d.base d.vars-1) < d.boardWidth ∧ d.center+j < d.boardHeight := by
  have hc := center_ge d
  unfold Drawing.boardWidth Drawing.boardHeight
  omega

private theorem find_of_matches {α β : Type} (xs : List α) (pred : α → Bool)
    (val : α → β) (b : β) (hex : ∃ a ∈ xs, pred a = true)
    (hall : ∀ a ∈ xs, pred a = true → val a = b) : (xs.find? pred).map val = some b := by
  cases hh : xs.find? pred with
  | none =>
    obtain ⟨a, ha, hp⟩ := hex
    exact ((List.find?_eq_none.mp hh) a ha hp).elim
  | some a => simpa using hall a (List.mem_of_find?_eq_some hh) (List.find?_some hh)

private theorem variable_clue_at_last (d : Drawing) (hd : d.valid = true) (hv : 0 < d.vars)
    (δ j : Nat) (hδ : δ ≤ 1) (hj : j ≤ 19)
    (h : (δ=0 ∧ (j=2 ∨ j=18)) ∨ (δ=1 ∧ ∃ i < 10, j=2*i+1)) :
    (reduction d).at (20+6*(d.base d.vars-1)+δ,d.center+j) = .vertical := by
  let p : Cell := (20+6*(d.base d.vars-1)+δ,d.center+j)
  let v := d.vars-1
  let k := d.branches v-1
  have hi : v < d.vars := by dsimp [v]; omega
  have hk : k < d.branches v := by have := branches_pos d v; dsimp [k]; omega
  have he : d.base d.vars-1 = d.base v+k := (locate_last d hv).2
  have hp : (p,.vertical) ∈ (d.placedVariable v).clues := by
    refine (mem_translation_clues _ _ _ _).mpr ⟨(6*k+δ,j), ?_, ?_⟩
    · rcases h with ⟨rfl,hj⟩ | ⟨rfl,i,hi,rfl⟩
      · simpa using variable_outer_clue _ _ _ hk hj
      · exact variable_sheath_clue _ _ _ hk hi
    · simp only [translateCell, p, Prod.mk.injEq]
      rw [he]
      exact ⟨by omega,True.intro⟩
  let vs := (List.range d.vars).flatMap (fun v => (d.placedVariable v).clues)
  have hvs : (vs.find? fun c => c.1 == p).map Prod.snd = some Clue.vertical := by
    apply find_of_matches
    · exact ⟨(p,.vertical),List.mem_flatMap.mpr ⟨v,List.mem_range.mpr hi,hp⟩, by simp⟩
    · rintro ⟨q,c⟩ hq hm
      simp only [beq_iff_eq] at hm
      subst q
      obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hq
      obtain ⟨a,ha,heq⟩ := (mem_translation_clues _ _ _ _).mp hu
      have hh : 20+6*d.base u+a.1 = p.1 := congrArg Prod.fst heq
      obtain ⟨_, _, h₁, h₂⟩ := variable_clues_all _ _ _ ha
      have hm : a.1 % 6 = 0 ∨ a.1 % 6 = 1 := by dsimp [p] at hh; omega
      exact hm.elim h₂ h₁
  have hbounds := last_offset_bounds d j (by omega)
  change (reduction d).at p = .vertical
  rw [board_reduction_at d hd p.1 p.2 (by dsimp [p]; omega) hbounds.2]
  simp only [Drawing.allClues, Drawing.gadgets, List.flatMap_append, List.flatMap_map,
    List.find?_append]
  change ((((((vs.find? _).or _).or _).or _).or _).map _).getD _ = _
  cases hfind : vs.find? (fun c => c.1 == p) with
  | none => simp [hfind] at hvs
  | some c =>
    simp only [hfind, Option.map_some, Option.some.injEq] at hvs
    simpa [hfind, Option.or] using hvs

private theorem no_gadget_clue_gap (d : Drawing) (hd : d.valid = true) (j : Nat)
    (hj : j=1 ∨ j=19) (c : Clue) (g : Gadget) (hg : g ∈ d.gadgets) :
    ((20+6*(d.base d.vars-1),d.center+j),c) ∉ g.clues := by
  let p : Cell := (20+6*(d.base d.vars-1),d.center+j)
  simp only [Drawing.gadgets, List.mem_append] at hg
  rcases hg with ((h | h) | h) | h
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    intro hc
    obtain ⟨q,hq,he⟩ := (mem_translation_clues _ _ _ _).mp hc
    have hx : 20+6*d.base v+q.1 = p.1 := congrArg Prod.fst he
    have hy : d.center+q.2 = p.2 := congrArg Prod.snd he
    have hx' : q.1%6=0 := by dsimp [p] at hx; omega
    have hy' : q.2=j := by dsimp [p] at hy; omega
    subst j
    exact variable_clues_no_gap _ _ _ c hx' hj (by cases q; exact hq)
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    intro hc
    obtain ⟨q,hq,he⟩ := (mem_translation_clues _ _ _ _).mp hc
    have hp := (mem_translation_area _ _ _).mpr ⟨q, clause_clue_in_area _ _ _ _ _ hq, he⟩
    exact placed_clause_far d k p (by dsimp [p]; omega) (by dsimp [p]; omega) hp
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact (placed_wire_far d hd e (List.mem_range.mp he) p (by dsimp [p]; omega)).2 c
  · exact (term_far d h p.1 j (by omega) (by omega) (by dsimp [p]; omega)).2 c


private theorem free_strip_info (w h : Nat) (occupied : List Cell) (r : Rectangle)
    (hr : r ∈ freeStrips w h occupied) :
    r.top < h ∧ r.left < r.right ∧ r.right ≤ w ∧ r.bottom = r.top+1 ∧
    (∀ x, r.left ≤ x → x < r.right → (x,r.top) ∉ occupied) ∧
    (r.right < w → (r.right,r.top) ∈ occupied) ∧
    (r.left ≠ 0 → (r.left-1,r.top) ∈ occupied) := by
  unfold freeStrips at hr
  obtain ⟨y, hy, hm⟩ := List.mem_flatMap.mp hr
  obtain ⟨l, hl, hg⟩ := List.mem_filterMap.mp hm
  have hY := List.mem_range.mp hy
  have hL := List.mem_range.mp hl
  split at hg
  · rename_i hgood
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hgood
    injection hg with hg
    subst r
    dsimp only
    let p : Nat → Bool := fun k => occupied.contains (l+k,y)
    have hp0 : p 0 = false := by simpa [p] using hgood.1
    have hh : l = 0 ∨ (l-1,y) ∈ occupied := by simpa using hgood.2
    change y < h ∧ l < ((List.range (w-l)).find? p).getD (w-l) + l ∧ _
    cases hfind : (List.range (w-l)).find? p with
    | none =>
      simp only [Option.getD_none]
      have hn := List.find?_eq_none.mp hfind
      refine ⟨hY, by omega, by omega, True.intro, ?_, ?_, fun hne => hh.resolve_left hne⟩
      · intro x hx₁ hx₂ he
        have hm : x-l ∈ List.range (w-l) := List.mem_range.mpr (by omega)
        apply hn _ hm
        simpa [p, show l+(x-l)=x by omega] using he
      · omega
    | some k =>
      simp only [Option.getD_some]
      have hk := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hktrue := List.find?_some hfind
      have hkpos : 0 < k := by
        by_contra! hh
        have he : k=0 := by omega
        rw [he,hp0] at hktrue
        contradiction
      obtain ⟨_, i, hi, hv, hp⟩ := List.find?_eq_some_iff_getElem.mp hfind
      rw [List.getElem_range] at hv
      subst i
      refine ⟨hY, by omega, by omega, True.intro, ?_, ?_, fun hne => hh.resolve_left hne⟩
      · intro x hx₁ hx₂ he
        have h := hp (x-l) (by omega)
        rw [List.getElem_range] at h
        have ht : p (x-l) = true := by simpa [p, show l+(x-l)=x by omega] using he
        simp [ht] at h
      · intro _
        simpa [p, Nat.add_comm] using hktrue
  · contradiction

private theorem free_strip_exists (w h : Nat) (occupied : List Cell) (l r y : Nat)
    (hy : y < h) (hlr : l < r) (hrw : r < w)
    (hfree : ∀ x, l ≤ x → x < r → (x,y) ∉ occupied)
    (hleft : l = 0 ∨ (l-1,y) ∈ occupied) (hright : (r,y) ∈ occupied) :
    Rectangle.mk l y r (y+1) ∈ freeStrips w h occupied := by
  unfold freeStrips
  refine List.mem_flatMap.mpr ⟨y,List.mem_range.mpr hy,List.mem_filterMap.mpr
    ⟨l,List.mem_range.mpr (by omega),?_⟩⟩
  have h0 := hfree l (by omega) hlr
  have hguard : (!occupied.contains (l,y) && (l == 0 || occupied.contains (l-1,y))) = true := by
    simp [h0, hleft]
  rw [if_pos hguard]
  have hfind : ((List.range (w-l)).find? fun k => occupied.contains (l+k,y)) = some (r-l) := by
    apply List.find?_eq_some_iff_getElem.mpr
    have hi : r-l < (List.range (w-l)).length := by simp; omega
    refine ⟨?_, r-l, hi, List.getElem_range hi, ?_⟩
    · simpa [show l+(r-l)=r by omega] using hright
    · intro j hj
      rw [List.getElem_range]
      simpa using hfree (l+j) (by omega) (by omega)
  rw [hfind]
  simp only [Option.getD_some, Option.some.injEq, Rectangle.mk.injEq]
  simp [show r-l+l=r by omega]

private theorem has_short_filler (w h : Nat) (occupied : List Cell) (l r y : Nat)
    (hy : y+1 < h)
    (hstrip : Rectangle.mk l y r (y+1) ∈ freeStrips w h occupied)
    (hprev : Rectangle.mk l (y-1) r y ∉ freeStrips w h occupied)
    (hnext : Rectangle.mk l (y+1) r (y+2) ∉ freeStrips w h occupied) :
    Rectangle.mk l y r (y+1) ∈ joinStrips h (freeStrips w h occupied) := by
  unfold joinStrips
  refine List.mem_filterMap.mpr ⟨⟨l,y,r,y+1⟩,hstrip,?_⟩
  simp only [hprev, List.contains_eq_mem, decide_false, Bool.and_false, Bool.false_eq_true, if_false]
  have hfind : ((List.range (h-y)).find? fun k =>
      !(freeStrips w h occupied).contains ⟨l,y+k,r,y+k+1⟩) = some 1 := by
    apply List.find?_eq_some_iff_getElem.mpr
    have h1 : 1 < (List.range (h-y)).length := by simp; omega
    refine ⟨by simp [hnext, Nat.add_assoc], 1, h1, List.getElem_range h1, ?_⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    simp [List.getElem_range, hstrip]
  simp only [List.contains_eq_mem] at hfind
  rw [hfind]
  rfl


private theorem insert_last_filler (d : Drawing) (hd : d.valid = true) (hv : 0 < d.vars)
    (j : Nat) (hj : j=1 ∨ j=19) : ∃ r ∈ d.fillerRectangles,
      (r.right-1,r.top) = (20+6*(d.base d.vars-1),d.center+j) ∧ aspectClue r = .horizontal := by
  let x := 20+6*(d.base d.vars-1)
  let y := d.center+j
  let w := d.boardWidth
  let h := d.boardHeight
  let p := d.reserved
  let r := x+1
  have hY : y+1 < h := (last_offset_bounds d (j+1) (by omega)).2
  have hR : r < w := by
    have hh := (last_offset_bounds d j (by omega)).1
    dsimp [r,x,w]; omega
  have hr : (r,y) ∈ p := by
    have hh := right_branch_area d hv j (by omega) (by omega)
    have e : r = 21+6*(d.base d.vars-1) := by dsimp [r,x]; omega
    rw [e]; exact hh
  have hx : 20 ≤ x := by dsimp [x]; omega
  have hx0 : (x,y) ∉ p := by simpa [x,y,p] using gap_reserved d hd j hj 0 (by decide)
  have hx1 : (x-1,y) ∉ p := by simpa [x,y,p] using gap_reserved d hd j hj 1 (by decide)
  have left_exists : ∃ l ≤ x-1, (l=0 ∨ (l-1,y) ∈ p) ∧
      ∀ t, l ≤ t → t ≤ x → (t,y) ∉ p := by
    let pred : Nat → Prop := fun l => l ≤ x-1 ∧ ∀ t, l ≤ t → t ≤ x → (t,y) ∉ p
    have hpred : ∃ l, pred l := by
      refine ⟨x-1, by omega, ?_⟩
      intro t ht ht'
      have : t=x-1 ∨ t=x := by omega
      rcases this with e | e
      · simpa [e] using hx1
      · simpa [e] using hx0
    have min_exists (i : Nat) (hi : pred i) : ∃ l, pred l ∧ ∀ k < l, ¬pred k := by
      induction i using Nat.strongRecOn with
      | ind i ih =>
        by_cases hsmall : ∃ k < i, pred k
        · obtain ⟨k,hki,hk⟩ := hsmall
          exact ih k hki hk
        · exact ⟨i,hi,fun k hk hp => hsmall ⟨k,hk,hp⟩⟩
    obtain ⟨i,hi⟩ := hpred
    obtain ⟨l,hl,hmin⟩ := min_exists i hi
    refine ⟨l,hl.1,?_,hl.2⟩
    by_cases hzero : l=0
    · exact Or.inl hzero
    · refine Or.inr ?_
      by_contra hmissing
      refine hmin (l-1) (by omega) ⟨by have := hl.1; omega,?_⟩
      intro t ht ht'
      by_cases hco : l ≤ t
      · exact hl.2 t hco ht'
      · have he : t=l-1 := by omega
        exact he.symm ▸ hmissing
  obtain ⟨l,hl₁,hl₂,hfree⟩ := left_exists
  have hstrip : Rectangle.mk l y r (y+1) ∈ freeStrips w h p :=
    free_strip_exists w h p l r y (by omega) (by dsimp [r]; omega) hR
      (fun t ht htr => hfree t ht (by dsimp [r] at htr; omega)) hl₂ hr
  have below : (x,y+1) ∈ p := by
    rcases hj with h | h
    · have hh := last_middle_area d hv 2 (by decide) (by decide)
      simpa [x,y,p,h] using hh
    · simpa [x,y,p,h,Nat.add_assoc] using last_term_reserved d hd hv true
  have above : (x,y-1) ∈ p := by
    rcases hj with hj | hj
    · simpa [x,y,p,hj] using last_term_reserved d hd hv false
    · have hh := last_middle_area d hv 18 (by decide) (by decide)
      simpa [x,y,p,hj, Nat.add_sub_assoc] using hh
  have hnext : Rectangle.mk l (y+1) r (y+2) ∉ freeStrips w h p := by
    intro hh
    have hn := (free_strip_info w h p _ hh).2.2.2.2.1 x (by dsimp; omega) (by dsimp [r]; omega)
    exact hn below
  have hprev : Rectangle.mk l (y-1) r y ∉ freeStrips w h p := by
    intro hh
    have hn := (free_strip_info w h p _ hh).2.2.2.2.1 x (by dsimp; omega) (by dsimp [r]; omega)
    exact hn above
  have hfill := has_short_filler w h p l r y hY hstrip hprev hnext
  refine ⟨⟨l,y,r,y+1⟩,hfill,?_,?_⟩
  · rfl
  · simp [aspectClue, Rectangle.width, Rectangle.height, show 1 < r-l by dsimp [r]; omega]
    omega


private theorem filler_at_gap (d : Drawing) (hd : d.valid = true) (hv : 0 < d.vars)
    (j : Nat) (hj : j=1 ∨ j=19) :
    (reduction d).at (20+6*(d.base d.vars-1),d.center+j) = .horizontal := by
  let x := 20+6*(d.base d.vars-1)
  let y := d.center+j
  let p : Cell := (x,y)
  let markers := d.gadgets.flatMap Gadget.clues
  let f := fun r : Rectangle => ((r.right-1,r.top), aspectClue r)
  let fills := d.fillerRectangles.map f
  have noG : (markers.find? fun c => c.1 == p) = none := by
    apply List.find?_eq_none.mpr
    rintro ⟨q,c⟩ hq heq
    have eq : q = p := by simpa using heq
    subst q
    obtain ⟨g,hg,hc⟩ := List.mem_flatMap.mp hq
    exact no_gadget_clue_gap d hd j hj c g hg hc
  obtain ⟨r₀,hr₀,he₀,hc₀⟩ := insert_last_filler d hd hv j hj
  have mat : ∀ a ∈ fills, (a.1 == p) = true → a.2 = .horizontal := by
    intro a ha he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    have hab : (r.right-1,r.top) = p := by simpa [f] using he
    have hy : r.top = y := congrArg Prod.snd hab
    have hx : r.right-1 = x := congrArg Prod.fst hab
    unfold Drawing.fillerRectangles joinStrips at hr
    obtain ⟨s,hs,hq⟩ := List.mem_filterMap.mp hr
    dsimp only at hq
    split at hq
    · contradiction
    · injection hq with hq
      subst r
      dsimp only at hx hy ⊢
      have hRight : s.right = x+1 := by dsimp [x] at hx ⊢; omega
      have ht := free_strip_info d.boardWidth d.boardHeight d.reserved s hs
      have hg : (x-1,y) ∉ d.reserved := by
        exact gap_reserved d hd j hj 1 (by decide)
      have hp : s.left ≤ x-1 := by
        by_contra! hcontra
        have hleft : s.left = x := by omega
        have hh := ht.2.2.2.2.2.2 (by dsimp [x] at hleft; omega)
        exact hg (by simpa only [hleft,hy] using hh)
      have hrow : Rectangle.mk s.left (s.top+1) s.right (s.top+2) ∉
          freeStrips d.boardWidth d.boardHeight d.reserved := by
        intro hr
        have hm := free_strip_info d.boardWidth d.boardHeight d.reserved _ hr
        have hno := hm.2.2.2.2.1 x (by change s.left ≤ x; omega)
          (by change x < s.right; omega)
        have hb : (x,y+1) ∈ d.reserved := by
          rcases hj with h | h
          · simpa [x,y,h] using last_middle_area d hv 2 (by decide) (by decide)
          · simpa [x,y,h,Nat.add_assoc] using last_term_reserved d hd hv true
        exact hno (by simpa only [hy] using hb)
      have hh : s.top+1 < d.boardHeight := by
        have hh := (last_offset_bounds d (j+1) (by omega)).2
        simpa [hy,y,Nat.add_assoc] using hh
      have hstrip : Rectangle.mk s.left s.top s.right (s.top+1) ∈
          freeStrips d.boardWidth d.boardHeight d.reserved := by
        cases s with
        | mk l t r bot =>
          have he := ht.2.2.2.1
          change bot = t+1 at he
          subst bot
          exact hs
      have hfind : ((List.range (d.boardHeight-s.top)).find? fun k =>
          !(freeStrips d.boardWidth d.boardHeight d.reserved).contains
            ⟨s.left,s.top+k,s.right,s.top+k+1⟩) = some 1 := by
        apply List.find?_eq_some_iff_getElem.mpr
        have h1 : 1 < (List.range (d.boardHeight-s.top)).length := by simp; omega
        refine ⟨by simp [hrow, Nat.add_assoc], 1, h1, List.getElem_range h1, ?_⟩
        intro k hk
        have : k=0 := by omega
        subst k
        simp [List.getElem_range, hstrip]
      unfold f aspectClue Rectangle.width Rectangle.height
      dsimp only
      rw [hfind]
      have hW : 1 < s.right-s.left := by omega
      simp [hW, show s.top+1-s.top=1 by omega, show s.right-s.left≠1 by omega]
  have hf : (fills.find? fun c => c.1 == p).map Prod.snd = some Clue.horizontal := by
    apply find_of_matches _ _ _ _ _ mat
    refine ⟨f r₀, List.mem_map.mpr ⟨r₀,hr₀,rfl⟩,?_⟩
    change ((r₀.right-1,r₀.top) == p) = true
    exact beq_iff_eq.mpr he₀
  have hB := last_offset_bounds d j (by omega)
  change (reduction d).at p = .horizontal
  rw [board_reduction_at d hd p.1 p.2 (by dsimp [p,x]; omega) hB.2]
  change (((markers ++ fills).find? _).map _).getD _ = _
  rw [List.find?_append, noG]
  change ((fills.find? _).map _).getD _ = _
  rw [hf]
  rfl

private theorem empty_drawing (d : Drawing) (hd : d.valid = true) (hv : d.vars = 0) :
    d.clauses = [] ∧ d.order = [] := by
  have hc : d.clauses.length = 0 := by
    by_contra h
    have := valid_vars d hd (e := 0) (by omega)
    omega
  have he : d.clauses = [] := List.eq_nil_iff_length_eq_zero.mpr hc
  have ho : d.order = [] := by
    apply List.eq_nil_iff_length_eq_zero.mpr
    unfold Drawing.valid at hd
    simp only [Bool.and_eq_true, beq_iff_eq] at hd
    exact hd.1.1.1.1.1.2.trans (by omega)
  exact ⟨he,ho⟩

private theorem empty_positions (d : Drawing) (hd : d.valid = true) (hv : d.vars = 0)
    (x y : Nat) (hx : x < d.boardWidth) (hy : y < d.boardHeight)
    (hc : (reduction d).at (x,y) ≠ .empty) : x=d.boardWidth-1 := by
  obtain ⟨he,ho⟩ := empty_drawing d hd hv
  have hg : d.gadgets = [] := by
    simp [Drawing.gadgets, Drawing.terminators,hv,he]
  have hp : d.reserved = [] := by simp [Drawing.reserved, hg, Drawing.outerCells,ho]
  rw [board_reduction_at d hd x y hx hy] at hc
  cases hf : d.allClues.find? (fun c => c.1 == (x,y)) with
  | none => simp [hf] at hc
  | some a =>
    have hm := List.mem_of_find?_eq_some hf
    have heq : a.1 = (x,y) := by simpa using List.find?_some hf
    simp only [Drawing.allClues,hg,List.flatMap_nil,List.nil_append] at hm
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    have hx' : r.right-1 = x := congrArg Prod.fst heq
    unfold Drawing.fillerRectangles joinStrips at hr
    rw [hp] at hr
    obtain ⟨s,hs,hq⟩ := List.mem_filterMap.mp hr
    dsimp only at hq
    split at hq
    · contradiction
    · injection hq with hq
      subst r
      change s.right-1=x at hx'
      have hh := free_strip_info d.boardWidth d.boardHeight [] s hs
      have hr : s.right = d.boardWidth := by
        have hn : ¬s.right < d.boardWidth := by simpa using hh.2.2.2.2.2.1
        omega
      omega

private theorem wire_forces_variables (d : Drawing) (hd : d.valid = true) (offset : Cell)
    (n : Nat) (hn : 0 < n) (hemb : ((wire n).translate offset).embedded (reduction d)) : 0 < d.vars := by
  have hArea (x : Nat) (hx : x = 0 ∨ x = 3) : (x,1) ∈ (wire n).area := by
    by_cases h : n=1
    · subst n
      rcases hx with rfl | rfl <;> decide
    · apply List.mem_append_left
      apply List.mem_filter.mpr
      refine ⟨(mem_cells _ _ _).mpr ⟨Nat.zero_le _, by dsimp; omega, by dsimp; decide, by dsimp; omega⟩, ?_⟩
      rcases hx with rfl | rfl <;> simp [show 1 < 2*n by omega]
  let p := translateCell offset (0,1)
  let q := translateCell offset (3,1)
  have ha : p ∈ ((wire n).translate offset).area := (mem_translation_area _ _ _).mpr
    ⟨(0,1), hArea 0 (Or.inl rfl),rfl⟩
  have hq : q ∈ ((wire n).translate offset).area := (mem_translation_area _ _ _).mpr
    ⟨(3,1), hArea 3 (Or.inr rfl),rfl⟩
  have hpdata := List.all_eq_true.mp hemb p ha
  have hqdata := List.all_eq_true.mp hemb q hq
  simp only [Bool.and_eq_true,beq_iff_eq] at hpdata hqdata
  have hpvertical : ((wire n).translate offset).at p = .vertical := by
    unfold Gadget.at Gadget.translate wire
    cases n with
    | zero => omega
    | succ n =>
      rw [List.range_succ_eq_map]
      simp [p]
  by_contra! hv
  have hv0 : d.vars=0 := by omega
  have dh : (reduction d).width = d.boardWidth ∧ (reduction d).height = d.boardHeight := by
    simp [reduction, hd]
  have hpbound := ((contains_iff (reduction d).area _ _).mp hpdata.1).2.1
  have hqbound := (contains_iff (reduction d).area _ _).mp hqdata.1
  change p.1 < (reduction d).width at hpbound
  have hpy := ((contains_iff (reduction d).area _ _).mp hpdata.1).2.2.2
  change p.2 < (reduction d).height at hpy
  have hqx := hqbound.2.1
  change q.1 < (reduction d).width at hqx
  rw [dh.1] at hpbound hqx
  rw [dh.2] at hpy
  have hc : (reduction d).at p ≠ .empty := by rw [hpdata.2,hpvertical]; decide
  have hh := empty_positions d hd hv0 p.1 p.2 hpbound hpy hc
  dsimp [p,q,translateCell] at hh hqx
  omega

end TatamibariWire

open TatamibariWire in
theorem solution (b : Board) (offset : Cell) (n : Nat) (hn : 0 < n)
    (hambient : admissibleAmbient b)
    (hemb : ((wire n).translate offset).embedded b) (_hsafe : safelyPlaced b offset n)
    (rs : List Rectangle) (hsol : b.isSolution rs = true) :
    ∃ down : Bool, wireHasParity offset n rs down := by
  obtain ⟨d,hd,rfl⟩ := hambient
  have hv := wire_forces_variables d hd offset n hn hemb
  exfalso
  let x := 20+6*(d.base d.vars-1)
  let y := d.center
  apply sheath_obstruction hsol x y
  · exact filler_at_gap d hd hv 1 (Or.inl rfl)
  · simpa [x,y] using variable_clue_at_last d hd hv 0 2 (by decide) (by decide)
      (Or.inl ⟨rfl,Or.inl rfl⟩)
  · simpa [x,y] using variable_clue_at_last d hd hv 0 18 (by decide) (by decide)
      (Or.inl ⟨rfl,Or.inr rfl⟩)
  · exact filler_at_gap d hd hv 19 (Or.inr rfl)
  · intro i hi
    simpa [x,y,Nat.add_assoc] using variable_clue_at_last d hd hv 1 (2*i+1) (by decide) (by omega)
      (Or.inr ⟨rfl,i,hi,rfl⟩)
