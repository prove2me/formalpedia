-- Prove2me | solution 1 for IPPComplexities.Unconditional.Diag.imp_to_w
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:47:18.017153+00:00
-- url     : https://prove2.me/submissions/9b7a0c15-5dbf-4c2e-a50c-fa20aefdedaf

import Definitions.hex_58.hex_da.Def_IPPComplexities_Unconditional_DiagLang
namespace IPPComplexities.Unconditional.Diag
namespace Imp
open Function
theorem wout {p : WProg} {c c' c'' : ℕ → ℕ} {i i' : List Bool} {t t' : ℕ}
    (h : WEval p c i c' i' t) (hc : ∀ j, c' j = c'' j) (ht : t = t') : WEval p c i c'' i' t' := by
  have : c' = c'' := funext hc
  subst this; subst ht; exact h
def wzeroP (x : ℕ) : WProg := .loop x (.dec x)
theorem wzero_eval (x : ℕ) : ∀ (m : ℕ) (c : ℕ → ℕ) (i : List Bool), c x = m →
    WEval (wzeroP x) c i (update c x 0) i (2 * m + 1) := by
  intro m
  induction m with
  | zero =>
    intro c i h
    have : update c x 0 = c := by rw [← h]; exact update_eq_self x c
    rw [this]; exact WEval.loopZero h
  | succ m ih =>
    intro c i h
    have h1 := WEval.dec x c i
    have h2 := ih (update c x (c x - 1)) i (by simp [h])
    have h3 := WEval.loopStep (p := .dec x) (j := x) (by omega) h1 h2
    rw [update_idem] at h3
    exact wout h3 (fun _ => rfl) (by ring)
theorem loop_add (a : ℕ) (B : WProg) (δ : ℕ → ℕ) (k : ℕ) (hδ : δ a = 0)
    (hB : ∀ c i, WEval B c i (fun j => c j + δ j) i k) :
    ∀ (m : ℕ) (c : ℕ → ℕ) (i : List Bool), c a = m →
      WEval (.loop a (.seq (.dec a) B)) c i
        (fun j => if j = a then 0 else c j + m * δ j) i ((k + 3) * m + 1) := by
  intro m
  induction m with
  | zero =>
    intro c i h
    refine wout (WEval.loopZero h) ?_ (by ring)
    intro j; by_cases hj : j = a
    · subst hj; simp [h]
    · simp [hj]
  | succ m ih =>
    intro c i h
    have h1 := WEval.seq (WEval.dec a c i) (hB _ i)
    have h2 := ih (fun j => update c a (c a - 1) j + δ j) i (by simp [hδ, h])
    refine wout (WEval.loopStep (by omega) h1 h2) ?_ (by ring)
    intro j; by_cases hj : j = a
    · simp [hj]
    · simp [hj, update_apply]; ring
def moveP (a b : ℕ) : WProg := .loop a (.seq (.dec a) (.inc b))
theorem move_eval (a b : ℕ) (hab : a ≠ b) (c : ℕ → ℕ) (i : List Bool) :
    WEval (moveP a b) c i (fun j => if j = a then 0 else c j + c a * (if j = b then 1 else 0)) i
      (4 * c a + 1) := by
  have := loop_add a (.inc b) (fun j => if j = b then 1 else 0) 1 (by simp [hab])
    (fun c i => wout (WEval.inc b c i) (fun j => by by_cases hj : j = b <;> simp [hj, update_apply]) rfl)
    (c a) c i rfl
  exact wout this (fun _ => rfl) (by ring)
def move2P (a b1 b2 : ℕ) : WProg := .loop a (.seq (.dec a) (.seq (.inc b1) (.inc b2)))
theorem move2_eval (a b1 b2 : ℕ) (h1 : a ≠ b1) (h2 : a ≠ b2) (c : ℕ → ℕ) (i : List Bool) :
    WEval (move2P a b1 b2) c i
      (fun j => if j = a then 0 else
        c j + c a * ((if j = b1 then 1 else 0) + (if j = b2 then 1 else 0))) i (6 * c a + 1) := by
  have := loop_add a (.seq (.inc b1) (.inc b2))
    (fun j => (if j = b1 then 1 else 0) + (if j = b2 then 1 else 0)) 3 (by simp [h1, h2])
    (fun c i => wout (WEval.seq (WEval.inc b1 c i) (WEval.inc b2 _ i))
      (fun j => by
        by_cases hj1 : j = b1 <;> by_cases hj2 : j = b2 <;> simp_all [update_apply] <;> omega) rfl)
    (c a) c i rfl
  exact wout this (fun _ => rfl) (by ring)
def popv : List Bool → ℕ
  | [] => 0
  | b :: _ => if b then 2 else 1
theorem pop_eval (a : ℕ) (c : ℕ → ℕ) (l : List Bool) :
    WEval (.pop a) c l (fun j => if j = a then c a + popv l else c j) l.tail 1 := by
  cases l with
  | nil => exact wout (WEval.popNil a c) (fun j => by by_cases hj : j = a <;> simp [hj, popv]) rfl
  | cons x l =>
    exact wout (WEval.popCons a c x l) (fun j => by by_cases hj : j = a <;> simp [hj, popv, update_apply]) rfl
def readBody (b : ℕ) : WProg :=
  .seq (.inc (b+1)) (.seq (.dec b) (.seq (.loop b (.seq (.dec b)
    (.seq (move2P (b+3) (b+2) (b+4)) (moveP (b+4) (b+3)))))
    (.seq (move2P (b+3) (b+4) (b+4)) (.seq (moveP (b+4) (b+3)) (.pop b)))))
theorem move_ex (a b : ℕ) (hab : a ≠ b) (c : ℕ → ℕ) (i : List Bool) : ∃ c',
    WEval (moveP a b) c i c' i (4 * c a + 1) ∧
      ∀ j, c' j = if j = a then 0 else c j + (if j = b then c a else 0) :=
  ⟨_, move_eval a b hab c i, fun j => by by_cases hj : j = b <;> simp [hj]⟩
theorem move2_ex (a b1 b2 : ℕ) (h1 : a ≠ b1) (h2 : a ≠ b2) (c : ℕ → ℕ) (i : List Bool) : ∃ c',
    WEval (move2P a b1 b2) c i c' i (6 * c a + 1) ∧
      ∀ j, c' j = if j = a then 0 else
        c j + (if j = b1 then c a else 0) + (if j = b2 then c a else 0) :=
  ⟨_, move2_eval a b1 b2 h1 h2 c i, fun j => by
    show (if j = a then 0 else c j + c a * ((if j = b1 then 1 else 0) + if j = b2 then 1 else 0)) = _
    split_ifs <;> ring⟩
theorem wzero_ex (x : ℕ) (c : ℕ → ℕ) (i : List Bool) : ∃ c',
    WEval (wzeroP x) c i c' i (2 * c x + 1) ∧ ∀ j, c' j = if j = x then 0 else c j :=
  ⟨_, wzero_eval x (c x) c i rfl, fun j => by simp [update_apply]⟩
theorem inc_ex (x : ℕ) (c : ℕ → ℕ) (i : List Bool) : ∃ c',
    WEval (.inc x) c i c' i 1 ∧ ∀ j, c' j = if j = x then c x + 1 else c j :=
  ⟨_, WEval.inc x c i, fun j => by simp [update_apply]⟩
theorem dec_ex (x : ℕ) (c : ℕ → ℕ) (i : List Bool) : ∃ c',
    WEval (.dec x) c i c' i 1 ∧ ∀ j, c' j = if j = x then c x - 1 else c j :=
  ⟨_, WEval.dec x c i, fun j => by simp [update_apply]⟩
theorem pop_ex (a : ℕ) (c : ℕ → ℕ) (l : List Bool) : ∃ c',
    WEval (.pop a) c l c' l.tail 1 ∧ ∀ j, c' j = if j = a then c a + popv l else c j :=
  ⟨_, pop_eval a c l, fun _ => rfl⟩
theorem inner_eval (b : ℕ) (x : Bool) (c : ℕ → ℕ) (i : List Bool) (hb : c b = if x then 1 else 0)
    (h4 : c (b+4) = 0) : ∃ c' t, WEval (.loop b (.seq (.dec b)
      (.seq (move2P (b+3) (b+2) (b+4)) (moveP (b+4) (b+3))))) c i c' i t ∧
      (∀ j, c' j = if j = b then 0 else if j = b+2 then c j + (if x then c (b+3) else 0) else c j) ∧
      t ≤ 10 * c (b+3) + 7 := by
  cases x with
  | false =>
    refine ⟨c, 1, WEval.loopZero (by simpa using hb), fun j => ?_, by omega⟩
    by_cases hj : j = b
    · subst hj; simpa using hb
    · simp [hj]
  | true =>
    simp only [if_true] at hb
    obtain ⟨c1, d1, h1⟩ := dec_ex b c i
    obtain ⟨c2, d2, h2⟩ := move2_ex (b+3) (b+2) (b+4) (by omega) (by omega) c1 i
    obtain ⟨c3, d3, h3⟩ := move_ex (b+4) (b+3) (by omega) c2 i
    have hz : c3 b = 0 := by simp [h3, h2, h1, hb]
    refine ⟨c3, _, WEval.loopStep (by omega) (WEval.seq d1 (WEval.seq d2 d3)) (WEval.loopZero hz),
      fun j => ?_, ?_⟩
    · simp only [h3, h2, h1]
      by_cases hj : j = b
      · subst hj; simp [hb]
      · by_cases hj2 : j = b + 2
        · subst hj2; simp [h4]
        · by_cases hj3 : j = b + 3
          · subst hj3; simp [h4]
          · by_cases hj4 : j = b + 4
            · subst hj4; simp [h4]
            · simp [hj, hj2, hj3, hj4]
    · have e1 : c2 (b+4) = c (b+3) := by simp [h2, h1, h4]
      have e2 : c1 (b+3) = c (b+3) := by simp [h1]
      rw [e1, e2]; omega
theorem read_loop (b : ℕ) : ∀ (l : List Bool) (c : ℕ → ℕ), c b = popv l → c (b+4) = 0 →
    ∃ c' T, WEval (.loop b (readBody b)) c l.tail c' [] T ∧
      (∀ j, c' j = if j = b ∨ j = b+4 then 0 else if j = b+1 then c j + l.length
        else if j = b+2 then c j + c (b+3) * idx l
        else if j = b+3 then c (b+3) * 2 ^ l.length else c j) ∧
      T + 40 * c (b+3) ≤ 40 * c (b+3) * 2 ^ l.length + 30 * l.length + 1 := by
  intro l
  induction l with
  | nil =>
    intro c hb h4
    refine ⟨c, 1, WEval.loopZero (by simpa [popv] using hb), fun j => ?_, by simp; omega⟩
    by_cases hj : j = b
    · subst hj; simpa [popv] using hb
    · by_cases hj4 : j = b + 4
      · subst hj4; simp [h4]
      · simp [hj, hj4, idx]
        intro _ _ h; rw [h]
  | cons x rest ih =>
    intro c hb h4
    have hb0 : c b ≠ 0 := by cases x <;> simp [popv] at hb <;> omega
    obtain ⟨c1, e1, h1⟩ := inc_ex (b+1) c rest
    obtain ⟨c2, e2, h2⟩ := dec_ex b c1 rest
    obtain ⟨c6, tI, e3, h6, hI⟩ := inner_eval b x c2 rest
      (by simp [h2, h1, hb, popv]; cases x <;> simp) (by simp [h2, h1, h4])
    obtain ⟨c7, e4, h7⟩ := move2_ex (b+3) (b+4) (b+4) (by omega) (by omega) c6 rest
    obtain ⟨c8, e5, h8⟩ := move_ex (b+4) (b+3) (by omega) c7 rest
    obtain ⟨c9, e6, h9⟩ := pop_ex b c8 rest
    have body := WEval.seq e1 (WEval.seq e2 (WEval.seq e3 (WEval.seq e4 (WEval.seq e5 e6))))
    have q3 : c6 (b+3) = c (b+3) := by simp [h6, h2, h1]
    have q4 : c7 (b+4) = 2 * c (b+3) := by simp [h7, h6, h2, h1, h4]; ring
    have r0 : c9 b = popv rest := by simp [h9, h8, h7, h6]
    have r4 : c9 (b+4) = 0 := by simp [h9, h8, h7]
    have r1 : c9 (b+1) = c (b+1) + 1 := by simp [h9, h8, h7, h6, h2, h1]
    have r2 : c9 (b+2) = c (b+2) + (if x then c (b+3) else 0) := by
      simp [h9, h8, h7, h6, h2, h1]
    have r3 : c9 (b+3) = 2 * c (b+3) := by simp [h9, h8, h7, h6, h2, h1, h4]; ring
    have ro : ∀ j, j ≠ b → j ≠ b+1 → j ≠ b+2 → j ≠ b+3 → j ≠ b+4 → c9 j = c j := by
      intro j a0 a1 a2 a3 a4; simp [h9, h8, h7, h6, h2, h1, a0, a1, a2, a3, a4]
    obtain ⟨cF, T, eR, hF, hT⟩ := ih c9 r0 r4
    refine ⟨cF, _, WEval.loopStep hb0 body eR, fun j => ?_, ?_⟩
    · rw [hF j]
      by_cases a0 : j = b
      · simp [a0]
      by_cases a4 : j = b + 4
      · simp [a4]
      by_cases a1 : j = b + 1
      · subst a1; simp [r1]; ring
      by_cases a2 : j = b + 2
      · subst a2; simp [r2, r3, idx]; cases x <;> simp <;> ring
      by_cases a3 : j = b + 3
      · subst a3; simp [r3]; ring
      simp [a0, a1, a2, a3, a4, ro j a0 a1 a2 a3 a4]
    · have q2 : c2 (b+3) = c (b+3) := by simp [h2, h1]
      rw [q2] at hI
      rw [q3, q4, r3] at *
      simp only [List.length_cons, pow_succ]
      generalize 2 ^ rest.length = Q at *
      generalize c (b+3) = P at *
      nlinarith
theorem idx_lt : ∀ w : List Bool, idx w < 2 ^ w.length
  | [] => by simp [idx]
  | b :: w => by
    have := idx_lt w
    simp only [idx, List.length_cons, pow_succ]
    cases b <;> simp <;> omega
def readP (b x y : ℕ) : WProg :=
  .seq (.inc (b+3)) (.seq (.pop b) (.seq (.loop b (readBody b)) (.seq (wzeroP (b+3))
    (.seq (wzeroP x) (.seq (moveP (b+1) x) (.seq (wzeroP y) (moveP (b+2) y)))))))
def maxVar : IProg → ℕ
  | .zero x => x
  | .inc x => x
  | .dec x => x
  | .copy x y => max x y
  | .read x y => max x y
  | .seq p q => max (maxVar p) (maxVar q)
  | .rep x p => max x (maxVar p)
  | .ifnz x p q => max x (max (maxVar p) (maxVar q))
def compile : ℕ → IProg → WProg
  | _, .zero x => wzeroP x
  | _, .inc x => .inc x
  | _, .dec x => .dec x
  | b, .copy x y => if x = y then wzeroP b else .seq (wzeroP x) (.seq (move2P y x b) (moveP b y))
  | b, .read x y => readP b x y
  | b, .seq p q => .seq (compile b p) (compile b q)
  | b, .rep x p => .seq (move2P x b (b+1)) (.seq (moveP (b+1) x)
      (.loop b (.seq (.dec b) (compile (b+8) p))))
  | b, .ifnz x p q => .seq (move2P x b (b+2)) (.seq (moveP (b+2) x) (.seq (.inc (b+1))
      (.seq (.loop b (.seq (wzeroP b) (.seq (.dec (b+1)) (compile (b+8) p))))
        (.loop (b+1) (.seq (.dec (b+1)) (compile (b+8) q))))))
def SimP (V b : ℕ) (p : IProg) : Prop :=
  ∀ (s : IState) (c : ℕ → ℕ), (∀ j < V, c j = s.1 j) → (∀ j, b ≤ j → c j = 0) →
    ∃ c' t, WEval (compile b p) c s.2 c' (p.exec s).2 t ∧ (∀ j < V, c' j = (p.exec s).1 j) ∧
      (∀ j, V ≤ j → j < b → c' j = c j) ∧ (∀ j, b ≤ j → c' j = 0) ∧ t ≤ 200 * p.cost s
theorem sim_zero (V b x : ℕ) (hx : x < V) (hb : V ≤ b) : SimP V b (.zero x) := by
  intro s c hc hz
  obtain ⟨c1, e1, h1⟩ := wzero_ex x c s.2
  refine ⟨c1, _, e1, fun j hj => ?_, fun j h1' h2' => ?_, fun j hj => ?_, ?_⟩
  · simp [h1, IProg.exec, update_apply, hc j hj]
  · simp [h1]; omega
  · simp [h1, hz j hj]
  · simp [IProg.cost, hc x hx]; omega
theorem sim_inc (V b x : ℕ) (hx : x < V) (hb : V ≤ b) : SimP V b (.inc x) := by
  intro s c hc hz
  obtain ⟨c1, e1, h1⟩ := inc_ex x c s.2
  refine ⟨c1, _, e1, fun j hj => ?_, fun j h1' h2' => ?_, fun j hj => ?_, ?_⟩
  · simp [h1, IProg.exec, update_apply, hc j hj, hc x hx]
  · simp [h1]; omega
  · simp [h1, hz j hj]; omega
  · simp [IProg.cost]
theorem sim_dec (V b x : ℕ) (hx : x < V) (hb : V ≤ b) : SimP V b (.dec x) := by
  intro s c hc hz
  obtain ⟨c1, e1, h1⟩ := dec_ex x c s.2
  refine ⟨c1, _, e1, fun j hj => ?_, fun j h1' h2' => ?_, fun j hj => ?_, ?_⟩
  · simp [h1, IProg.exec, update_apply, hc j hj, hc x hx]
  · simp [h1]; omega
  · simp [h1, hz j hj]; omega
  · simp [IProg.cost]
theorem sim_copy (V b x y : ℕ) (hx : x < V) (hy : y < V) (hb : V ≤ b) : SimP V b (.copy x y) := by
  intro s c hc hz
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨c1, e1, h1⟩ := wzero_ex b c s.2
    refine ⟨c1, _, by simpa [compile, IProg.exec] using e1, fun j hj => ?_, fun j h1' h2' => ?_,
      fun j hj => ?_, ?_⟩
    · simp [h1, IProg.exec, update_apply, hc j hj]; intro h; omega
    · simp [h1]; omega
    · simp [h1, hz j hj]
    · have := hz b le_rfl; simp only [IProg.cost]; omega
  · obtain ⟨c1, e1, h1⟩ := wzero_ex x c s.2
    obtain ⟨c2, e2, h2⟩ := move2_ex y x b (Ne.symm hxy) (by omega) c1 s.2
    obtain ⟨c3, e3, h3⟩ := move_ex b y (by omega) c2 s.2
    have e := WEval.seq e1 (WEval.seq e2 e3)
    have nxb : x ≠ b := by omega
    have nyb : y ≠ b := by omega
    have nbx : b ≠ x := by omega
    have nby : b ≠ y := by omega
    have nyx : y ≠ x := Ne.symm hxy
    have c1y : c1 y = c y := by simp [h1, nyx]
    have c1b : c1 b = 0 := by simp [h1, nbx, hz b le_rfl]
    have c2b : c2 b = c y := by simp [h2, c1y, c1b, nbx, nby]
    have key : ∀ j, c3 j = if j = b then 0 else if j = x then c y else c j := by
      intro j
      by_cases a1 : j = b
      · rw [h3, if_pos a1, if_pos a1]
      by_cases a2 : j = x
      · rw [a2] at a1 ⊢; simp [h3, h2, h1, nxb, hxy, nyx, c1y]
      by_cases a3 : j = y
      · rw [a3] at a1 a2 ⊢; simp [h3, h2, nyb, nyx, nby, nbx, c2b, c1b, c1y]
      · simp [h3, h2, h1, a1, a2, a3]
    refine ⟨c3, _, by simpa [compile, hxy, IProg.exec] using e, fun j hj => ?_,
      fun j h1' h2' => ?_, fun j hj => ?_, ?_⟩
    · rw [key]
      by_cases a2 : j = x
      · rw [a2]; simp [nxb, hc y hy, IProg.exec]
      · simp [a2, show j ≠ b by omega, hc j hj, update_apply, IProg.exec]
    · rw [key]; simp [show j ≠ b by omega, show j ≠ x by omega]
    · rw [key]; by_cases a1 : j = b
      · simp [a1]
      · simp [a1, show j ≠ x by omega, hz j hj]
    · rw [c1y, c2b]; simp only [IProg.cost]; rw [hc x hx, hc y hy]; omega
theorem sim_seq (V b : ℕ) (p q : IProg) (hp : SimP V b p) (hq : SimP V b q) :
    SimP V b (.seq p q) := by
  intro s c hc hz
  obtain ⟨c1, t1, e1, a1, f1, z1, b1⟩ := hp s c hc hz
  obtain ⟨c2, t2, e2, a2, f2, z2, b2⟩ := hq (p.exec s) c1 a1 z1
  refine ⟨c2, _, WEval.seq e1 e2, a2, fun j h1 h2 => by rw [f2 j h1 h2, f1 j h1 h2], z2, ?_⟩
  simp only [IProg.cost]; omega
theorem sim_read (V b x y : ℕ) (hx : x < V) (hy : y < V) (hb : V ≤ b) : SimP V b (.read x y) := by
  intro s c hc hz
  have nx0 : b ≠ x := by omega
  have nx1 : x ≠ b := by omega
  have nx2 : b+1 ≠ x := by omega
  have nx3 : x ≠ b+1 := by omega
  have nx4 : b+2 ≠ x := by omega
  have nx5 : x ≠ b+2 := by omega
  have nx6 : b+3 ≠ x := by omega
  have nx7 : x ≠ b+3 := by omega
  have nx8 : b+4 ≠ x := by omega
  have nx9 : x ≠ b+4 := by omega
  have ny10 : b ≠ y := by omega
  have ny11 : y ≠ b := by omega
  have ny12 : b+1 ≠ y := by omega
  have ny13 : y ≠ b+1 := by omega
  have ny14 : b+2 ≠ y := by omega
  have ny15 : y ≠ b+2 := by omega
  have ny16 : b+3 ≠ y := by omega
  have ny17 : y ≠ b+3 := by omega
  have ny18 : b+4 ≠ y := by omega
  have ny19 : y ≠ b+4 := by omega
  obtain ⟨c1, e1, h1⟩ := inc_ex (b+3) c s.2
  obtain ⟨c2, e2, h2⟩ := pop_ex b c1 s.2
  obtain ⟨cL, T, e3, hL, hT⟩ := read_loop b s.2 c2 (by simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19, h2, h1, hz b le_rfl])
    (by simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19, h2, h1, hz (b+4) (by omega)])
  obtain ⟨c4, e4, h4⟩ := wzero_ex (b+3) cL []
  obtain ⟨c5, e5, h5⟩ := wzero_ex x c4 []
  obtain ⟨c6, e6, h6⟩ := move_ex (b+1) x (by omega) c5 []
  obtain ⟨c7, e7, h7⟩ := wzero_ex y c6 []
  obtain ⟨c8, e8, h8⟩ := move_ex (b+2) y (by omega) c7 []
  have e := WEval.seq e1 (WEval.seq e2 (WEval.seq e3 (WEval.seq e4 (WEval.seq e5
    (WEval.seq e6 (WEval.seq e7 e8))))))
  have zb : ∀ k, k < 8 → c (b + k) = 0 := fun k _ => hz _ (by omega)
  have q23 : c2 (b+3) = 1 := by simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19, h2, h1, zb 3]
  have qL1 : cL (b+1) = s.2.length := by simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19, hL, h2, h1, zb 1]
  have qL2 : cL (b+2) = idx s.2 := by simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19, hL, h2, h1, zb 2, zb 3]
  have qL3 : cL (b+3) = 2 ^ s.2.length := by simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19, hL, h2, h1, zb 3]
  have hV : ∀ j < V, cL j = c j := by
    intro j hj
    simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19, hL, h2, h1, show j ≠ b by omega, show j ≠ b+1 by omega, show j ≠ b+2 by omega,
      show j ≠ b+3 by omega, show j ≠ b+4 by omega]
  have hW : ∀ j, V ≤ j → j < b → cL j = c j := by
    intro j h1' h2'
    simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19, hL, h2, h1, show j ≠ b by omega, show j ≠ b+1 by omega, show j ≠ b+2 by omega,
      show j ≠ b+3 by omega, show j ≠ b+4 by omega]
  have hZ : ∀ j, b ≤ j → j ≠ b+1 → j ≠ b+2 → j ≠ b+3 → cL j = 0 := by
    intro j h1' a1 a2 a3
    by_cases a0 : j = b
    · subst a0; simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19, hL]
    · simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19, hL, h2, h1, a0, a1, a2, a3, hz j h1']
  refine ⟨c8, _, by simpa [compile, readP, IProg.exec] using e, fun j hj => ?_,
    fun j h1' h2' => ?_, fun j hj => ?_, ?_⟩
  · simp only [h8, h7, h6, h5, h4, IProg.exec, update_apply]
    by_cases a1 : j = y
    · rw [a1]; simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19, qL2]
    · by_cases a2 : j = x
      · rw [a2] at a1 ⊢; simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19, a1, qL1]
      · simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19, a1, a2, hV j hj, hc j hj, show j ≠ b+1 by omega, show j ≠ b+2 by omega,
          show j ≠ b+3 by omega]
  · simp only [h8, h7, h6, h5, h4]
    simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19, hW j h1' h2', show j ≠ b+1 by omega, show j ≠ b+2 by omega,
          show j ≠ b+3 by omega, show j ≠ x by omega, show j ≠ y by omega]
  · simp only [h8, h7, h6, h5, h4]
    by_cases a1 : j = b + 1
    · rw [a1]; simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19]
    by_cases a2 : j = b + 2
    · rw [a2]; simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19]
    by_cases a3 : j = b + 3
    · rw [a3]; simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19]
    simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19, a1, a2, a3, hZ j hj a1 a2 a3]
    constructor <;> intro h <;> omega
  · rw [q23] at hT
    have hc4x : c4 x = s.1 x := by simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19, h4, hV x hx, hc x hx]
    have hc5 : c5 (b+1) = s.2.length := by simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19, h5, h4, qL1]
    have hc6y : c6 y ≤ s.1 y + s.2.length := by
      simp only [h6, h5, h4]; simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19, qL1, hV y hy, hc y hy]; split_ifs <;> omega
    have hc7 : c7 (b+2) = idx s.2 := by simp [nx0, nx1, nx2, nx3, nx4, nx5, nx6, nx7, nx8, nx9, ny10, ny11, ny12, ny13, ny14, ny15, ny16, ny17, ny18, ny19, h7, h6, h5, h4, qL2]
    have hid := idx_lt s.2
    simp only [IProg.cost, qL3, hc4x, hc5, hc7, pow_succ]
    generalize 2 ^ s.2.length = Q at *
    have hQ : 1 ≤ Q := by
      rcases Nat.eq_zero_or_pos Q with h | h
      · subst h; omega
      · exact h
    have hLQ : s.2.length + 1 ≤ (s.2.length + 1) * Q := Nat.le_mul_of_pos_right _ hQ
    have hQQ : Q ≤ (s.2.length + 1) * Q := Nat.le_mul_of_pos_left _ (by omega)
    nlinarith
theorem rep_iter (V b : ℕ) (p : IProg) (hb : V ≤ b) (hp : SimP V (b+8) p) (d : ℕ → ℕ) :
    ∀ (m : ℕ) (s : IState) (c : ℕ → ℕ), c b = m → (∀ j < V, c j = s.1 j) →
      (∀ j, V ≤ j → j < b → c j = d j) → (∀ j, b < j → c j = 0) →
      ∃ c' t, WEval (.loop b (.seq (.dec b) (compile (b+8) p))) c s.2 c' (p.exec^[m] s).2 t ∧
        (∀ j < V, c' j = (p.exec^[m] s).1 j) ∧ (∀ j, V ≤ j → j < b → c' j = d j) ∧
        (∀ j, b ≤ j → c' j = 0) ∧
        t ≤ ∑ i ∈ Finset.range m, (200 * p.cost (p.exec^[i] s) + 3) + 1
  | 0, s, c, hm, hv, hf, hz => by
    refine ⟨c, 1, WEval.loopZero hm, hv, hf, fun j hj => ?_, by simp⟩
    rcases Nat.eq_or_lt_of_le hj with h | h
    · rw [← h]; exact hm
    · exact hz j h
  | m+1, s, c, hm, hv, hf, hz => by
    obtain ⟨c1, e1, h1⟩ := dec_ex b c s.2
    obtain ⟨c2, t2, e2, a2, f2, z2, b2⟩ := hp s c1
      (fun j hj => by rw [h1, if_neg (by omega)]; exact hv j hj)
      (fun j hj => by rw [h1, if_neg (by omega)]; exact hz j (by omega))
    obtain ⟨c3, t3, e3, a3, f3, z3, b3⟩ := rep_iter V b p hb hp d m (p.exec s) c2
      (by rw [f2 b hb (by omega), h1]; simp [hm])
      a2 (fun j h1' h2' => by rw [f2 j h1' (by omega), h1, if_neg (by omega)]; exact hf j h1' h2')
      (fun j hj => by
        by_cases hj8 : j < b + 8
        · rw [f2 j (by omega) hj8, h1, if_neg (by omega)]; exact hz j hj
        · exact z2 j (by omega))
    rw [Function.iterate_succ_apply]
    refine ⟨c3, _, WEval.loopStep (by omega) (WEval.seq e1 e2) e3, a3, f3, z3, ?_⟩
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    omega
theorem sim_rep (V b x : ℕ) (p : IProg) (hx : x < V) (hb : V ≤ b) (hp : SimP V (b+8) p) :
    SimP V b (.rep x p) := by
  intro s c hc hz
  obtain ⟨c1, e1, h1⟩ := move2_ex x b (b+1) (by omega) (by omega) c s.2
  obtain ⟨c2, e2, h2⟩ := move_ex (b+1) x (by omega) c1 s.2
  have n1 : x ≠ b := by omega
  have n2 : x ≠ b + 1 := by omega
  have n3 : b ≠ x := by omega
  have n4 : b + 1 ≠ x := by omega
  have zb := hz b le_rfl
  have zb1 := hz (b+1) (by omega)
  have c1b1 : c1 (b+1) = c x := by simp [h1, n4, zb1]
  have k2 : ∀ j, c2 j = if j = b then c x else c j := by
    intro j
    by_cases a1 : j = b + 1
    · rw [a1]; simp [h2, n4]; exact zb1.symm
    by_cases a2 : j = b
    · rw [a2]; simp [h2, h1, n3, zb]
    by_cases a3 : j = x
    · rw [a3]; simp [h2, h1, n1, n2, c1b1]; split_ifs <;> omega
    · simp [h2, h1, a1, a2, a3]
  obtain ⟨c3, t3, e3, a3, f3, z3, b3⟩ := rep_iter V b p hb hp c (s.1 x) s c2
    (by rw [k2]; simp [hc x hx]) (fun j hj => by rw [k2, if_neg (by omega)]; exact hc j hj)
    (fun j h1' h2' => by rw [k2, if_neg (by omega)])
    (fun j hj => by rw [k2, if_neg (by omega)]; exact hz j (by omega))
  show ∃ c' t, WEval (compile b (.rep x p)) c s.2 c' (p.exec^[s.1 x] s).2 t ∧
    (∀ j < V, c' j = (p.exec^[s.1 x] s).1 j) ∧ (∀ j, V ≤ j → j < b → c' j = c j) ∧
    (∀ j, b ≤ j → c' j = 0) ∧
    t ≤ 200 * (s.1 x + 1 + ∑ i ∈ Finset.range (s.1 x), p.cost (p.exec^[i] s))
  refine ⟨c3, _, WEval.seq e1 (WEval.seq e2 e3), a3, f3, z3, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range] at b3
    simp only [IProg.cost, c1b1, hc x hx]
    simp only [smul_eq_mul] at b3
    nlinarith
theorem sim_ifnz (V b x : ℕ) (p q : IProg) (hx : x < V) (hb : V ≤ b) (hp : SimP V (b+8) p)
    (hq : SimP V (b+8) q) : SimP V b (.ifnz x p q) := by
  intro s c hc hz
  obtain ⟨c1, e1, h1⟩ := move2_ex x b (b+2) (by omega) (by omega) c s.2
  obtain ⟨c2, e2, h2⟩ := move_ex (b+2) x (by omega) c1 s.2
  obtain ⟨c3, e3, h3⟩ := inc_ex (b+1) c2 s.2
  have n1 : x ≠ b := by omega
  have n2 : x ≠ b + 2 := by omega
  have n3 : b ≠ x := by omega
  have n4 : b + 2 ≠ x := by omega
  have n5 : x ≠ b + 1 := by omega
  have n6 : b + 1 ≠ x := by omega
  have zb := hz b le_rfl
  have zb1 := hz (b+1) (by omega)
  have zb2 := hz (b+2) (by omega)
  have c1b2 : c1 (b+2) = c x := by simp [h1, n4, zb2]
  have k3 : ∀ j, c3 j = if j = b then c x else if j = b + 1 then 1 else c j := by
    intro j
    by_cases a0 : j = b + 1
    · rw [a0]; simp [h3, h2, h1, n6, zb1]
    by_cases a1 : j = b + 2
    · rw [a1]; simp [h3, h2, n4]; exact zb2.symm
    by_cases a2 : j = b
    · rw [a2]; simp [h3, h2, h1, n3, zb]
    by_cases a3 : j = x
    · rw [a3]; simp [h3, h2, h1, n1, n2, n5, c1b2]; split_ifs <;> omega
    · simp [h3, h2, h1, a0, a1, a2, a3]
  have c3b : c3 b = c x := by simp [k3]
  have hcx := hc x hx
  by_cases hm : s.1 x = 0
  · have hE : (IProg.ifnz x p q).exec s = q.exec s := by simp [IProg.exec, hm]
    have hC : (IProg.ifnz x p q).cost s = s.1 x + 1 + q.cost s := by simp [IProg.cost, hm]
    obtain ⟨c4, e4, h4⟩ := dec_ex (b+1) c3 s.2
    have k4 : ∀ j, c4 j = c j := by
      intro j
      by_cases a0 : j = b + 1
      · rw [a0]; simp [h4, k3, zb1]
      by_cases a2 : j = b
      · rw [a2]; simp [h4, k3, zb]; omega
      · simp [h4, k3, a0, a2]
    obtain ⟨c5, t5, e5, a5, f5, z5, b5⟩ := hq s c4 (fun j hj => by rw [k4]; exact hc j hj)
      (fun j hj => by rw [k4]; exact hz j (by omega))
    have c5b1 : c5 (b+1) = 0 := by rw [f5 _ (by omega) (by omega), k4, zb1]
    have eL1 : WEval (.loop b (.seq (wzeroP b) (.seq (.dec (b+1)) (compile (b+8) p))))
        c3 s.2 c3 s.2 1 := WEval.loopZero (by rw [c3b]; omega)
    have eL2 := WEval.loopStep (p := .seq (.dec (b+1)) (compile (b+8) q)) (j := b+1)
      (by rw [k3]; simp) (WEval.seq e4 e5) (WEval.loopZero c5b1)
    rw [hE, hC]
    refine ⟨c5, _, WEval.seq e1 (WEval.seq e2 (WEval.seq e3 (WEval.seq eL1 eL2))), a5, ?_, ?_, ?_⟩
    · intro j h1' h2'; rw [f5 j h1' (by omega), k4]
    · intro j hj
      by_cases hj8 : j < b + 8
      · rw [f5 j (by omega) hj8, k4]; exact hz j hj
      · exact z5 j (by omega)
    · rw [c1b2]; omega
  · have hE : (IProg.ifnz x p q).exec s = p.exec s := by simp [IProg.exec, hm]
    have hC : (IProg.ifnz x p q).cost s = s.1 x + 1 + p.cost s := by simp [IProg.cost, hm]
    obtain ⟨c4, e4, h4⟩ := wzero_ex b c3 s.2
    obtain ⟨c5, e5, h5⟩ := dec_ex (b+1) c4 s.2
    have k5 : ∀ j, c5 j = c j := by
      intro j
      by_cases a0 : j = b + 1
      · rw [a0]; simp [h5, h4, k3, zb1]
      by_cases a2 : j = b
      · rw [a2]; simp [h5, h4, zb]
      · simp [h5, h4, k3, a0, a2]
    obtain ⟨c6, t6, e6, a6, f6, z6, b6⟩ := hp s c5 (fun j hj => by rw [k5]; exact hc j hj)
      (fun j hj => by rw [k5]; exact hz j (by omega))
    have c6b : c6 b = 0 := by rw [f6 _ (by omega) (by omega), k5, zb]
    have c6b1 : c6 (b+1) = 0 := by rw [f6 _ (by omega) (by omega), k5, zb1]
    have eL1 := WEval.loopStep (p := .seq (wzeroP b) (.seq (.dec (b+1)) (compile (b+8) p)))
      (j := b) (by rw [c3b]; omega) (WEval.seq e4 (WEval.seq e5 e6)) (WEval.loopZero c6b)
    have eL2 : WEval (.loop (b+1) (.seq (.dec (b+1)) (compile (b+8) q)))
        c6 (p.exec s).2 c6 (p.exec s).2 1 := WEval.loopZero c6b1
    rw [hE, hC]
    refine ⟨c6, _, WEval.seq e1 (WEval.seq e2 (WEval.seq e3 (WEval.seq eL1 eL2))), a6, ?_, ?_, ?_⟩
    · intro j h1' h2'; rw [f6 j h1' (by omega), k5]
    · intro j hj
      by_cases hj8 : j < b + 8
      · rw [f6 j (by omega) hj8, k5]; exact hz j hj
      · exact z6 j (by omega)
    · rw [c1b2, c3b]; omega
theorem sim_all : ∀ (p : IProg) (V b : ℕ), maxVar p < V → V ≤ b → SimP V b p
  | .zero x, V, b, h, hb => sim_zero V b x (by simpa [maxVar] using h) hb
  | .inc x, V, b, h, hb => sim_inc V b x (by simpa [maxVar] using h) hb
  | .dec x, V, b, h, hb => sim_dec V b x (by simpa [maxVar] using h) hb
  | .copy x y, V, b, h, hb =>
    sim_copy V b x y (by simp only [maxVar, max_lt_iff] at h; omega)
      (by simp only [maxVar, max_lt_iff] at h; omega) hb
  | .read x y, V, b, h, hb =>
    sim_read V b x y (by simp only [maxVar, max_lt_iff] at h; omega)
      (by simp only [maxVar, max_lt_iff] at h; omega) hb
  | .seq p q, V, b, h, hb =>
    sim_seq V b p q (sim_all p V b (by simp only [maxVar, max_lt_iff] at h; omega) hb)
      (sim_all q V b (by simp only [maxVar, max_lt_iff] at h; omega) hb)
  | .rep x p, V, b, h, hb =>
    sim_rep V b x p (by simp only [maxVar, max_lt_iff] at h; omega) hb
      (sim_all p V (b+8) (by simp only [maxVar, max_lt_iff] at h; omega) (by omega))
  | .ifnz x p q, V, b, h, hb =>
    sim_ifnz V b x p q (by simp only [maxVar, max_lt_iff] at h; omega) hb
      (sim_all p V (b+8) (by simp only [maxVar, max_lt_iff] at h; omega) (by omega))
      (sim_all q V (b+8) (by simp only [maxVar, max_lt_iff] at h; omega) (by omega))
end Imp
theorem _root_.solution (p : IProg) : ∃ (q : WProg) (C : ℕ), ∀ w : List Bool,
    ∃ (c : ℕ → ℕ) (i : List Bool) (t : ℕ), WEval q (fun _ => 0) w c i t ∧
      c 0 = (p.exec ((fun _ => 0), w)).1 0 ∧ t ≤ C * (p.cost ((fun _ => 0), w) + 1) := by
  refine ⟨Imp.compile (Imp.maxVar p + 1) p, 200, fun w => ?_⟩
  obtain ⟨c', t, e, a, -, -, ht⟩ := Imp.sim_all p (Imp.maxVar p + 1) (Imp.maxVar p + 1)
    (by omega) le_rfl ((fun _ => 0), w) (fun _ => 0) (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨c', _, t, e, a 0 (by omega), by omega⟩
end IPPComplexities.Unconditional.Diag
