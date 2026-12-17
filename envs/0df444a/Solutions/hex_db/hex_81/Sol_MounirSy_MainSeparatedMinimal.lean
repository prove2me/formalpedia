-- Prove2me | solution 1 for MounirSy.MainSeparatedMinimal
-- status  : ACCEPTED   (prove)
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:30:19.07923+00:00
-- url     : https://prove2.me/submissions/661663cb-0b34-4653-a407-efbbcef23e5e

-- Mounir Sy directed this work with OpenAI Codex.
-- https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/001-separated-permutations/SeparatedComplete.lean
import Definitions.hex_a4.hex_c9.Def_MounirSy_SeparatedMinimal

/-! # Minimal recurrences for separated permutations

Mounir Sy · Lean 4.33.0 · Mathlib v4.33.0
Main result: Separated.separated_permutations. See the final comment for build commands.
This AI-assisted formalization incorporates the rational algebraic argument from the
earlier Separated.lean proof and proves both counting identities from finite bijections.
-/

/-! ## Module Sums -/
section

/-! Finite sums over occurrences. Equal labels still represent separate objects. -/
namespace MinJump
open List
variable {α β : Type}

def pick : List α → (α → List α → ℚ) → ℚ
  | [], _ => 0
  | a :: s, f => f a s + pick s (fun b r => f b (a :: r))

@[simp] theorem pick_nil (f : α → List α → ℚ) : pick [] f = 0 := rfl

theorem pick_cons (a : α) (s : List α) (f : α → List α → ℚ) :
    pick (a :: s) f = f a s + pick s (fun b r => f b (a :: r)) := rfl

theorem pick_congr {s : List α} {f g : α → List α → ℚ}
    (h : ∀ a r, s.Perm (a :: r) → f a r = g a r) : pick s f = pick s g := by
  induction s generalizing f g with
  | nil => rfl
  | cons a s ih =>
    rw [pick_cons, pick_cons, h a s (.refl _)]
    apply congrArg (_ + ·)
    apply ih
    intro b r hr
    exact h b _ ((hr.cons a).trans (Perm.swap _ _ _))

theorem pick_add (s : List α) (f g : α → List α → ℚ) :
    pick s (fun x r => f x r + g x r) = pick s f + pick s g := by
  induction s generalizing f g with
  | nil => simp
  | cons a s ih =>
    simp only [pick_cons]
    rw [ih (fun x r => f x (a :: r)) (fun x r => g x (a :: r))]
    ring

theorem pick_mul (s : List α) (k : ℚ) (f : α → List α → ℚ) :
    pick s (fun x r => k * f x r) = k * pick s f := by
  induction s generalizing f with
  | nil => simp
  | cons a s ih =>
    rw [pick_cons, pick_cons, mul_add, ih (fun x r => f x (a :: r))]

@[simp] theorem pick_zero (s : List α) : pick s (fun _ _ => 0) = 0 := by
  induction s <;> simp_all [pick]

theorem pick_const (s : List α) (k : ℚ) :
    pick s (fun _ _ => k) = s.length * k := by
  induction s <;> simp_all [pick, add_mul, add_comm]

theorem pick_map (s : List α) (p : α → β) (f : β → List β → ℚ) :
    pick (s.map p) f = pick s (fun a r => f (p a) (r.map p)) := by
  induction s generalizing f with
  | nil => rfl
  | cons a s ih =>
    simp only [map_cons, pick_cons]
    rw [ih (fun b r => f b (p a :: r))]

theorem pick_append (s t : List α) (f : α → List α → ℚ) :
    pick (s ++ t) f = pick s (fun a r => f a (r ++ t)) +
      pick t (fun a r => f a (s ++ r)) := by
  induction s generalizing f with
  | nil => simp
  | cons a s ih =>
    simp only [cons_append, pick_cons]
    rw [ih (fun b r => f b (a :: r)), add_assoc]

theorem pick_replicate (a : α) (n : ℕ) (f : α → List α → ℚ) :
    pick (replicate (n+1) a) f = (n+1 : ℚ) * f a (replicate n a) := by
  induction n generalizing f with
  | zero => simp [pick]
  | succ n ih =>
    rw [replicate_succ, pick_cons, ih (fun b r => f b (a :: r))]
    rw [replicate_succ]
    push_cast
    ring

def orders (s : List α) (f : List α → ℚ) : ℚ :=
  (s.permutations'.map f).sum

def ins (a : α) (s : List α) (f : List α → ℚ) : ℚ :=
  ((permutations'Aux a s).map f).sum

@[simp] theorem orders_nil (f : List α → ℚ) : orders [] f = f [] := by
  simp [orders, permutations']

theorem orders_perm {s t : List α} (h : s.Perm t) (f : List α → ℚ) :
    orders s f = orders t f := (h.permutations'.map f).sum_eq

theorem orders_add (s : List α) (f g : List α → ℚ) :
    orders s (fun p => f p + g p) = orders s f + orders s g := by
  unfold orders
  induction s.permutations' <;> simp_all
  ring

theorem orders_mul (s : List α) (k : ℚ) (f : List α → ℚ) :
    orders s (fun p => k * f p) = k * orders s f := by
  unfold orders
  induction s.permutations' <;> simp_all [mul_add]

theorem orders_map (s : List α) (p : α → β) (f : List β → ℚ) :
    orders (s.map p) f = orders s (fun r => f (r.map p)) := by
  simp [orders, ← map_permutations', Function.comp_def]

theorem orders_cons (a : α) (s : List α) (f : List α → ℚ) :
    orders (a :: s) f = orders s (fun p => ins a p f) := by
  simp only [orders, permutations', ins]
  induction s.permutations' <;> simp_all

@[simp] theorem ins_nil (a : α) (f : List α → ℚ) : ins a [] f = f [a] := by
  simp [ins, permutations'Aux]

theorem ins_cons (a b : α) (s : List α) (f : List α → ℚ) :
    ins a (b :: s) f = f (a :: b :: s) + ins a s (fun p => f (b :: p)) := by
  simp [ins, permutations'Aux, Function.comp_def]

theorem orders_first (s : List α) (f : List α → ℚ) :
    orders s f = (if s = [] then f [] else 0) +
      pick s (fun a r => orders r (fun p => f (a :: p))) := by
  classical
  induction s generalizing f with
  | nil => simp
  | cons a s ih =>
    simp only [orders_cons, reduceCtorEq, ↓reduceIte, zero_add, pick_cons]
    rw [ih (fun p => ins a p f), ih (fun p => f (a :: p))]
    simp only [ins_cons, ins_nil, orders_add, pick_add]
    ring

/-- Two ordered sublists, in which each occurrence is assigned to one side. -/
def cut : List α → (List α → List α → ℚ) → ℚ
  | [], f => f [] []
  | a :: s, f => cut s (fun l r => f (a :: l) r + f l (a :: r))

theorem cut_congr {s : List α} {f g : List α → List α → ℚ}
    (h : ∀ l r, s.Perm (l ++ r) → f l r = g l r) : cut s f = cut s g := by
  induction s generalizing f g with
  | nil => exact h [] [] (.refl _)
  | cons a s ih =>
    rw [cut, cut]
    apply ih
    intro l r hp
    rw [h (a :: l) r (hp.cons a), h l (a :: r) ((hp.cons a).trans perm_middle.symm)]

theorem cut_comm (s : List α) (f : List α → List α → ℚ) :
    cut s f = cut s (fun l r => f r l) := by
  induction s generalizing f with
  | nil => rfl
  | cons a s ih =>
    rw [cut, cut, ih (fun l r => f (a :: l) r + f l (a :: r))]
    exact cut_congr fun _ _ _ => add_comm _ _

theorem cut_add (s : List α) (f g : List α → List α → ℚ) :
    cut s (fun l r => f l r + g l r) = cut s f + cut s g := by
  induction s generalizing f g with
  | nil => rfl
  | cons a s ih =>
    rw [cut, cut, cut]
    rw [← ih (fun l r => f (a :: l) r + f l (a :: r))
      (fun l r => g (a :: l) r + g l (a :: r))]
    exact cut_congr fun _ _ _ => by ring

theorem cut_mul (s : List α) (k : ℚ) (f : List α → List α → ℚ) :
    cut s (fun l r => k * f l r) = k * cut s f := by
  induction s generalizing f with
  | nil => rfl
  | cons a s ih =>
    rw [cut, cut, ← ih (fun l r => f (a :: l) r + f l (a :: r))]
    exact cut_congr fun _ _ _ => (mul_add _ _ _).symm

theorem cut_empty (s : List α) (f : List α → ℚ) :
    cut s (fun l r => if l = [] then f r else 0) = f s := by
  induction s generalizing f with
  | nil => simp [cut]
  | cons a s ih =>
    rw [cut]
    simpa using ih (fun r => f (a :: r))

theorem cut_pick (s : List α) (f : α → List α → List α → ℚ) :
    cut s (fun l r => pick l (fun a t => f a t r)) =
      pick s (fun a t => cut t (f a)) := by
  induction s generalizing f with
  | nil => rfl
  | cons a s ih =>
    rw [cut, pick_cons]
    simp only [pick_cons, cut, add_assoc, ← pick_add]
    rw [cut_add s (f a) (fun l r => pick l
      (fun x t => f x (a :: t) r + f x t (a :: r)))]
    rw [ih (fun x t r => f x (a :: t) r + f x t (a :: r))]
end MinJump

end

/-! ## Module Paths -/
section

/-! A path calculation on labelled blocks with two free ends. -/
namespace MinJump
open List
variable {α β : Type}
theorem smaller {motive : List α → Prop} (s : List α)
    (ind : ∀ s, (∀ t : List α, t.length < s.length → motive t) → motive s) : motive s :=
  (measure (List.length (α := α))).wf.induction s ind

abbrev Block (α : Type) := α × α
abbrev Edge (α : Type) := α → α → ℚ

def Sym (e : Edge α) := ∀ x y, e x y = e y x

def word (e : Edge α) : α → α → List (Block α) → ℚ
  | x, y, [] => e x y
  | x, y, a :: s =>
    e x a.1 * word e a.2 y s + e x a.2 * word e a.1 y s

def path (e : Edge α) (x y : α) (s : List (Block α)) : ℚ :=
  orders s (word e x y)

variable {e : Edge α}

@[simp] theorem path_nil (e : Edge α) (x y : α) : path e x y [] = e x y := by
  simp [path, word]

theorem path_perm (e : Edge α) (x y : α) {s t : List (Block α)} (h : s.Perm t) :
    path e x y s = path e x y t := orders_perm h _

def step (e : Edge α) (x y : α) (a : Block α) (s : List (Block α)) :=
  e x a.1 * path e a.2 y s + e x a.2 * path e a.1 y s

theorem path_first (e : Edge α) (x y : α) (s : List (Block α)) :
    path e x y s = (if s = [] then e x y else 0) + pick s (step e x y) := by
  unfold path
  rw [orders_first]
  simp only [word, orders_add, orders_mul]
  rfl

theorem path_first_of_ne (e : Edge α) (x y : α) {s : List (Block α)}
    (h : s ≠ []) : path e x y s = pick s (step e x y) := by
  rw [path_first, if_neg h, zero_add]

theorem cut_first (e : Edge α) (x a : α) (s : List (Block α))
    (g : List (Block α) → ℚ) :
    cut s (fun l r => path e x a l * g r) =
    e x a * g s + pick s (fun b t =>
      e x b.1 * cut t (fun l r => path e b.2 a l * g r)
      + e x b.2 * cut t (fun l r => path e b.1 a l * g r)) := by
  have hd : ∀ l r, path e x a l * g r =
      (if l = [] then e x a * g r else 0) +
      pick l (fun b t => (e x b.1 * (path e b.2 a t * g r) +
                           e x b.2 * (path e b.1 a t * g r))) := by
    intro l r
    rw [path_first, add_mul, ite_mul, zero_mul, mul_comm (pick _ _),
      ← pick_mul]
    congr 1
    apply pick_congr
    intro b t _
    unfold step
    ring
  simp_rw [hd]
  rw [cut_add, cut_empty, cut_pick s
    (fun b t r => e x b.1 * (path e b.2 a t * g r) + e x b.2 * (path e b.1 a t * g r))]
  congr 1
  apply pick_congr
  intro b t _
  rw [cut_add, cut_mul, cut_mul]

/-- Split at a distinguished block. The two summands are its possible orientations. -/
theorem path_split (e : Edge α) (x y a b : α) (s : List (Block α)) :
    path e x y ((a,b) :: s) =
      cut s (fun l r => path e x a l * path e b y r) +
      cut s (fun l r => path e x b l * path e a y r) := by
  induction s using smaller generalizing x with
  | ind s ih =>
    rw [path_first_of_ne e x y (cons_ne_nil _ _), pick_cons]
    rw [cut_first e x a s (path e b y), cut_first e x b s (path e a y)]
    rw [add_add_add_comm (e x a * _) _ (e x b * _), ← pick_add]
    simp only [step]
    congr 1
    apply pick_congr
    intro c t h
    have ht : t.length < s.length := by simp [h.length_eq]
    rw [ih t ht c.2, ih t ht c.1]
    ring

theorem path_sym (he : Sym e) (x y : α) (s : List (Block α)) :
    path e x y s = path e y x s := by
  induction s using smaller generalizing x y with
  | ind s ih =>
    cases s with
    | nil => simp [he x y]
    | cons p s =>
      obtain ⟨a,b⟩ := p
      rw [path_split, path_split, add_comm (cut s (fun l r => path e y a l * path e b x r))]
      congr 1
      · rw [cut_comm]
        apply cut_congr
        intro l r h
        have hs := h.length_eq
        rw [length_append] at hs
        have hl : l.length < (List.cons (a,b) s).length := by simp; omega
        have hr : r.length < (List.cons (a,b) s).length := by simp; omega
        rw [ih r hr x a, ih l hl b y, mul_comm]
      · rw [cut_comm]
        apply cut_congr
        intro l r h
        have hs := h.length_eq
        rw [length_append] at hs
        have hl : l.length < (List.cons (a,b) s).length := by simp; omega
        have hr : r.length < (List.cons (a,b) s).length := by simp; omega
        rw [ih r hr x b, ih l hl a y, mul_comm]

theorem path_pivot (he : Sym e) (x y a b : α) (s : List (Block α)) :
    path e x y ((a,b) :: s) = path e a b ((x,y) :: s) := by
  rw [path_split, path_split]
  congr 1
  · exact cut_congr fun l r _ => by rw [path_sym he x a, path_sym he b y]
  · rw [cut_comm]
    exact cut_congr fun l r _ => mul_comm _ _

/-- One fixed orientation at the root. All remaining blocks can be read either way. -/
def tour (e : Edge α) : List (Block α) → ℚ
  | [] => 0
  | p :: s => path e p.1 p.2 s

@[simp] theorem tour_cons (e : Edge α) (p : Block α) (s : List (Block α)) :
    tour e (p :: s) = path e p.1 p.2 s := rfl

theorem tour_perm (he : Sym e) {s t : List (Block α)} (h : s.Perm t) :
    tour e s = tour e t := by
  induction h with
  | nil => rfl
  | cons p h _ => exact path_perm e p.1 p.2 h
  | swap x y s => exact path_pivot he y.1 y.2 x.1 x.2 s
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem tour_flip (he : Sym e) (a b : α) (s : List (Block α)) :
    tour e ((a,b) :: s) = tour e ((b,a) :: s) := path_sym he a b s

def liftBlock (p : α → β) (a : Block α) : Block β := (p a.1, p a.2)

theorem word_map (f : Edge β) (p : α → β) (x y : α) (s : List (Block α)) :
    word f (p x) (p y) (s.map (liftBlock p)) =
    word (fun a b => f (p a) (p b)) x y s := by
  induction s generalizing x with
  | nil => rfl
  | cons a s ih => simp [word, liftBlock, ih]

theorem tour_map (f : Edge β) (p : α → β) (s : List (Block α)) :
    tour f (s.map (liftBlock p)) = tour (fun a b => f (p a) (p b)) s := by
  cases s with
  | nil => rfl
  | cons a s => simp [tour, path, orders_map, word_map, liftBlock]

/-- Sum over both slots of every block, recording its unused slot. -/
def ends (s : List (Block α)) (f : α → α → List (Block α) → ℚ) :=
  pick s (fun a r => f a.1 a.2 r + f a.2 a.1 r)

theorem tour_two (he : Sym e) (v : α) (s : List (Block α)) (hs : 2 ≤ s.length) :
    tour e ((v,v) :: s) = ends s (fun a b r => e v a *
      ends r (fun c d t => e v c * tour e ((d,b) :: t))) := by
  have hne : s ≠ [] := by intro h; simp [h] at hs
  have one : ∀ b r, r ≠ [] → path e b v r =
      ends r (fun c d t => e v c * tour e ((d,b) :: t)) := by
    intro b r hr
    rw [path_sym he, path_first_of_ne _ _ _ hr]
    rfl
  rw [tour_cons, path_first_of_ne _ _ _ hne]
  apply pick_congr
  intro p r hp
  have hr : r ≠ [] := by intro h; rw [hp.length_eq, h] at hs; simp at hs
  unfold step
  dsimp
  rw [one _ _ hr, one _ _ hr]
  rfl

end MinJump

end

/-! ## Module Join -/
section

/-! Eliminate one vertex. Only the blocks it can see need to be considered. -/
namespace MinJump
open List
variable {α β : Type}

def takeEnd (w : α → ℚ) (s : List (Block α)) (f : α → List (Block α) → ℚ) :=
  ends s (fun a b t => w a * f b t)

def joinTwo (w : α → ℚ) (s : List (Block α)) (f : List (Block α) → ℚ) :=
  takeEnd w s (fun b r => takeEnd w r (fun d t => f ((d,b) :: t)))

theorem takeEnd_append (w : α → ℚ) (s t : List (Block α))
    (f : α → List (Block α) → ℚ) :
    takeEnd w (s ++ t) f = takeEnd w s (fun a r => f a (r ++ t)) +
      takeEnd w t (fun a r => f a (s ++ r)) := by
  exact pick_append _ _ _

theorem takeEnd_replicate (w : α → ℚ) (n : ℕ) (a b : α)
    (f : α → List (Block α) → ℚ) :
    takeEnd w (replicate n (a,b)) f = (n : ℚ) *
      (w a * f b (replicate (n-1) (a,b)) + w b * f a (replicate (n-1) (a,b))) := by
  cases n with
  | zero => simp [takeEnd, ends]
  | succ n => simpa [takeEnd, ends] using
      (pick_replicate (a,b) n (fun p r => w p.1 * f p.2 r + w p.2 * f p.1 r))

theorem takeEnd_congr (w : α → ℚ) (s : List (Block α))
    {f g : α → List (Block α) → ℚ}
    (h : ∀ a b r, s.Perm ((a,b) :: r) → f a r = g a r ∧ f b r = g b r) :
    takeEnd w s f = takeEnd w s g := by
  apply pick_congr
  intro p r hp
  dsimp only
  rw [(h p.1 p.2 r hp).1, (h p.1 p.2 r hp).2]

theorem takeEnd_hidden (w : α → ℚ) (s : List (Block α))
    (f : α → List (Block α) → ℚ)
    (hs : ∀ p ∈ s, w p.1 = 0 ∧ w p.2 = 0) :
    takeEnd w s f = 0 := by
  rw [← pick_zero s]
  apply pick_congr
  intro p r hp
  obtain ⟨ha,hb⟩ := hs p (hp.mem_iff.mpr mem_cons_self)
  simp [ha,hb]

theorem takeEnd_visible (w : β → ℚ) (p : α → β)
    (s : List (Block α)) (t : List (Block β)) (f : β → List (Block β) → ℚ)
    (ht : ∀ q ∈ t, w q.1 = 0 ∧ w q.2 = 0) :
    takeEnd w (s.map (liftBlock p) ++ t) f =
    takeEnd (fun a => w (p a)) s (fun b r => f (p b) (r.map (liftBlock p) ++ t)) := by
  rw [takeEnd_append, takeEnd_hidden _ _ _ ht, add_zero]
  exact pick_map _ _ _

theorem tour_eliminate {e : Edge β} (he : Sym e) (v : β) (p : α → β)
    (s : List (Block α)) (t : List (Block β))
    (hs : 2 ≤ s.length)
    (ht : ∀ q ∈ t, e v q.1 = 0 ∧ e v q.2 = 0) :
    tour e ((v,v) :: (s.map (liftBlock p) ++ t)) =
    joinTwo (fun a => e v (p a)) s (fun r => tour e (r.map (liftBlock p) ++ t)) := by
  rw [tour_two he _ _ (by simp; omega)]
  change takeEnd (e v) _ (fun b r => takeEnd (e v) r
    (fun d t' => tour e ((d,b) :: t'))) = _
  rw [takeEnd_visible _ _ _ _ _ ht]
  unfold joinTwo
  apply takeEnd_congr
  intro a b r _
  constructor <;> rw [takeEnd_visible _ _ _ _ _ ht] <;> rfl

theorem tour_first (e : Edge α) (a b : α) {s : List (Block α)}
    (hs : s ≠ []) :
    tour e ((a,b) :: s) = takeEnd (e a) s (fun d t => tour e ((d,b) :: t)) :=
  path_first_of_ne e a b hs

theorem takeEnd_scale (w : α → ℚ) (s : List (Block α))
    (f : α → List (Block α) → ℚ) (z : ℚ) :
    takeEnd w s f / z = takeEnd w s (fun a r => f a r / z) := by
  rw [div_eq_inv_mul, takeEnd, ends, ← pick_mul]
  apply pick_congr
  intro p r _
  ring

theorem joinTwo_scale (w : α → ℚ) (s : List (Block α))
    (f : List (Block α) → ℚ) (z : ℚ) :
    joinTwo w s f / z = joinTwo w s (fun t => f t / z) := by
  unfold joinTwo
  rw [takeEnd_scale]
  exact takeEnd_congr _ _ fun _ _ _ _ => ⟨takeEnd_scale .., takeEnd_scale ..⟩

theorem tour_relabel {e : Edge α} {f : Edge β} (p : α → β) (s : List (Block α))
    (h : ∀ a b, f (p a) (p b) = e a b) :
    tour f (s.map (liftBlock p)) = tour e s := by
  rw [tour_map, show (fun a b => f (p a) (p b)) = e from funext (fun a => funext (h a))]

end MinJump

end

/-! ## Module Sides -/
section

/-! Forget the labels once only the two sides are relevant. -/
namespace MinJump
open List

abbrev Row := List (Block Bool)
abbrev LL : Block Bool := (false,false)
abbrev LR : Block Bool := (false,true)
abbrev RR : Block Bool := (true,true)

def row (a b c : ℕ) : Row := replicate a LL ++ (replicate b LR ++ replicate c RR)

@[simp] theorem row_len (a b c : ℕ) : (row a b c).length = a + b + c := by
  simp [row, add_assoc]

theorem row_ne {a b c : ℕ} (h : 0 < a + b + c) : row a b c ≠ [] := by
  intro he
  have := row_len a b c
  simp [he] at this
  omega

structure Stable (F : Row → ℚ) : Prop where
  perm : ∀ {s t}, List.Perm s t → F s = F t
  flip : ∀ a b s, F ((a,b) :: s) = F ((b,a) :: s)

variable {F : Row → ℚ}

theorem pushL (F : Row → ℚ) (a b c : ℕ) :
    F (LL :: row a b c) = F (row (a+1) b c) := by simp [row, replicate_succ]

theorem Stable.pushM (hF : Stable F) (a b c : ℕ) :
    F (LR :: row a b c) = F (row a (b+1) c) := by
  simp only [row, replicate_succ, cons_append]
  exact hF.perm perm_middle.symm

theorem Stable.pushN (hF : Stable F) (a b c : ℕ) :
    F ((true,false) :: row a b c) = F (row a (b+1) c) :=
  (hF.flip _ _ _).trans (hF.pushM _ _ _)

theorem Stable.pushR (hF : Stable F) (a b c : ℕ) :
    F (RR :: row a b c) = F (row a b (c+1)) := by
  simp only [row, replicate_succ, ← append_assoc]
  exact hF.perm perm_middle.symm

def Mixed (s : Row) : Prop := ∀ p ∈ s, p.1 ≠ p.2

theorem canonical (s : Row) : ∃ a b c : ℕ, a+b+c = s.length ∧
    (Mixed s → a = 0 ∧ c = 0) ∧ ∀ F : Row → ℚ, Stable F → F s = F (row a b c) := by
  -- One must allow extra blocks while sorting a suffix.
  suffices aux : ∃ a b c : ℕ, a+b+c = s.length ∧ (Mixed s → a = 0 ∧ c = 0) ∧
      ∀ F : Row → ℚ, Stable F → ∀ t, F (t ++ s) = F (t ++ row a b c) by
    obtain ⟨a,b,c,hl,hm,he⟩ := aux
    exact ⟨a,b,c,hl,hm,fun F h => he F h []⟩
  induction s with
  | nil => exact ⟨0,0,0,rfl,fun _ => ⟨rfl,rfl⟩,fun _ _ _ => rfl⟩
  | cons p s ih =>
    obtain ⟨a,b,c,hl,hm,he⟩ := ih
    have tail : Mixed (p :: s) → a = 0 ∧ c = 0 :=
      fun h => hm (fun q hq => h q (mem_cons_of_mem _ hq))
    have ins : ∀ F, Stable F → ∀ t, F (t ++ p :: s) = F (t ++ p :: row a b c) := by
      intro F hf t
      simpa only [append_assoc, singleton_append] using he F hf (t ++ [p])
    have ext : ∀ F, Stable F → ∀ t : Row, Stable (fun u => F (t ++ u)) := by
      intro G h t
      constructor
      · exact fun hp => h.perm (hp.append_left _)
      · intro x y u
        rw [h.perm perm_middle, h.flip, h.perm perm_middle.symm]
    obtain ⟨x,y⟩ := p
    cases x <;> cases y
    · refine ⟨a+1,b,c,by simp; omega,fun hh => False.elim (hh _ mem_cons_self rfl),?_⟩
      intro G h t
      exact (ins G h t).trans (pushL (fun u => G (t ++ u)) a b c)
    · refine ⟨a,b+1,c,by simp; omega,tail,?_⟩
      intro G h t
      exact (ins G h t).trans ((ext G h t).pushM a b c)
    · refine ⟨a,b+1,c,by simp; omega,tail,?_⟩
      intro G h t
      exact (ins G h t).trans ((ext G h t).pushN a b c)
    · refine ⟨a,b,c+1,by simp; omega,fun hh => False.elim (hh _ mem_cons_self rfl),?_⟩
      intro G h t
      exact (ins G h t).trans ((ext G h t).pushR a b c)

def across (x y : Bool) : ℚ := if x = y then 0 else 1

theorem across_sym : Sym across := by intro x y; simp [across, eq_comm]

theorem takeLeft (a b c : ℕ) (f : Bool → Row → ℚ) :
    takeEnd (across true) (row a b c) f =
    2*a * f false (row (a-1) b c) + b * f true (row a (b-1) c) := by
  unfold row
  rw [takeEnd_append, takeEnd_append, takeEnd_replicate, takeEnd_replicate, takeEnd_replicate]
  simp only [across, ↓reduceIte, reduceCtorEq, one_mul, zero_mul]
  ring

theorem takeRight (a b c : ℕ) (f : Bool → Row → ℚ) :
    takeEnd (across false) (row a b c) f =
    b * f false (row a (b-1) c) + 2*c * f true (row a b (c-1)) := by
  unfold row
  rw [takeEnd_append, takeEnd_append, takeEnd_replicate, takeEnd_replicate, takeEnd_replicate]
  simp only [across, ↓reduceIte, reduceCtorEq, one_mul, zero_mul]
  ring

theorem join_formula (hF : Stable F) (a b c : ℕ) :
    joinTwo (across true) (LL :: row a b c) F =
    4*(a+1)*(a+b)*F (row a b c) +
      (b : ℚ)*(b-1)*F (row (a+1) (b-2) (c+1)) := by
  have first : LL :: row a b c = row (a+1) b c := by simp [row, replicate_succ]
  rw [first, joinTwo, takeLeft, takeLeft, takeLeft]
  simp only [Nat.add_sub_cancel]
  simp only [show (false,false) = LL from rfl, show (false,true) = LR from rfl,
    show (true,true) = RR from rfl, pushL, hF.pushM, hF.pushN, hF.pushR]
  cases a <;> cases b with
  | zero => simp <;> ring
  | succ b => cases b <;> simp <;> ring

end MinJump

end

/-! ## Module Closing -/
section

/-! Terminal counts. We need only a ratio between consecutive closing weights. -/
namespace MinJump
open List

def closing (a b c : ℕ) := tour across (row a b c)

theorem closing_stable : Stable (tour across) :=
  ⟨fun h => tour_perm across_sym h, tour_flip across_sym⟩

theorem closing_one : closing 0 1 0 = 1 := by
  simp [closing, row, tour, across, LR]

theorem closing_mixed (a b c : ℕ) (h : 0 < a + b + c) :
    closing a (b+1) c = ((b : ℚ) + 2*c) * closing a b c := by
  unfold closing
  rw [← closing_stable.pushM, tour_first _ _ _ (row_ne h), takeRight]
  simp only [show (false,true) = LR from rfl, show (true,true) = RR from rfl,
    closing_stable.pushM, closing_stable.pushR]
  cases b <;> cases c <;> simp
  ring

theorem closing_pure (a c : ℕ) :
    closing (a+1) 0 (c+1) = 2 * ((c : ℚ)+1) * closing a 1 c := by
  unfold closing
  rw [← pushL (tour across), tour_first _ _ _ (row_ne (by omega)), takeRight]
  simp only [closing_stable.pushN, Nat.add_sub_cancel, Nat.cast_zero, zero_mul,
    zero_add, Nat.cast_add, Nat.cast_one]

theorem closing_left (a : ℕ) : closing (a+1) 0 0 = 0 := by
  cases a with
  | zero => simp [closing, row, tour, across, LL]
  | succ a =>
    unfold closing
    rw [← pushL (tour across), tour_first _ _ _ (row_ne (by omega)), takeRight]
    simp

theorem closing_right (c : ℕ) : closing 0 0 (c+1) = 0 := by
  cases c with
  | zero => simp [closing, row, tour, across, RR]
  | succ c =>
    unfold closing
    rw [← closing_stable.pushR, tour_first _ _ _ (row_ne (by omega)), takeLeft]
    simp

theorem closing_unbalanced (a b c : ℕ) (hne : a ≠ c) : closing a b c = 0 := by
  induction a generalizing b c with
  | zero =>
    induction b with
    | zero => cases c with
      | zero => contradiction
      | succ => exact closing_right _
    | succ b ih => rw [closing_mixed _ _ _ (by omega), ih, mul_zero]
  | succ a ih =>
    induction b with
    | zero => cases c with
      | zero => exact closing_left _
      | succ => rw [closing_pure, ih _ _ (by omega), mul_zero]
    | succ b ib => rw [closing_mixed _ _ _ (by omega), ib, mul_zero]

theorem closing_ratio (a b : ℕ) :
    (2*(a : ℚ)+1) * closing (a+1) b (a+1) = 2*(a+1) * closing a (b+2) a := by
  induction b with
  | zero =>
    rw [closing_pure, closing_mixed a 1 a (by omega)]
    push_cast
    ring
  | succ b ih =>
    rw [closing_mixed _ _ _ (by omega), closing_mixed a (b+2) a (by omega)]
    push_cast
    linear_combination ((b:ℚ) + 2*(a+1)) * ih

theorem closing_pos (a b : ℕ) (h : 0 < 2*a+b) : 0 < closing a b a := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => omega
    | succ b =>
      clear h
      induction b with
      | zero => rw [closing_one]; norm_num
      | succ b ih =>
        rw [closing_mixed _ _ _ (by omega)]
        positivity
  | succ a ih =>
    have e := closing_ratio a b
    have hp := ih (b+2) (by omega)
    apply pos_of_mul_pos_right _ (show (0:ℚ) ≤ 2*a+1 by positivity)
    rw [e]
    positivity

end MinJump

end

/-! ## Module Bulk -/
section

/-! The staircase. Removing its first pair gives a uniform transition for every size. -/
namespace MinJump
open List

inductive Gate
  | base : Bool → Gate
  | lo : ℕ → Gate
  | hi : ℕ → Gate
open Gate

def link : Edge Gate
  | base x, base y => across x y
  | base x, lo _ | lo _, base x => across x false
  | base x, hi _ | hi _, base x => across x true
  | lo i, hi j | hi j, lo i => if i ≤ j then 1 else 0
  | _, _ => 0

theorem link_sym : Sym link := by
  intro x y
  cases x <;> cases y <;> simp [link, across_sym _ _]

def later : Gate → Gate
  | base x => base x
  | lo i => lo (i+1)
  | hi i => hi (i+1)

theorem link_later (x y) : link (later x) (later y) = link x y := by
  cases x <;> cases y <;> simp [link, later]

def absorb : Gate → Gate
  | lo 0 => base false
  | x => x

theorem link_absorb (x y) : link (absorb x) (absorb y) = link x y := by
  have one : ∀ a b, link (absorb a) b = link a b := by
    intro a b
    cases a with
    | base | hi => rfl
    | lo i =>
      cases i with
      | succ => rfl
      | zero =>
        cases b <;> simp [link, absorb, across, eq_comm]
  rw [one, link_sym, one, link_sym]

def single {α : Type} (a : α) : Block α := (a,a)

def fringe (m : ℕ) : List (Block Gate) :=
  (range m).map (single ∘ hi) ++ (range m).map (single ∘ lo)

@[simp] theorem fringe_len (m : ℕ) : (fringe m).length = 2*m := by simp [fringe, two_mul]

theorem fringe_step (m : ℕ) : (fringe (m+1)).Perm
    (single (hi 0) :: single (lo 0) :: (fringe m).map (liftBlock later)) := by
  simp only [fringe, range_succ_eq_map, map_cons, cons_append, map_append, map_map]
  exact Perm.cons _ perm_middle

theorem hidden_later (m : ℕ) :
    ∀ q ∈ (fringe m).map (liftBlock later),
      link (hi 0) q.1 = 0 ∧ link (hi 0) q.2 = 0 := by
  simp only [fringe, map_append, map_map, mem_append, mem_map]
  rintro q (⟨i,_,rfl⟩|⟨i,_,rfl⟩) <;> simp [Function.comp, liftBlock, later, single, link]

theorem absorbed_later (m : ℕ) :
    ((fringe m).map (liftBlock later)).map (liftBlock absorb) =
      (fringe m).map (liftBlock later) := by
  simp only [fringe, map_append, map_map]
  rfl

def bulk (m : ℕ) (s : Row) : ℚ :=
  tour link (s.map (liftBlock base) ++ fringe m) / 4^m

theorem bulk_stable (m : ℕ) : Stable (bulk m) where
  perm h := congrArg (· / (4:ℚ)^m) (tour_perm link_sym ((h.map _).append_right _))
  flip a b _ := congrArg (· / (4:ℚ)^m) (tour_flip link_sym (base a) (base b) _)

theorem bulk_zero (s : Row) : bulk 0 s = tour across s := by
  simp only [bulk, fringe, range_zero, map_nil, append_nil, pow_zero, div_one]
  exact tour_relabel base _ (fun _ _ => rfl)

theorem first_pair (m : ℕ) (s : Row) :
    tour link (s.map (liftBlock base) ++ fringe (m+1)) =
    tour link (single (hi 0) :: ((LL :: s).map (liftBlock base) ++
      (fringe m).map (liftBlock later))) := by
  rw [tour_perm link_sym ((fringe_step m).append_left _), tour_perm link_sym perm_middle,
    tour_perm link_sym (Perm.cons _ perm_middle)]
  rw [← tour_relabel absorb _ link_absorb]
  simp only [map_cons, map_append, absorbed_later, cons_append]
  rw [map_map]
  rfl

theorem bulk_transition (m : ℕ) (s : Row) (hs : 1 ≤ s.length) :
    4 * bulk (m+1) s = joinTwo (across true) (LL :: s) (bulk m) := by
  unfold bulk
  rw [first_pair, show single (hi 0) = (hi 0, hi 0) from rfl,
    tour_eliminate link_sym (hi 0) base (LL :: s) _ (by simp; omega) (hidden_later m)]
  have later_tour : ∀ t : Row,
      tour link (t.map (liftBlock base) ++ (fringe m).map (liftBlock later)) =
        tour link (t.map (liftBlock base) ++ fringe m) := by
    intro t
    have ht := tour_relabel later (t.map (liftBlock base) ++ fringe m) link_later
    rw [map_append, map_map] at ht
    exact ht
  have weight : (fun a => link (hi 0) (base a)) = across true := by
    funext a
    exact across_sym _ _
  simp_rw [later_tour, weight]
  rw [pow_succ, ← mul_div_assoc, mul_comm (4 : ℚ), mul_div_mul_right _ _ (by norm_num : (4:ℚ) ≠ 0)]
  exact joinTwo_scale _ _ _ _

theorem bulk_step (m a b c : ℕ) (hs : 0 < a+b+c) :
    4 * bulk (m+1) (row a b c) =
    4*(a+1)*(a+b)*bulk m (row a b c) +
      (b : ℚ)*(b-1)*bulk m (row (a+1) (b-2) (c+1)) := by
  rw [bulk_transition _ _ (by rw [row_len]; omega), join_formula (bulk_stable m)]

theorem bulk_unbalanced (m a b c : ℕ) (hne : a ≠ c) : bulk m (row a b c) = 0 := by
  induction m generalizing a b c with
  | zero => rw [bulk_zero]; exact closing_unbalanced _ _ _ hne
  | succ m ih =>
    have e := bulk_step m a b c (by omega)
    rw [ih _ _ _ hne, ih _ _ _ (by omega)] at e
    linarith

end MinJump

end

/-! ## Module States -/
section

/-! Balanced states and their scalar transition equations. -/
namespace MinJump

abbrev Seq := ℕ → ℚ

def top (D : ℕ) := D / 2
def root (D a : ℕ) : ℚ := (a+1 : ℚ)*((D:ℚ)-a)
def rise (D a : ℕ) : ℚ := ((D:ℚ)-2*a)*((D:ℚ)-2*a-1)/4
def Y (D a : ℕ) : Seq := fun m => bulk m (row a (D-2*a) a)

theorem halves (D : ℕ) : D = 2 * top D ∨ D = 2 * top D + 1 := by unfold top; omega

theorem root_pos {D a : ℕ} (hD : 0 < D) (ha : a ≤ top D) : 0 < root D a := by
  unfold root
  have : (a:ℚ) < D := by exact_mod_cast (show a < D by unfold top at ha; omega)
  exact mul_pos (by positivity) (sub_pos.mpr this)

theorem root_mono {D a b : ℕ} (ha : a ≤ b) (hb : b ≤ top D) :
    root D a ≤ root D b := by
  rcases ha.eq_or_lt with rfl|h
  · exact le_rfl
  have h₁ : (0:ℚ) ≤ b - (a:ℚ) := sub_nonneg.mpr (by exact_mod_cast h.le)
  have hh : a + b + 1 ≤ D := by unfold top at hb; omega
  have h₂ : (a:ℚ) + b + 1 ≤ D := by exact_mod_cast hh
  unfold root
  nlinarith [mul_nonneg h₁ (sub_nonneg.mpr h₂)]

theorem rise_pos {D a : ℕ} (ha : a < top D) : 0 < rise D a := by
  have h : 2*a + 1 < D := by unfold top at ha; omega
  have h' : 2*(a:ℚ)+1 < D := by exact_mod_cast h
  exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)

theorem rise_top (D : ℕ) : rise D (top D) = 0 := by
  rcases halves D with h|h
  · have hh : (D:ℚ) = 2*(top D:ℚ) := by exact_mod_cast h
    unfold rise
    rw [hh]
    ring
  · have hh : (D:ℚ) = 2*(top D:ℚ)+1 := by exact_mod_cast h
    unfold rise
    rw [hh]
    ring

theorem Y_step {D a : ℕ} (hD : 0 < D) (ha : a ≤ top D) (m : ℕ) :
    Y D a (m+1) = root D a * Y D a m + rise D a * Y D (a+1) m := by
  have hh : 2*a ≤ D := by unfold top at ha; omega
  have h := bulk_step m a (D-2*a) a (by omega)
  rw [show D-2*a-2 = D-2*(a+1) by omega, Nat.cast_sub hh, Nat.cast_mul, Nat.cast_ofNat] at h
  unfold Y root rise
  linear_combination h / 4

theorem Y_start {D a : ℕ} (hD : 0 < D) (ha : a ≤ top D) : 0 < Y D a 0 := by
  unfold Y
  rw [bulk_zero]
  exact closing_pos a (D-2*a) (by unfold top at ha; omega)

theorem Y_ratio {D a : ℕ} (ha : a < top D) :
    (2*(a:ℚ)+1)*Y D (a+1) 0 = 2*(a+1)*Y D a 0 := by
  unfold Y
  rw [bulk_zero, bulk_zero]
  have e := closing_ratio a (D-2*(a+1))
  rw [show D-2*(a+1)+2 = D-2*a by unfold top at ha; omega] at e
  exact e

/-- A finite sum, with multiplicity, of possible balanced continuations. -/
inductive SumOf (D : ℕ) : Seq → Prop
  | nil : SumOf D 0
  | state (a : ℕ) (h : a ≤ top D) : SumOf D (Y D a)
  | plus {f g} : SumOf D f → SumOf D g → SumOf D (f+g)

def HasFirst (D : ℕ) (f : Seq) := ∃ g, SumOf D g ∧ f = Y D 0 + g

theorem HasFirst.plus {D} {f g : Seq} (hf : HasFirst D f) (hg : SumOf D g) :
    HasFirst D (f+g) := by
  obtain ⟨u,hu,rfl⟩ := hf
  exact ⟨u+g,hu.plus hg,add_assoc _ _ _⟩

theorem HasFirst.weak {D} {f : Seq} (hf : HasFirst D f) : SumOf D f := by
  obtain ⟨u,hu,rfl⟩ := hf
  exact (SumOf.state _ (Nat.zero_le _)).plus hu

theorem bulk_sum (s : Row) (D : ℕ) (hl : s.length = D) :
    SumOf D (fun m => bulk m s) ∧ (Mixed s → HasFirst D (fun m => bulk m s)) := by
  obtain ⟨a,b,c,h,hm,he⟩ := canonical s
  have eq : (fun m => bulk m s) = (fun m => bulk m (row a b c)) :=
    funext fun m => he _ (bulk_stable m)
  rw [eq]
  by_cases e : a = c
  · subst c
    have hb : D - 2*a = b := by omega
    rw [show (fun m => bulk m (row a b a)) = Y D a by unfold Y; rw [hb]]
    refine ⟨.state a (by unfold top; omega), fun hs => ?_⟩
    rw [(hm hs).1]
    exact ⟨0,.nil,(add_zero _).symm⟩
  · rw [show (fun m => bulk m (row a b c)) = 0 from funext (fun m => bulk_unbalanced m _ _ _ e)]
    exact ⟨.nil, fun hs => False.elim (e ((hm hs).1.trans (hm hs).2.symm))⟩

end MinJump

end

/-! ## Module Expansion -/
section

/-! A finite sum over two ends preserves a nonnegative expansion. A specified pair
of eligible ends can witness the presence of the first state. -/
namespace MinJump
open List
variable {α : Type} {D : ℕ}

def collect (s : List α) (f : α → List α → Seq) : Seq :=
  fun m => pick s (fun a r => f a r m)

theorem collect_sum (s : List α) (f : α → List α → Seq)
    (hf : ∀ a r, r.length+1 = s.length → SumOf D (f a r)) :
    SumOf D (collect s f) := by
  induction s generalizing f with
  | nil => exact .nil
  | cons p s ih =>
    refine (hf p s rfl).plus (ih (fun a r => f a (p :: r)) ?_)
    intro a r hr
    exact hf _ _ (by simp [hr])

theorem collect_first (p : α) (s : List α) (f : α → List α → Seq)
    (hf : ∀ a r, r.length = s.length → SumOf D (f a r))
    (hp : HasFirst D (f p s)) : HasFirst D (collect (p :: s) f) := by
  refine hp.plus (collect_sum s (fun a r => f a (p :: r)) ?_)
  intro a r hr
  exact hf _ _ hr

def weighted (z : ℚ) (f : Seq) : Seq := fun m => z * f m

def choose (w : α → ℚ) (s : List (Block α)) (f : α → List (Block α) → Seq) : Seq :=
  collect s (fun p r => weighted (w p.1) (f p.2 r) + weighted (w p.2) (f p.1 r))

def Binary (w : α → ℚ) := ∀ a, w a = 0 ∨ w a = 1

theorem SumOf.weight {f : Seq} {z : ℚ} (hf : SumOf D f) (hz : z = 0 ∨ z = 1) :
    SumOf D (weighted z f) := by
  rcases hz with rfl|rfl
  · rw [show weighted 0 f = 0 from funext (fun i => zero_mul (f i))]
    exact .nil
  · rw [show weighted 1 f = f from funext (fun i => one_mul (f i))]
    exact hf

variable {w : α → ℚ}

theorem choose_sum (hw : Binary w) (s : List (Block α)) (f : α → List (Block α) → Seq)
    (hf : ∀ a r, r.length+1 = s.length → SumOf D (f a r)) : SumOf D (choose w s f) := by
  apply collect_sum
  intro p r hr
  exact ((hf _ _ hr).weight (hw _)).plus ((hf _ _ hr).weight (hw _))

theorem choose_first (hw : Binary w) (x : α) (hx : w x = 1) (s : List (Block α))
    (f : α → List (Block α) → Seq)
    (hf : ∀ a r, r.length = s.length → SumOf D (f a r)) (hp : HasFirst D (f x s)) :
    HasFirst D (choose w (single x :: s) f) := by
  apply collect_first
  · intro p r hr
    exact ((hf _ _ hr).weight (hw _)).plus ((hf _ _ hr).weight (hw _))
  · change HasFirst D (weighted (w x) (f x s) + weighted (w x) (f x s))
    rw [hx, show weighted 1 (f x s) = f x s from funext (fun i => one_mul _)]
    exact hp.plus hp.weak

def merge (w : α → ℚ) (s : List (Block α)) (f : List (Block α) → Seq) : Seq :=
  choose w s (fun b r => choose w r (fun d t => f ((d,b) :: t)))

theorem merge_eval (w : α → ℚ) (s : List (Block α)) (f : List (Block α) → Seq) (m : ℕ) :
    merge w s f m = joinTwo w s (fun r => f r m) := rfl

theorem merge_sum (hw : Binary w) (s : List (Block α)) (f : List (Block α) → Seq)
    (hf : ∀ t, t.length+1 = s.length → SumOf D (f t)) : SumOf D (merge w s f) := by
  apply choose_sum hw
  intro b r hr
  apply choose_sum hw
  intro d t ht
  exact hf _ (by simp [ht,hr])

theorem merge_first (hw : Binary w) (x y : α) (hx : w x = 1) (hy : w y = 1)
    (s : List (Block α)) (f : List (Block α) → Seq)
    (hf : ∀ t, t.length = s.length+1 → SumOf D (f t)) (hp : HasFirst D (f ((y,x) :: s))) :
    HasFirst D (merge w (single x :: single y :: s) f) := by
  apply choose_first hw x hx
  · intro b r hr
    apply choose_sum hw
    intro d t ht
    exact hf _ (by simpa only [length_cons] using ht.trans hr)
  · apply choose_first hw y hy
    · intro d t ht
      exact hf _ (by simp [ht])
    · exact hp

end MinJump

end

/-! ## Module Centre -/
section

/-! Elimination of the central interval, with two side options at each marker slot. -/
namespace MinJump
open List Gate

inductive Out
  | left : ℕ → Out
  | right : ℕ → Out
  | flag : Bool → Out
open Out

def side : Out → Bool
  | left _ => false
  | right _ => true
  | flag b => b

def sees (i : ℕ) : Out → ℚ
  | left j => if j ≤ i then 1 else 0
  | right j => if i ≤ j then 1 else 0
  | flag b => if b then 0 else 1

theorem sees_binary (i) : Binary (sees i) := by
  intro p
  cases p <;> simp [sees] <;> omega

inductive Vertex
  | port : Out → Vertex
  | mid : ℕ → Vertex
  | wing : Gate → Vertex
  | pin
open Vertex

def graph : Edge Vertex
  | pin, pin => 2
  | pin, _ | _, pin => 1
  | mid i, port p | port p, mid i => sees i p
  | mid _, _ | _, mid _ => 0
  | port a, port b => across (side a) (side b)
  | port a, wing g | wing g, port a => link (base (side a)) g
  | wing g, wing h => link g h

theorem graph_sym : Sym graph := by
  intro x y
  cases x <;> cases y <;> simp [graph, across_sym _ _, link_sym _ _]

abbrev Frame := List (Block Out)
def fixed (s : Frame) := s.map (liftBlock port)
def centres (l : List ℕ) := l.map (single ∘ mid)
def wings (m : ℕ) := (fringe m).map (liftBlock wing)
def tally (l : List ℕ) (s : Frame) : Seq :=
  fun m => tour graph (fixed s ++ (centres l ++ wings m)) / 4^m

theorem tally_perm (l : List ℕ) {s t : Frame} (h : s.Perm t) : tally l s = tally l t :=
  funext fun _ => congrArg (· / _) (tour_perm graph_sym ((h.map _).append_right _))

theorem hidden_wings (i : ℕ) (l : List ℕ) (m : ℕ) :
    ∀ q ∈ centres l ++ wings m, graph (mid i) q.1 = 0 ∧ graph (mid i) q.2 = 0 := by
  simp only [centres, wings, mem_append, mem_map]
  rintro q (⟨j,_,rfl⟩ | ⟨a,_,rfl⟩) <;> exact ⟨rfl,rfl⟩

theorem tally_step (i : ℕ) (l : List ℕ) (s : Frame) (hs : 2 ≤ s.length) :
    tally (i :: l) s = merge (sees i) s (tally l) := by
  funext m
  simp only [tally, centres, map_cons, Function.comp_apply, cons_append, merge_eval]
  rw [tour_perm graph_sym perm_middle]
  change tour graph ((mid i, mid i) :: (s.map (liftBlock port) ++ (centres l ++ wings m))) / _ = _
  rw [tour_eliminate graph_sym (mid i) port s _ hs (hidden_wings i l m), joinTwo_scale]
  rfl

theorem tally_zero (s : Frame) :
    tally [] s = fun m => bulk m (s.map (liftBlock side)) := by
  let p : Out ⊕ Gate → Vertex := Sum.elim port wing
  let q : Out ⊕ Gate → Gate := Sum.elim (base ∘ side) id
  have rel : (fun a b => graph (p a) (p b)) = (fun a b => link (q a) (q b)) := by
    funext a b
    cases a <;> cases b
    · rfl
    · rfl
    · exact link_sym _ _
    · rfl
  funext m
  let u : List (Block (Out ⊕ Gate)) :=
    s.map (liftBlock Sum.inl) ++ (fringe m).map (liftBlock Sum.inr)
  have e : tour graph (u.map (liftBlock p)) = tour link (u.map (liftBlock q)) := by
    rw [tour_map, tour_map, rel]
  simp only [u, map_append, map_map] at e
  simp only [tally, fixed, centres, wings, map_nil, nil_append, bulk, map_map]
  have eq : liftBlock q ∘ liftBlock (@Sum.inr Out Gate) = id := rfl
  rw [eq, map_id] at e
  exact congrArg (· / (4:ℚ)^m) e

theorem tally_sum {D : ℕ} (hd : 1 ≤ D) (l : List ℕ) (s : Frame)
    (hs : s.length = l.length + D) : SumOf D (tally l s) := by
  induction l generalizing s with
  | nil =>
    rw [tally_zero]
    exact (bulk_sum _ _ (by simpa using hs)).1
  | cons i l ih =>
    rw [length_cons] at hs
    rw [tally_step _ _ _ (by omega)]
    apply merge_sum (sees_binary i)
    exact fun t ht => ih t (by omega)

def pairs : List ℕ → Frame
  | [] => []
  | i :: l => single (left i) :: single (right i) :: pairs l

@[simp] theorem pairs_len (l : List ℕ) : (pairs l).length = 2*l.length := by
  induction l <;> simp_all [pairs]
  omega

theorem tally_first {D : ℕ} (hd : 1 ≤ D) (l : List ℕ) (s : Frame)
    (hs : s.length + l.length = D) (hm : Mixed (s.map (liftBlock side))) :
    HasFirst D (tally l (pairs l ++ s)) := by
  induction l generalizing s with
  | nil =>
    rw [pairs, nil_append, tally_zero]
    exact (bulk_sum _ _ (by simpa using hs)).2 hm
  | cons i l ih =>
    rw [length_cons] at hs
    rw [pairs, cons_append, cons_append, tally_step _ _ _ (by simp)]
    apply merge_first (sees_binary i) _ _ (by simp [sees]) (by simp [sees])
    · intro t ht
      apply tally_sum hd
      simp only [length_append, pairs_len] at ht
      omega
    · rw [tally_perm _ perm_middle.symm]
      apply ih _ (by simp; omega)
      simp only [map_cons, Mixed, mem_cons]
      rintro p (rfl|hp)
      · change true ≠ false
        decide
      · exact hm p hp

end MinJump

end

/-! ## Module Marker -/
section

/-! Splitting the free marker slots is linear in each slot separately. -/
namespace MinJump
open List Out Vertex Gate

def mark (b : Bool) := port (flag b)

theorem pin_decomp (x : Vertex) :
    graph pin x = graph (mark true) x + graph (mark false) x := by
  cases x with
  | pin => norm_num [mark, graph]
  | mid i => simp [mark, graph, sees]
  | port a =>
    cases a with
    | flag b => cases b <;> simp [mark, graph, side, across]
    | left | right => simp [mark, graph, side, across]
  | wing x =>
    cases x with
    | base b => cases b <;> simp [graph, mark, side, link, across]
    | hi | lo => simp [graph, mark, side, link, across]

theorem split_pin (y : Vertex) (s : List (Block Vertex)) :
    path graph pin y s =
    path graph (mark true) y s + path graph (mark false) y s := by
  by_cases h : s = []
  · simp [h, pin_decomp]
  rw [path_first_of_ne _ _ _ h, path_first_of_ne _ _ _ h, path_first_of_ne _ _ _ h,
    ← pick_add]
  apply pick_congr
  intro p r _
  simp only [step, pin_decomp]
  ring

def input (d m : ℕ) := fixed (pairs (range d)) ++ (centres (range d) ++ wings m)

def total (d : ℕ) : Seq := fun m => path graph pin pin (input d m) / 4^m

def marked (d : ℕ) (x y : Bool) : Seq :=
  tally (range d) ((flag x,flag y) :: pairs (range d))

theorem total_split (d : ℕ) :
    total d = (marked d false true + marked d true true) +
      (marked d true false + marked d false false) := by
  funext m
  unfold total
  rw [split_pin, path_sym graph_sym (mark true) pin, path_sym graph_sym (mark false) pin,
    split_pin (mark true), split_pin (mark false),
    add_comm (path graph (mark true) (mark true) _), add_div, add_div, add_div]
  rfl

theorem total_first (d : ℕ) : HasFirst (d+1) (total d) := by
  have each : ∀ x y, SumOf (d+1) (marked d x y) :=
    fun x y => tally_sum (by omega) _ _ (by simp; omega)
  have pos : HasFirst (d+1) (marked d false true) := by
    unfold marked
    rw [tally_perm _ (perm_append_singleton _ _).symm]
    apply tally_first (by omega) _ _ (by simp; omega)
    simp [Mixed, liftBlock, side]
  rw [total_split]
  exact (pos.plus (each _ _)).plus ((each _ _).plus (each _ _))

end MinJump

end

/-! ## Module Labels -/
section

/-! Actual labels, in increasing order, using zero as the first label. -/
namespace MinJump
open List Out Vertex Gate

abbrev Jump (n x y : ℕ) : Prop := x+n < y ∨ y+n < x

/-- The number of permutations of 0,...,2n+k-1 in which every absolute jump exceeds n. -/
def count (k n : ℕ) : ℕ :=
  (((range (2*n+k)).permutations).filter (fun p => decide (p.IsChain (Jump n)))).length

def names (d m : ℕ) : List Vertex :=
  (range d).map (port ∘ left) ++ ((range m).map (wing ∘ lo) ++
  ((range d).map mid ++ ((range m).map (wing ∘ hi) ++ (range d).map (port ∘ right))))

def label (d m : ℕ) : Vertex → ℕ
  | port (left i) => i
  | wing (lo i) => d+i
  | mid i => d+m+i
  | wing (hi i) => d+m+d+i
  | port (right i) => d+m+d+m+i
  | _ => 0

theorem label_names (d m : ℕ) :
    (names d m).map (label d m) = range (3*d+2*m) := by
  rw [show 3*d+2*m = d+m+d+m+d by omega, range_add, range_add, range_add, range_add]
  simp only [names, map_append, map_map, append_assoc]
  have e : label d m ∘ (port ∘ left) = id := rfl
  rw [e, map_id]
  rfl

theorem names_len (d m : ℕ) : (names d m).length = 3*d+2*m := by
  simpa only [length_map, length_range] using congrArg List.length (label_names d m)

inductive Valid (d m : ℕ) : Vertex → Prop
  | l (i) (h : i < d) : Valid d m (port (left i))
  | u (i) (h : i < m) : Valid d m (wing (lo i))
  | c (i) (h : i < d) : Valid d m (mid i)
  | v (i) (h : i < m) : Valid d m (wing (hi i))
  | r (i) (h : i < d) : Valid d m (port (right i))

theorem valid_names (d m : ℕ) : ∀ x ∈ names d m, Valid d m x := by
  simp only [names, mem_append, mem_map, mem_range, Function.comp_apply]
  rintro x (⟨i,h,rfl⟩|⟨i,h,rfl⟩|⟨i,h,rfl⟩|⟨i,h,rfl⟩|⟨i,h,rfl⟩)
  · exact .l _ h
  · exact .u _ h
  · exact .c _ h
  · exact .v _ h
  · exact .r _ h

theorem Valid.pin_right {d m x} (hx : Valid d m x) : graph x pin = 1 := by cases hx <;> rfl

set_option maxHeartbeats 800000 in
theorem valid_link {d m n : ℕ} (he : d+m=n+1) {x y} (hx : Valid d m x) (hy : Valid d m y) :
    graph x y = if Jump n (label d m x) (label d m y) then 1 else 0 := by
  split
  all_goals
    cases hx <;> cases hy <;> simp only [graph, link, side, across, sees, label, Jump,
      reduceCtorEq, ↓reduceIte] at * <;> first | rfl | omega | (split <;> first | rfl | omega)

theorem fixed_perm (l : List ℕ) :
    (fixed (pairs l)).Perm ((l.map (single ∘ port ∘ left)) ++ l.map (single ∘ port ∘ right)) := by
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    simp only [fixed, pairs, map_cons, cons_append]
    exact Perm.cons _ ((Perm.cons _ ih).trans perm_middle.symm)

theorem reverse_ends {α : Type} (r c v u : List α) :
    (r ++ (c ++ (v ++ u))).Perm (u ++ (c ++ (v ++ r))) := by
  have e : ((r ++ (c ++ v)) ++ u).Perm (u ++ ((c ++ v) ++ r)) :=
    perm_append_comm.trans (perm_append_comm.append_left _)
  simpa only [append_assoc] using e

theorem input_perm (d m : ℕ) : (input d m).Perm ((names d m).map single) := by
  apply ((fixed_perm (range d)).append_right (centres (range d) ++ wings m)).trans
  simp only [names, centres, wings, fringe, map_append, map_map, append_assoc]
  exact (reverse_ends _ _ _ _).append_left _

end MinJump

end

/-! ## Module Bridge -/
section

/-! From the literal permutation count to the finite positive expansion. -/
namespace MinJump
open List Vertex

def indicator (n : ℕ) (p : List ℕ) : ℚ := if p.IsChain (Jump n) then 1 else 0

theorem orders_congr {α : Type} {s : List α} {f g : List α → ℚ}
    (h : ∀ p, p.Perm s → f p = g p) : orders s f = orders s g := by
  unfold orders
  have e : s.permutations'.map f = s.permutations'.map g :=
    map_congr_left fun p hp => h p (mem_permutations'.mp hp)
  rw [e]

theorem filter_sum (n : ℕ) (s : List (List ℕ)) :
    (s.map (indicator n)).sum = ((s.filter (fun p => decide (p.IsChain (Jump n)))).length : ℚ) := by
  induction s with
  | nil => simp
  | cons p s ih =>
    by_cases h : p.IsChain (Jump n) <;> simp [indicator, h, ih, add_comm]

theorem orders_count (k n : ℕ) : orders (range (2*n+k)) (indicator n) = (count k n : ℚ) := by
  unfold orders count
  rw [((permutations_perm_permutations' _).map _).sum_eq.symm, filter_sum]

variable {d m n : ℕ}
theorem walk (he : d+m=n+1) (x : Vertex) (p : List Vertex)
    (hx : Valid d m x) (hp : ∀ z ∈ p, Valid d m z) :
    word graph x pin (p.map single) =
      2^p.length * indicator n ((x :: p).map (label d m)) := by
  induction p generalizing x with
  | nil => simp [word, hx.pin_right, indicator]
  | cons y p ih =>
    have hy := hp y mem_cons_self
    simp only [map_cons, word, single, valid_link he hx hy,
      ih y hy (fun z hz => hp z (mem_cons_of_mem _ hz)), length_cons,
      indicator, isChain_cons_cons, pow_succ]
    by_cases h : Jump n (label d m x) (label d m y) <;> simp [h]
    split <;> ring


theorem pinned_walk (he : d+m=n+1) (p : List Vertex)
    (hne : p ≠ []) (hp : ∀ z ∈ p, Valid d m z) :
    word graph pin pin (p.map single) =
      2^p.length * indicator n (p.map (label d m)) := by
  cases p with
  | nil => contradiction
  | cons x p =>
    have hx := hp x mem_cons_self
    have h := walk he x p hx (fun z hz => hp z (mem_cons_of_mem _ hz))
    rw [map_cons, word]
    change graph pin x * word graph x pin (map single p) +
      graph pin x * word graph x pin (map single p) = _
    rw [h, graph_sym pin x, hx.pin_right, length_cons, pow_succ]
    ring

/-- The exact bridge. The only scale factor is independent of the step number. -/
theorem total_count (he : d+m=n+1) :
    total d m = 2^(3*d) * (count (d+2) n : ℚ) := by
  have hn : 3*d+2*m = 2*n+(d+2) := by omega
  have ord : orders (names d m) (fun p => word graph pin pin (p.map single)) =
      orders (names d m) (fun p => 2^(3*d+2*m) * indicator n (p.map (label d m))) := by
    apply orders_congr
    intro p hp
    have hl := hp.length_eq.trans (names_len d m)
    have hne : p ≠ [] := by intro e; rw [e, length_nil] at hl; omega
    rw [pinned_walk he p hne (fun z hz => valid_names d m z (hp.mem_iff.mp hz)), hl]
  unfold total
  rw [path_perm _ _ _ (input_perm d m), path, orders_map, ord, orders_mul, ← orders_map,
    label_names, show range (3*d+2*m) = range (2*n+(d+2)) from congrArg range hn,
    orders_count, pow_add, pow_mul (2:ℚ) 2 m, show (2:ℚ)^2 = 4 by norm_num]
  rw [mul_right_comm, mul_div_cancel_right₀ _ (by positivity)]

end MinJump

end

/-! ## Module Separated -/
section

/-! ## Rational non-cancellation -/

/-! Rational sign of the lower spectral coefficients. All polynomials are finite. -/
open Polynomial
namespace Separated
noncomputable section

def th (p : ℚ[X]) := X * derivative p

lemma thc (p : ℚ[X]) (j : ℕ) : (th p).coeff j = j * p.coeff j := by
  cases j with
  | zero => simp [th]
  | succ n => rw [th, coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

def eqn (b a : ℚ) (p : ℚ[X]) :=
  C 4 * th (derivative p) + C a * derivative p -
  (C b * (C (b-1) * p - C 2 * th p) - C 2 * th (C (b-1) * p - C 2 * th p))

lemma eqn_coeff (p : ℚ[X]) (b a : ℚ) (j : ℕ) :
    (eqn b a p).coeff j =
    (4*j+a)*(j+1)*p.coeff (j+1) - (b-2*j)*(b-1-2*j)*p.coeff j := by
  simp only [eqn, coeff_add, coeff_sub, coeff_C_mul, thc, coeff_derivative]
  ring

lemma reflection (p : ℚ[X]) (b : ℚ) :
    eqn b (-2) (p.comp (1-X)) = (eqn b (8-4*b) p).comp (1-X) := by
  simp only [eqn, th, derivative_sub, derivative_mul, derivative_comp, derivative_C,
    derivative_X, derivative_one, sub_comp, add_comp, mul_comp, C_comp, X_comp,
    one_comp, zero_comp, map_zero]
  simp only [map_sub, map_mul, map_ofNat, map_neg, map_one]
  ring

def weight (H : ℕ → ℚ) (i : ℕ) (p : ℚ[X]) : ℚ :=
  p.sum (fun n a => a * H (i+n))

lemma w_add (H : ℕ → ℚ) (i : ℕ) (p q : ℚ[X]) :
    weight H i (p+q) = weight H i p + weight H i q :=
  sum_add_index p q _ (by simp) (by intros; exact add_mul _ _ _)

lemma w_pow (H : ℕ → ℚ) (i n : ℕ) (a : ℚ) :
    weight H i (C a * X^n) = a * H (i+n) := by
  rw [C_mul_X_pow_eq_monomial, weight, sum_monomial_index _ _ (by simp)]

lemma w_mul (H : ℕ → ℚ) (i : ℕ) (a : ℚ) (p : ℚ[X]) :
    weight H i (C a * p) = a * weight H i p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, w_add, hp, hq, w_add, mul_add]
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul, w_pow, w_pow, mul_assoc]

lemma w_shift (H : ℕ → ℚ) (i : ℕ) (p : ℚ[X]) :
    weight H i (p*X) = weight H (i+1) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, w_add, hp, hq, w_add]
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_succ, w_pow, w_pow,
        show i+(n+1) = i+1+n by omega]

def dd (H : ℕ → ℚ) (i j : ℕ) := weight H i ((1-X)^j)

lemma dd_zero (H : ℕ → ℚ) (i : ℕ) : dd H i 0 = H i := by
  simpa [dd] using w_pow H i 0 1

lemma dd_succ (H : ℕ → ℚ) (i j : ℕ) :
    dd H i (j+1) = dd H i j - dd H (i+1) j := by
  unfold dd
  rw [pow_succ, mul_sub, mul_one, ← w_shift H i, eq_sub_iff_add_eq, ← w_add, sub_add_cancel]

lemma dd_ratio (H : ℕ → ℚ)
    (step : ∀ i : ℕ, (2*(i:ℚ)+1)*H (i+1) = (2*i+2)*H i) (i j : ℕ) :
    (2*(i:ℚ)+2*j+1)*dd H (i+1) j = (2*i+2)*dd H i j := by
  induction j generalizing i with
  | zero => simpa [dd_zero] using step i
  | succ j ih =>
    have e := ih (i+1)
    rw [Nat.cast_succ] at e
    rw [dd_succ, dd_succ, Nat.cast_succ]
    linarith only [ih i,e]

lemma dd_neg (H : ℕ → ℚ) (pos : ∀ i, 0 < H i)
    (step : ∀ i : ℕ, (2*(i:ℚ)+1)*H (i+1) = (2*i+2)*H i) (i j : ℕ) :
    dd H i (j+1) < 0 := by
  induction j with
  | zero =>
    rw [dd_succ, dd_zero, dd_zero]
    have hi : (0:ℚ) ≤ i := by positivity
    nlinarith [step i, pos i]
  | succ j ih =>
    have e := dd_ratio H step i (j+1)
    rw [Nat.cast_succ] at e
    rw [dd_succ]
    have hi : (0:ℚ) ≤ i := by positivity
    have hj : (0:ℚ) ≤ j := by positivity
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hj ih.le,
      mul_nonneg hi (show (0:ℚ) ≤ 0 from le_rfl)]

lemma change_basis (H : ℕ → ℚ) (i : ℕ) (p : ℚ[X]) :
    weight H i (p.comp (1-X)) = weight (dd H i) 0 p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, w_add, hp, hq, w_add]
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, w_mul,
        w_pow, zero_add]; rfl


lemma consecutive (b j : ℕ) :
    0 ≤ ((b:ℚ)-2*j)*(b-1-2*j) := by
  by_cases h : b ≤ 2*j
  · have e : (b:ℚ) ≤ 2*j := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have e : 2*(j:ℚ)+1 ≤ b := by exact_mod_cast (show 2*j+1 ≤ b by omega)
    exact mul_nonneg (by linarith) (by linarith)

lemma reflected_sign (b : ℕ) (hb : 3 ≤ b) (q : ℚ[X])
    (hq : eqn b (-2) q = 0) (start : 0 < q.eval 1) :
    q.coeff 0 < 0 ∧ ∀ j : ℕ, 0 ≤ q.coeff (j+1) := by
  have recu (j : ℕ) := eqn_coeff q b (-2) j
  simp only [hq, coeff_zero] at recu
  have fst := recu 0
  norm_num at fst
  have b3 : (3:ℚ) ≤ b := by exact_mod_cast hb
  have fac : (2:ℚ) ≤ (b:ℚ)*(b-1) := by nlinarith
  have next (j : ℕ) : 0 < (4*((j+1:ℕ):ℚ) + -2)*(((j+1:ℕ):ℚ)+1) := by
    push_cast
    have : (0:ℚ) ≤ j := by positivity
    exact mul_pos (by linarith) (by linarith)
  have neg : q.coeff 0 < 0 := by
    by_contra! hn
    have small : q.coeff 1 + q.coeff 0 ≤ 0 := by
      nlinarith only [fst,mul_le_mul_of_nonneg_right fac hn]
    have tail (j : ℕ) : q.coeff (j+1) ≤ 0 := by
      induction j with
      | zero => linarith
      | succ j ih =>
        by_contra! h
        linarith only [recu (j+1), mul_pos (next j) h,
          mul_nonpos_of_nonneg_of_nonpos (consecutive b (j+1)) ih]
    have e := (eval_eq_sum_range (p:=q) 1)
    simp only [one_pow,mul_one] at e
    rw [Finset.sum_range_succ'] at e
    cases hd : q.natDegree with
    | zero =>
      have hx := coeff_eq_zero_of_natDegree_lt (p:=q) (n:=1) (by omega)
      rw [hd, Finset.sum_range_zero] at e
      linarith
    | succ d =>
      rw [hd, Finset.sum_range_succ'] at e
      have aux : (∑ j ∈ Finset.range d, q.coeff (j+1+1)) ≤ 0 :=
        Finset.sum_nonpos fun j _ => tail (j+1)
      linarith
  refine ⟨neg, fun j => ?_⟩
  induction j with
  | zero => nlinarith only [fst, mul_neg_of_pos_of_neg (show 0 < (b:ℚ)*(b-1) by linarith) neg]
  | succ j ih =>
    apply le_of_not_gt
    intro h
    linarith only [recu (j+1), mul_neg_of_pos_of_neg (next j) h,
      mul_nonneg (consecutive b (j+1)) ih]

/-- Lower-root sign. Input is the cross-multiplied recurrence for all coefficients
of the finite right eigenvector, including its zero extension, and the closing ratio. -/
theorem lower_sign (b : ℕ) (hb : 3 ≤ b) (p : ℚ[X]) (hp : 0 < p.coeff 0)
    (recp : ∀ j : ℕ, 4*(j+1:ℚ)*(b-2-j)*p.coeff (j+1) =
       -((b:ℚ)-2*j)*(b-1-2*j)*p.coeff j)
    (H : ℕ → ℚ) (pos : ∀ i, 0 < H i)
    (step : ∀ i : ℕ, (2*(i:ℚ)+1)*H (i+1) = (2*i+2)*H i) (i : ℕ) :
    weight H i p < 0 := by
  have e : eqn b (8-4*b) p = 0 := by
    ext j
    rw [eqn_coeff, coeff_zero]
    linarith only [recp j]
  let q := p.comp (1-X)
  have eq : eqn b (-2) q = 0 := by rw [show q = _ from rfl, reflection, e, zero_comp]
  have sp : 0 < q.eval 1 := by simpa [q, eval_comp, coeff_zero_eq_eval_zero] using hp
  obtain ⟨neg, tail⟩ := reflected_sign b hb q eq sp
  have inv : q.comp (1-X) = p := by simp [q, comp_assoc, sub_comp]
  rw [← inv, change_basis, weight, sum_over_range _ (by simp), Finset.sum_range_succ']
  simp only [zero_add, dd_zero]
  refine add_neg_of_nonpos_of_neg (Finset.sum_nonpos ?_) (mul_neg_of_neg_of_pos neg (pos i))
  exact fun j _ => mul_nonpos_of_nonneg_of_nonpos (tail j) (dd_neg H pos step i j).le

end
end Separated

/-! ## Bidiagonal operator and eventual minimality -/

open Polynomial
namespace Separated
noncomputable section


def lam (D i : ℕ) : ℚ := (i+1:ℚ)*(D-i)
def mu (D i : ℕ) : ℚ := ((D:ℚ)-2*i)*(D-1-2*i)/4

def T (D : ℕ) : Module.End ℚ V where
  toFun v j := match j with
    | 0 => lam D 0 * v 0
    | i+1 => lam D (i+1)*v (i+1) + mu D i*v i
  map_add' v w := by funext j; cases j <;> simp <;> ring
  map_smul' a v := by funext j; cases j <;> simp <;> ring

def readout (D : ℕ) (H : V) : V →ₗ[ℚ] ℚ where
  toFun v := ∑ j ∈ Finset.range (D/2+1), v j * H j
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.mul_sum, mul_assoc]

def Fits (D : ℕ) (v : V) := ∀ j, D/2 < j → v j = 0
def From (i : ℕ) (v : V) := ∀ j, j < i → v j = 0
def Good (H : V) := (∀ i, 0 < H i) ∧
    ∀ i : ℕ, (2*(i:ℚ)+1)*H (i+1) = (2*i+2)*H i
def Silent (D : ℕ) (H v : V) :=
  ∀ n : ℕ, readout D H ((T D ^ n) v) = 0
def factor (D i : ℕ) : ℚ[X] := X - C (lam D i)
def prodFrom (D i r : ℕ) : ℚ[X] :=
  ∏ j ∈ Finset.range r, factor D (i+j)
def R (D : ℕ) := prodFrom D 0 (D/2+1)

variable {D i : ℕ} {v H : V}

lemma T0 (D : ℕ) (v : V) : T D v 0 = lam D 0 * v 0 := rfl
lemma Ts (D i : ℕ) (v : V) :
    T D v (i+1) = lam D (i+1)*v (i+1) + mu D i*v i := rfl

lemma T_fits (hv : Fits D v) : Fits D (T D v) := by
  intro j hj
  cases j with
  | zero => omega
  | succ j =>
    rw [Ts, hv _ hj, mul_zero, zero_add]
    by_cases hn : D/2 < j
    · rw [hv _ hn, mul_zero]
    rcases (show D = 2*j ∨ D = 2*j+1 by omega) with h|h <;>
      rw [h, mu] <;> push_cast <;> ring

lemma T_from (D : ℕ) (hv : From i v) : From i (T D v) := by
  intro j hj
  cases j with
  | zero => rw [T0, hv _ hj, mul_zero]
  | succ j => rw [Ts, hv _ hj, hv j (by omega)]; ring

lemma T_at (D : ℕ) (hv : From i v) : T D v i = lam D i * v i := by
  cases i with
  | zero => rfl
  | succ i => rw [Ts, hv i (by omega), mul_zero, add_zero]

lemma peel (D i : ℕ) (v : V) :
    aeval (T D) (factor D i) v = T D v - lam D i • v := by
  simp [factor, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

lemma peel_from (D : ℕ) (hv : From i v) : From (i+1) (aeval (T D) (factor D i) v) := by
  rw [peel]
  intro j hj
  by_cases e : j=i
  · subst j; simp [T_at D hv]
  have h : j < i := by omega
  simp [(T_from D hv) j h, hv j h]

lemma peel_fits (i : ℕ) (hv : Fits D v) : Fits D (aeval (T D) (factor D i) v) := by
  rw [peel]
  intro j hj
  simp [T_fits hv j hj, hv j hj]

lemma peel_silent (i : ℕ) (hs : Silent D H v) :
    Silent D H (aeval (T D) (factor D i) v) := by
  intro n
  have e := hs (n+1)
  rw [pow_succ, Module.End.mul_apply] at e
  rw [peel, map_sub, map_smul, map_sub, map_smul, hs n, e, smul_zero, sub_zero]

lemma eigen_visible (good : Good H) (hi : i ≤ D/2)
    (hf : Fits D v) (hfrom : From i v) (hp : 0 < v i)
    (eig : T D v = lam D i • v) : readout D H v ≠ 0 := by
  have low : (∑ j ∈ Finset.range i, v j * H j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hfrom j (Finset.mem_range.mp hj), zero_mul]
  by_cases last : i = D/2
  · change (∑ j ∈ Finset.range (D/2+1), v j * H j) ≠ 0
    rw [← last, Finset.sum_range_succ, low, zero_add]
    exact (mul_pos hp (good.1 i)).ne'
  have hb : 2*i+3 ≤ D := by
    by_contra! h
    have he : D = 2*i+2 := by omega
    have e := congrFun eig (i+1)
    rw [Ts, Pi.smul_apply, smul_eq_mul, he] at e
    unfold lam mu at e
    push_cast at e
    linarith
  let p : ℚ[X] := ofFinsupp <| AddMonoidAlgebra.ofCoeff (Finsupp.onFinset (Finset.range (D/2+1-i))
    (fun n => v (i+n)) (by
      intro n hn
      apply Finset.mem_range.mpr
      by_contra! h
      exact hn (hf (i+n) (by omega))))
  have pc (j : ℕ) : p.coeff j = v (i+j) := rfl
  have pd : p.natDegree < D/2+1-i := by
    have pe : p.natDegree ≤ D/2-i := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [pc, hf _ (by omega)]
    omega
  have neg : weight H i p < 0 := by
    apply lower_sign (D-2*i) (by omega) p (by rwa [pc, add_zero]) _ H good.1 good.2
    intro j
    have e := congrFun eig (i+j+1)
    rw [Ts, Pi.smul_apply, smul_eq_mul] at e
    rw [pc, pc, ← Nat.add_assoc, Nat.cast_sub (by omega : 2*i ≤ D)]
    unfold lam mu at e
    push_cast at *
    linarith only [e]
  rw [weight, sum_over_range' _ (by simp) (D/2+1-i) pd] at neg
  simp only [pc] at neg
  change (∑ j ∈ Finset.range (D/2+1), v j * H j) ≠ 0
  rw [show D/2+1 = i+(D/2+1-i) by omega, Finset.sum_range_add, low, zero_add]
  exact neg.ne

lemma silent_zero_aux (good : Good H) (r : ℕ) (hr : i+r = D/2+1)
    (hf : Fits D v) (hv : From i v) (hs : Silent D H v) : v = 0 := by
  induction r generalizing i v with
  | zero =>
    funext j
    by_cases h : j < i
    · exact hv j h
    exact hf j (by omega)
  | succ r ih =>
    have hr' : i+1+r = D/2+1 := by omega
    have e := ih hr' (peel_fits i hf) (peel_from D hv) (peel_silent i hs)
    rw [peel, sub_eq_zero] at e
    have van := hs 0
    rw [pow_zero, Module.End.one_apply] at van
    rcases lt_trichotomy (v i) 0 with ht|ht|ht
    · have f : Fits D (-v) := fun j hj => by simp [hf j hj]
      have fr : From i (-v) := fun j hj => by simp [hv j hj]
      have eg : T D (-v) = lam D i • (-v) := by rw [map_neg, e, smul_neg]
      exact False.elim (eigen_visible good (by omega) f fr
        (by simpa using ht) eg (by rw [map_neg, van, neg_zero]))
    · apply ih hr' hf _ hs
      intro j hj
      by_cases hj' : j=i
      · rwa [hj']
      exact hv j (by omega)
    · exact False.elim (eigen_visible good (by omega) hf hv ht e van)

theorem silent_zero (good : Good H) (hf : Fits D v) (hs : Silent D H v) : v = 0 :=
  silent_zero_aux good (D/2+1) (i:=0) (by omega) hf (by intro j hj; omega) hs

lemma poly_fits (P : ℚ[X]) (hf : Fits D v) : Fits D (aeval (T D) P v) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    intro j hj
    simp [hp j hj, hq j hj]
  | monomial n a =>
    have fit (k : ℕ) : Fits D ((T D ^ k) v) := by
      induction k with
      | zero => simpa using hf
      | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact T_fits ih
    intro j hj
    simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, fit n j hj]

lemma poly_at (P : ℚ[X]) (D : ℕ) (hv : From i v) :
    aeval (T D) P v i = P.eval (lam D i) * v i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq,add_mul]
  | monomial n a =>
    have calcPow (k : ℕ) : From i ((T D ^ k) v) ∧ (T D ^ k) v i = lam D i ^ k * v i := by
      induction k with
      | zero => simpa using hv
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, pow_succ']
        exact ⟨T_from D ih.1, by rw [T_at D ih.1, ih.2, mul_assoc]⟩
    simp [aeval_monomial, Algebra.algebraMap_eq_smul_one,
          (calcPow n).2, eval_monomial, mul_assoc]

lemma prod_step (D i r : ℕ) :
    prodFrom D i (r+1) = prodFrom D (i+1) r * factor D i := by
  unfold prodFrom
  rw [Finset.prod_range_succ']
  rw [Nat.add_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [show i+(j+1)=i+1+j by omega]

theorem annihilates_aux (r : ℕ) (hr : i+r = D/2+1)
    (hf : Fits D v) (hv : From i v) : aeval (T D) (prodFrom D i r) v = 0 := by
  induction r generalizing i v with
  | zero =>
    simp [prodFrom]
    funext j
    by_cases h : j < i
    · exact hv j h
    exact hf j (by omega)
  | succ r ih =>
    rw [prod_step, map_mul, Module.End.mul_apply]
    exact ih (i:=i+1) (by omega) (peel_fits i hf) (peel_from D hv)

theorem annihilates (hf : Fits D v) : aeval (T D) (R D) v = 0 :=
  annihilates_aux (D/2+1) (i:=0) (by omega) hf (by intro j hj; omega)

lemma lam_step (h : i < D/2) : lam D i ≤ lam D (i+1) := by
  have hh : 2*(i:ℚ)+2 ≤ D := by exact_mod_cast (show 2*i+2 ≤ D by omega)
  unfold lam
  push_cast
  linarith

lemma ordered (j : ℕ) (h : i ≤ j) (hj : j ≤ D/2) : lam D i ≤ lam D j := by
  induction j with
  | zero => rw [show i=0 by omega]
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]
    exact le_trans (ih (by omega) (by omega)) (lam_step (by omega))

lemma peel_pos (hv : From i v) (hp : 0 < v i) (hn : ∀ j, 0 ≤ v j)
    (hi : i < D/2) (hf : Fits D v) :
    0 < aeval (T D) (factor D i) v (i+1) ∧ ∀ j, 0 ≤ aeval (T D) (factor D i) v j := by
  have subdiag : 0 < mu D i := by
    have hh : 2*(i:ℚ)+2 ≤ D := by exact_mod_cast (show 2*i+2 ≤ D by omega)
    exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  constructor
  · rw [peel, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Ts]
    linarith only [mul_pos subdiag hp, mul_le_mul_of_nonneg_right (lam_step hi) (hn (i+1))]
  intro j
  by_cases h1 : j < i+1
  · rw [peel_from D hv j h1]
  by_cases h2 : D/2 < j
  · rw [peel_fits i hf j h2]
  cases j with
  | zero => omega
  | succ j =>
    rw [peel, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Ts]
    have mn : 0 ≤ mu D j := div_nonneg (consecutive D j) (by norm_num)
    linarith only [mul_nonneg mn (hn j),
      mul_le_mul_of_nonneg_right (ordered (i:=i) (j+1) (by omega) (le_of_not_gt h2)) (hn (j+1))]

theorem divides_aux (r : ℕ) (hr : i+r = D/2+1)
    (hf : Fits D v) (hv : From i v) (hp : 0 < v i) (hn : ∀ j, 0 ≤ v j)
    (P : ℚ[X]) (hP : aeval (T D) P v = 0) : prodFrom D i r ∣ P := by
  induction r generalizing i v P with
  | zero => simp [prodFrom]
  | succ r ih =>
    have ev := poly_at P D hv
    rw [hP, Pi.zero_apply] at ev
    have dv : factor D i ∣ P :=
      dvd_iff_isRoot.mpr (IsRoot.def.mpr ((mul_eq_zero.mp ev.symm).resolve_right hp.ne'))
    obtain ⟨Q,rfl⟩ := dv
    rw [prod_step, mul_comm (factor D i)]
    apply mul_dvd_mul_right
    by_cases he : r=0
    · simp [he,prodFrom]
    have h := peel_pos hv hp hn (by omega : i < D/2) hf
    rw [mul_comm, map_mul, Module.End.mul_apply] at hP
    exact ih (i:=i+1) (by omega) (peel_fits i hf) (peel_from D hv) h.1 h.2 Q hP




def output (D : ℕ) (H : V) : Module.End ℚ V where
  toFun u n := readout D H ((T D ^ n) u)
  map_add' v w := by funext n; simp
  map_smul' a v := by funext n; simp

lemma move (P : ℚ[X]) (D : ℕ) (H v : V) :
    aeval E P (output D H v) = output D H (aeval (T D) P v) := by
  induction P using Polynomial.induction_on with
  | C a => simp [aeval_C, Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => simp [hp,hq]
  | monomial n a ih =>
    rw [show C a * X^(n+1) = X * (C a * X^n) by ring, map_mul, aeval_X,
      Module.End.mul_apply, ih, map_mul (aeval (T D)) X, aeval_X, Module.End.mul_apply]
    funext j
    change readout D H ((T D ^ (j+1)) _) = readout D H ((T D ^ j) (T D _))
    rw [pow_succ, Module.End.mul_apply]

lemma T_inj_zero (hD : 1 ≤ D) (hf : Fits D v) (h : T D v = 0) : v = 0 := by
  funext j
  change v j = 0
  induction j with
  | zero =>
    have e := congrFun h 0
    rw [T0, Pi.zero_apply] at e
    have pos : 0 < lam D 0 := by
      have : (0:ℚ) < D := by exact_mod_cast hD
      simpa [lam]
    exact (mul_eq_zero.mp e).resolve_left pos.ne'
  | succ j ih =>
    by_cases hj : D/2 < j+1
    · exact hf _ hj
    have e := congrFun h (j+1)
    rw [Ts, Pi.zero_apply, ih, mul_zero, add_zero] at e
    have pos : 0 < lam D (j+1) := by
      have hh : ((j+1:ℕ):ℚ) < D := by exact_mod_cast (show j+1 < D by omega)
      exact mul_pos (by positivity) (sub_pos.mpr hh)
    exact (mul_eq_zero.mp e).resolve_left pos.ne'

lemma tail_zero (hD : 1 ≤ D) (good : Good H) (hf : Fits D v)
    (N : ℕ) (ht : ∀ n, N ≤ n → output D H v n = 0) : v = 0 := by
  induction N generalizing v with
  | zero => exact silent_zero good hf (fun n => ht n (Nat.zero_le _))
  | succ N ih =>
    apply T_inj_zero hD hf
    apply ih (T_fits hf)
    intro n hn
    have f := ht (n+1) (by omega)
    change readout D H ((T D ^ (n+1)) v) = 0 at f
    rw [pow_succ, Module.End.mul_apply] at f
    exact f

/-- Every rational polynomial annihilating any tail of the scalar output is
divisible by the full product. Repeated factors survive the division. -/
theorem minimal_iff (hD : 1 ≤ D) (good : Good H) (hf : Fits D v)
    (hp : 0 < v 0) (hn : ∀ j, 0 ≤ v j) (P : ℚ[X]) (N : ℕ) :
    (∀ n, N ≤ n → aeval E P (output D H v) n = 0) ↔ R D ∣ P := by
  rw [move]
  constructor
  · intro ht
    have hz := tail_zero hD good (poly_fits P hf) N ht
    exact divides_aux (D/2+1) (i:=0) (by omega) hf (by intro j hj; omega) hp hn P hz
  · rintro ⟨Q,rfl⟩ n _
    rw [mul_comm, map_mul, Module.End.mul_apply, annihilates hf, map_zero, map_zero]
    rfl

theorem transfer_recurrence (H : V) (hf : Fits D v) :
    aeval E (R D) (output D H v) = 0 := by rw [move, annihilates hf, map_zero]

end
end Separated

/-! ## Literal counts and conditional statements -/

open Polynomial
namespace Separated
noncomputable section

def closing (D i : ℕ) : ℚ :=
  ((D-1).factorial : ℚ) * 4^i / (Nat.choose (2*i) i : ℚ)

lemma choose_double (i : ℕ) :
    ((i:ℚ)+1)*(Nat.choose (2*(i+1)) (i+1) : ℚ) =
      2*(2*i+1)*(Nat.choose (2*i) i : ℚ) := by
  have a := Nat.add_one_mul_choose_eq (2*i) i
  have b := Nat.choose_symm (n:=2*i+1) (k:=i) (by omega)
  rw [show 2*i+1-i=i+1 by omega] at b
  have e : Nat.choose (2*(i+1)) (i+1) = 2 * Nat.choose (2*i+1) (i+1) := by
    rw [show 2*(i+1) = (2*i+1)+1 by omega, Nat.choose_succ_succ', ← b, two_mul (Nat.choose (2*i+1) (i+1))]
  rw [e]
  have aa : (2*(i:ℚ)+1)*(Nat.choose (2*i) i : ℚ) =
      (Nat.choose (2*i+1) (i+1) : ℚ) * (i+1) := by exact_mod_cast a
  push_cast
  linarith

theorem closing_good (D : ℕ) : Good (closing D) := by
  have pos (i : ℕ) : (0:ℚ) < Nat.choose (2*i) i := by
    exact_mod_cast Nat.choose_pos (by omega : i ≤ 2*i)
  constructor
  · intro i
    unfold closing
    have hf : (0:ℚ) < (D-1).factorial := by exact_mod_cast Nat.factorial_pos (D-1)
    exact div_pos (by positivity) (pos i)
  intro i
  unfold closing
  rw [pow_succ]
  field_simp [(pos i).ne', (pos (i+1)).ne']
  have e := choose_double i
  linarith only [e]





open scoped Classical in
def circle (k n : ℕ) : ℕ :=
  (Finset.univ.filter (fun f : Fin (2*n+k) → Fin (2*n+k) =>
    Function.Bijective f ∧ (∀ a, a.val = 0 → (f a).val = 0) ∧
    (∀ a b, a.val = 1 → b.val+1 = 2*n+k → (f a).val < (f b).val) ∧
    ∀ a b, (b.val = a.val+1 ∨ (a.val+1 = 2*n+k ∧ b.val = 0)) →
      n < jump (f a) (f b))).card

open scoped Classical in
def shortCount (k n r : ℕ) : ℕ :=
  (Finset.univ.filter (fun f : Fin (2*n+k) → Fin (2*n+k) =>
    Function.Bijective f ∧
    (Finset.univ.filter (fun a => ∃ b, b.val = a.val+1 ∧ jump (f a) (f b) ≤ n)).card = r)).card



theorem product_open (k : ℕ) (hk : 2 ≤ k) : R (k-1) = Pk k := by
  unfold R prodFrom Pk
  rw [show (k-1)/2+1 = (k+1)/2 by omega]
  apply Finset.prod_congr rfl
  intro a _
  simp only [factor, lam, zero_add, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  ring_nf

theorem double_top (s : ℕ) (hs : 1 ≤ s) :
    (X-C ((s:ℚ)*(s+1)))^2 ∣ Pk (2*s+1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  unfold Pk
  rw [show (2*(t+1)+1+1)/2 = t+1+1 by omega, Finset.prod_range_succ, Finset.prod_range_succ]
  rw [mul_assoc]
  apply dvd_mul_of_dvd_right
  have eq : ((t:ℚ)+1)*(↑(2*(t+1)+1 : ℕ)-(t+1:ℚ)) =
    ((t+1:ℕ):ℚ)*(((t+1:ℕ):ℚ)+1) := by push_cast; ring
  have eq' : (((t+1:ℕ):ℚ)+1)*(↑(2*(t+1)+1 : ℕ)-(((t+1:ℕ):ℚ)+1)) =
    ((t+1:ℕ):ℚ)*(((t+1:ℕ):ℚ)+1) := by push_cast; ring
  rw [eq,eq',pow_two]



/-- Counting identity proved in the companion modules by open_bridge and circle_bridge. -/
def Bridge (f : ℕ → ℕ → ℕ) (k D : ℕ) : Prop :=
  ∃ u : V, Fits D u ∧ 0 < u 0 ∧ (∀ j, 0 ≤ u j) ∧
    tailCount f k = output D (closing D) u

theorem open_if_bridge (k : ℕ) (hk : 2 ≤ k) (bridge : Bridge count k (k-1))
    (P : ℚ[X]) (N : ℕ) :
    (∀ m, N ≤ m → aeval E P (tailCount count k) m = 0) ↔ Pk k ∣ P := by
  obtain ⟨u,hf,hp,hn,h⟩ := bridge
  rw [h, ← product_open k hk]
  exact minimal_iff (by omega) (closing_good _) hf hp hn P N

theorem circle_if_bridge (k : ℕ) (hk : 3 ≤ k) (bridge : Bridge circle k (k-2))
    (P : ℚ[X]) (N : ℕ) :
    (∀ m, N ≤ m → aeval E P (tailCount circle k) m = 0) ↔ R (k-2) ∣ P := by
  obtain ⟨u,hf,hp,hn,h⟩ := bridge
  rw [h]
  exact minimal_iff (by omega) (closing_good _) hf hp hn P N

theorem odd_if_bridge (s : ℕ) (hs : 1 ≤ s) (bridge : Bridge count (2*s+1) (2*s))
    (P : ℚ[X]) (N : ℕ)
    (h : ∀ m, N ≤ m → aeval E P (tailCount count (2*s+1)) m = 0) :
    (X-C ((s:ℚ)*(s+1)))^2 ∣ P :=
  dvd_trans (double_top s hs) ((open_if_bridge _ (by omega) bridge P N).mp h)

end
end Separated

/-! ## Finite matrix and scalar extensions -/

open Polynomial
namespace Separated
noncomputable section

def matrixT (D : ℕ) : Matrix (Fin (D/2+1)) (Fin (D/2+1)) ℚ :=
  fun i j => if i = j then lam D i else if i.val = j.val+1 then mu D j else 0

theorem characteristic (D : ℕ) : (matrixT D).charpoly = R D := by
  have h : (matrixT D).BlockTriangular OrderDual.toDual := by
    intro i j hj
    change i < j at hj
    have e : i.val ≠ j.val+1 := by omega
    simp [matrixT, ne_of_lt hj, e]
  rw [Matrix.charpoly, Matrix.det_of_isLowerTriangular _ h.charmatrix]
  simp only [Matrix.charmatrix_apply_eq, matrixT, if_true, R, prodFrom, zero_add, factor]
  exact Fin.prod_univ_eq_prod_range (fun i => X - C (lam D i)) _

variable {K : Type*} [Field K] [Algebra ℚ K]

def proj (f : Module.Dual ℚ K) (P : K[X]) : ℚ[X] :=
  ofFinsupp <| AddMonoidAlgebra.ofCoeff (Finsupp.onFinset P.support (fun i => f (P.coeff i)) (by
    intro i hi
    apply Polynomial.mem_support_iff.mpr
    intro he
    exact hi (by simp [he])))

lemma proj_coeff (f : Module.Dual ℚ K) (P : K[X]) (i : ℕ) :
    (proj f P).coeff i = f (P.coeff i) := rfl

lemma proj_deg (f : Module.Dual ℚ K) (P : K[X]) :
    (proj f P).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [proj_coeff, coeff_eq_zero_of_natDegree_lt hn, map_zero]

lemma proj_eval (f : Module.Dual ℚ K) (P : K[X]) (c : ℚ) :
    (proj f P).eval c = f (P.eval (algebraMap ℚ K c)) := by
  have e (p : ℚ[X]) (hp : p.natDegree ≤ P.natDegree) :
      p.eval c = ∑ i ∈ Finset.range (P.natDegree+1), p.coeff i * c^i := by
    rw [eval_eq_sum_range]
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp))
    intro i _ hi
    rw [coeff_eq_zero_of_natDegree_lt (by simp at hi; omega : p.natDegree < i), zero_mul]
  rw [e _ (proj_deg f P),eval_eq_sum_range,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [proj_coeff, ← map_pow, mul_comm (P.coeff i), ← Algebra.smul_def, map_smul,
    smul_eq_mul, mul_comm]

lemma proj_mul (f : Module.Dual ℚ K) (P : K[X]) (c : ℚ) :
    proj f ((X - C (algebraMap ℚ K c))*P) = (X-C c)*proj f P := by
  ext i
  rw [proj_coeff, sub_mul, sub_mul, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul,
    map_sub, ← Algebra.smul_def, map_smul, smul_eq_mul, proj_coeff]
  cases i with
  | zero => rw [coeff_X_mul_zero,coeff_X_mul_zero,map_zero]
  | succ i => rw [coeff_X_mul,coeff_X_mul,proj_coeff]

lemma proj_div (D i r : ℕ) (P : K[X]) :
    (∀ f : Module.Dual ℚ K, prodFrom D i r ∣ proj f P) ↔
    (prodFrom D i r).map (algebraMap ℚ K) ∣ P := by
  induction r generalizing i P with
  | zero => simp [prodFrom]
  | succ r ih =>
    rw [prod_step, mul_comm, Polynomial.map_mul]
    have ne := X_sub_C_ne_zero (lam D i)
    constructor
    · intro h
      have hf : X - C (algebraMap ℚ K (lam D i)) ∣ P := by
        apply dvd_iff_isRoot.mpr
        rw [IsRoot.def, ← Module.forall_dual_apply_eq_zero_iff ℚ]
        intro f
        rw [← proj_eval]
        exact IsRoot.def.mp (dvd_iff_isRoot.mp (dvd_trans (dvd_mul_right _ _) (h f)))
      obtain ⟨Q,rfl⟩ := hf
      rw [factor,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
      apply mul_dvd_mul_left
      apply (ih _ Q).mp
      intro f
      have u := h f
      rw [proj_mul] at u
      exact (mul_dvd_mul_iff_left ne).mp u
    · rw [factor,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
      rintro ⟨Q,rfl⟩ f
      rw [mul_assoc, proj_mul]
      exact mul_dvd_mul_left _ ((ih _ _).mpr (dvd_mul_right _ Q) f)

/-- Literal coefficient sum of a forward recurrence in any field over the rationals. -/
def applyRec (P : K[X]) (s : V) (n : ℕ) : K :=
  ∑ j ∈ Finset.range (P.natDegree+1), algebraMap ℚ K (s (n+j)) * P.coeff j

lemma E_power (n j : ℕ) (s : V) : (E^j) s n = s (n+j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (E^j) s (n+1) = _
    rw [ih, show n+1+j=n+j.succ by omega]

lemma acts (p : ℚ[X]) (s : V) (n : ℕ) :
    aeval E p s n = p.sum (fun j a => s (n+j)*a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, Pi.add_apply, hp, hq,
      sum_add_index _ _ _ (by simp) (by intros; exact mul_add _ _ _)]
  | monomial j a =>
    rw [sum_monomial_index _ _ (by simp), aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply,
      smul_eq_mul,E_power,mul_comm]

theorem field_minimal {D : ℕ} {H u : V} (hD : 1 ≤ D) (good : Good H)
    (hf : Fits D u) (hp : 0 < u 0) (hn : ∀ j, 0 ≤ u j) (P : K[X]) (N : ℕ) :
    (∀ n, N ≤ n → applyRec P (output D H u) n = 0) ↔
    (R D).map (algebraMap ℚ K) ∣ P := by
  rw [R, ← proj_div]
  have ident (f : Module.Dual ℚ K) (n : ℕ) :
      aeval E (proj f P) (output D H u) n = f (applyRec P (output D H u) n) := by
    rw [acts, sum_over_range' _ (by simp) (P.natDegree+1)
      (Nat.lt_succ_of_le (proj_deg f P)), applyRec, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [proj_coeff, ← Algebra.smul_def, map_smul, smul_eq_mul]
  constructor
  · intro h f
    apply (minimal_iff hD good hf hp hn _ N).mp
    intro n hN
    rw [ident, h n hN, map_zero]
  · intro h n hN
    apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
    intro f
    rw [← ident]
    exact (minimal_iff hD good hf hp hn _ N).mpr (h f) n hN

theorem field_open_if_bridge (k : ℕ) (hk : 2 ≤ k) (bridge : Bridge count k (k-1))
    (P : K[X]) (N : ℕ) :
    (∀ n, N ≤ n → applyRec P (tailCount count k) n = 0) ↔
    (Pk k).map (algebraMap ℚ K) ∣ P := by
  obtain ⟨u,hf,hp,hn,h⟩ := bridge
  rw [h, ← product_open k hk]
  exact field_minimal (by omega) (closing_good _) hf hp hn P N

theorem field_circle_if_bridge (k : ℕ) (hk : 3 ≤ k) (bridge : Bridge circle k (k-2))
    (P : K[X]) (N : ℕ) :
    (∀ n, N ≤ n → applyRec P (tailCount circle k) n = 0) ↔
    (R (k-2)).map (algebraMap ℚ K) ∣ P := by
  obtain ⟨u,hf,hp,hn,h⟩ := bridge
  rw [h]
  exact field_minimal (by omega) (closing_good _) hf hp hn P N

end
end Separated

end

/-! ## Module Transfer -/
section

/-! Match the block calculation to the forward transfer from the supplied algebraic proof. -/
namespace MinJump
open Separated
noncomputable section

theorem all_mixed (b : ℕ) : closing 0 (b+1) 0 = (b.factorial : ℚ) := by
  induction b with
  | zero => simpa using closing_one
  | succ b ih =>
    rw [closing_mixed 0 (b+1) 0 (by omega), ih, Nat.factorial_succ]
    push_cast
    ring

theorem start_exact {D : ℕ} (hd : 1 ≤ D) (a : ℕ) (ha : a ≤ top D) :
    Y D a 0 = Separated.closing D a := by
  induction a with
  | zero =>
    unfold Y Separated.closing
    rw [bulk_zero]
    have e := all_mixed (D-1)
    rw [Nat.sub_add_cancel hd] at e
    simpa [closing] using e
  | succ a ih =>
    apply mul_left_cancel₀ (show (2*(a:ℚ)+1) ≠ 0 by positivity)
    rw [Y_ratio ha, (closing_good D).2 a, ih (by omega)]
    ring

def unitState (a : ℕ) : V := fun j => if j=a then 1 else 0

lemma unit_fit {D a : ℕ} (ha : a ≤ top D) : Fits D (unitState a) := by
  intro j hj
  unfold top at ha
  exact if_neg (by omega)

lemma unit_nonneg (a j) : 0 ≤ unitState a j := by unfold unitState; split <;> norm_num

lemma T_unit (D a : ℕ) :
    T D (unitState a) = root D a • unitState a + rise D a • unitState (a+1) := by
  have em : mu D a = rise D a := by unfold mu rise; ring
  funext j
  cases j with
  | zero =>
    cases a <;> simp [T0, unitState, lam, root]
  | succ j =>
    rw [Ts]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitState, Nat.succ.injEq]
    by_cases h : j = a
    · subst j; simp [em]
    · by_cases h' : j+1 = a
      · subst a; simp [lam, root]
      · simp [h, h']

lemma out_unit (D a m : ℕ) :
    output D (Separated.closing D) (unitState a) (m+1) =
    root D a * output D (Separated.closing D) (unitState a) m +
    rise D a * output D (Separated.closing D) (unitState (a+1)) m := by
  let O := output D (Separated.closing D)
  have step : O (unitState a) (m+1) = O (T D (unitState a)) m := by
    change readout D _ ((T D ^ (m+1)) _) = readout D _ ((T D ^ m) _)
    rw [pow_succ, Module.End.mul_apply]
  rw [step, T_unit, map_add, map_smul, map_smul]
  rfl

theorem Y_unit {D : ℕ} (hd : 1 ≤ D) (a : ℕ) (ha : a ≤ top D) :
    Y D a = output D (Separated.closing D) (unitState a) := by
  funext m
  induction m generalizing a with
  | zero =>
    rw [start_exact hd a ha]
    change _ = readout D _ ((T D ^ 0) (unitState a))
    have hin : a ∈ Finset.range (D/2+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le ha)
    simp [readout, unitState, ite_mul, hin]
  | succ m ih =>
    rw [Y_step hd ha, out_unit, ih a ha]
    rcases ha.eq_or_lt with h|h
    · rw [h, rise_top, zero_mul, zero_mul]
    · rw [ih _ h]

theorem SumOf.vector {D : ℕ} (hd : 1 ≤ D) {f : Seq} (hf : SumOf D f) :
    ∃ u : V, Fits D u ∧ (∀ j, 0 ≤ u j) ∧ f = output D (Separated.closing D) u := by
  induction hf with
  | nil => exact ⟨0,fun _ _ => rfl,fun _ => le_rfl,(map_zero _).symm⟩
  | state a ha => exact ⟨unitState a,unit_fit ha,unit_nonneg a,Y_unit hd a ha⟩
  | plus _ _ ih ig =>
    obtain ⟨u,hu,pu,rfl⟩ := ih
    obtain ⟨v,hv,pv,rfl⟩ := ig
    exact ⟨u+v,fun j hj => by simp [hu j hj,hv j hj],
      fun j => add_nonneg (pu j) (pv j),(map_add _ _ _).symm⟩

theorem HasFirst.vector {D : ℕ} (hd : 1 ≤ D) {f : Seq} (hf : HasFirst D f) :
    ∃ u : V, Fits D u ∧ 0 < u 0 ∧ (∀ j, 0 ≤ u j) ∧ f = output D (Separated.closing D) u := by
  obtain ⟨g,hg,rfl⟩ := hf
  obtain ⟨u,hu,pu,rfl⟩ := hg.vector hd
  have fit : Fits D (unitState 0) := unit_fit (Nat.zero_le _)
  refine ⟨unitState 0 + u,fun j hj => by simp [fit j hj,hu j hj],
    add_pos_of_pos_of_nonneg (show 0 < unitState 0 0 by simp [unitState]) (pu 0),
    fun j => add_nonneg (unit_nonneg _ j) (pu j),?_⟩
  rw [map_add, Y_unit hd 0 (Nat.zero_le _)]

theorem make_bridge {D k : ℕ} (hd : 1 ≤ D) (f : ℕ → ℕ → ℕ)
    (c : ℚ) (hc : 0 < c) (hf : HasFirst D (fun m => c * tailCount f k m)) :
    Bridge f k D := by
  obtain ⟨u,hu,pu,nu,h⟩ := hf.vector hd
  refine ⟨c⁻¹ • u,fun j hj => by simp [hu j hj],mul_pos (inv_pos.mpr hc) pu,
    fun j => mul_nonneg (inv_pos.mpr hc).le (nu j),?_⟩
  rw [map_smul, ← h]
  funext m
  exact (inv_mul_cancel_left₀ hc.ne' _).symm

theorem list_bridge (k : ℕ) (hk : 2 ≤ k) : Bridge count k (k-1) := by
  obtain ⟨d,rfl⟩ : ∃ d, k = d+2 := ⟨k-2,by omega⟩
  rw [show d+2-1 = d+1 by omega]
  apply make_bridge (by omega) _ (2^(3*d)) (by positivity)
  suffices he : (fun m => (2:ℚ)^(3*d) * tailCount count (d+2) m) = total d by
    rw [he]
    exact total_first d
  funext m
  change 2^(3*d) * (count (d+2) (d+2-3+m) : ℚ) = total d m
  by_cases hd : d = 0
  · subst d
    have h : total 0 (m+1) = total 0 m := by
      obtain ⟨u,hu,_,_,e⟩ := (total_first 0).vector (by decide)
      have idT : T 1 u = u := by
        funext i
        cases i with
        | zero => simp [T0,lam]
        | succ i => rw [T_fits hu _ (by omega), hu _ (by omega)]
      rw [e]
      change readout _ _ ((T 1 ^ (m+1)) u) = readout _ _ ((T 1 ^ m) u)
      rw [pow_succ, Module.End.mul_apply, idT]
    rw [← h]
    exact (total_count (by omega)).symm
  · exact (total_count (by omega)).symm

end
end MinJump

end

/-! ## Module Bijection -/
section

/-! Two equivalent representations of a permutation. -/
namespace MinJump
open List
open scoped Classical
variable {N : ℕ}

def values (f : Fin N → Fin N) : List ℕ := ofFn fun i => (f i).val

theorem values_inj : Function.Injective (values (N:=N)) := by
  intro f g h
  have e := ofFn_injective h
  exact funext fun i => Fin.ext (congrFun e i)

theorem values_perm {f : Fin N → Fin N} (hf : Function.Bijective f) :
    (values f).Perm (range N) := by
  have nd : (values f).Nodup := nodup_ofFn.mpr (Fin.val_injective.comp hf.1)
  rw [perm_ext_iff_of_nodup nd nodup_range]
  intro i
  rw [values, mem_ofFn, mem_range]
  constructor
  · rintro ⟨a,rfl⟩
    exact (f a).isLt
  · intro hi
    obtain ⟨a,ha⟩ := hf.2 ⟨i,hi⟩
    exact ⟨a,congrArg Fin.val ha⟩

theorem perm_values {s : List ℕ} (hs : s.Perm (range N)) :
    ∃ f : Fin N → Fin N, Function.Bijective f ∧ values f = s := by
  have hl : s.length = N := hs.length_eq.trans length_range
  let f : Fin N → Fin N := fun i =>
    ⟨s[i.val]'(by omega),mem_range.mp (hs.mem_iff.mp (getElem_mem _))⟩
  have e : values f = s := by
    unfold values
    apply ext_getElem
    · simp [hl]
    · intro i h₁ h₂
      rw [List.getElem_ofFn]
  have nd := hs.nodup_iff.mpr nodup_range
  rw [← e, values, nodup_ofFn] at nd
  have inj : Function.Injective f := fun x y h => nd (congrArg Fin.val h)
  exact ⟨f,Finite.injective_iff_bijective.mp inj,e⟩

theorem transport (N : ℕ) (P : (Fin N → Fin N) → Prop) (Q : List ℕ → Prop)
    [DecidablePred Q] [DecidablePred (fun f => Function.Bijective f ∧ P f)]
    (hp : ∀ f, Function.Bijective f → (P f ↔ Q (values f))) :
    (Finset.univ.filter (fun f => Function.Bijective f ∧ P f)).card =
      (((range N).permutations).filter (fun p => decide (Q p))).length := by
  rw [← List.toFinset_card_of_nodup ((nodup_permutations _ nodup_range).filter _)]
  apply Finset.card_bij (fun f _ => values f)
  · intro f hf
    obtain ⟨_,hb,h⟩ := Finset.mem_filter.mp hf
    simpa only [mem_toFinset,mem_filter,mem_permutations,decide_eq_true_eq] using
      And.intro (values_perm hb) ((hp f hb).mp h)
  · exact fun _ _ _ _ h => values_inj h
  · intro p h
    simp only [mem_toFinset,mem_filter,mem_permutations,decide_eq_true_eq] at h
    obtain ⟨f,hf,e⟩ := perm_values h.1
    exact ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf,(hp f hf).mpr (e.symm ▸ h.2)⟩,e⟩

theorem jump_iff (n : ℕ) (x y : Fin N) :
    n < Separated.jump x y ↔ Jump n x.val y.val := by unfold Separated.jump Jump; omega

theorem values_chain (n : ℕ) (f : Fin N → Fin N) :
    (∀ a b, b.val = a.val + 1 → n < Separated.jump (f a) (f b)) ↔
      (values f).IsChain (Jump n) := by
  rw [isChain_iff_getElem]
  simp only [values,length_ofFn,List.getElem_ofFn]
  constructor
  · intro h i hi
    exact (jump_iff n _ _).mp (h ⟨i,by omega⟩ ⟨i+1,hi⟩ rfl)
  · intro h a b hb
    have ht : a.val+1 < N := by omega
    have he : b = ⟨a.val+1,ht⟩ := Fin.ext hb
    subst b
    exact (jump_iff n _ _).mpr (h a.val ht)

theorem count_eq (k n : ℕ) : Separated.count k n = count k n := by
  unfold Separated.count count
  exact transport _ _ (fun p => p.IsChain (Jump n)) (fun f _ => values_chain n f)

end MinJump

end

/-! ## Module Open -/
section

/-! Unconditional theorems for the exact count in the supplied file. -/
namespace Separated
open Polynomial

theorem open_bridge (k : ℕ) (hk : 2 ≤ k) : Bridge count k (k-1) := by
  rw [show count = MinJump.count from funext fun k => funext (MinJump.count_eq k)]
  exact MinJump.list_bridge k hk

theorem open_minimal (k : ℕ) (hk : 2 ≤ k) (P : ℚ[X]) (N : ℕ) :
    (∀ m, N ≤ m → aeval E P (tailCount count k) m = 0) ↔ Pk k ∣ P :=
  open_if_bridge k hk (open_bridge k hk) P N

theorem open_recurrence (k : ℕ) (hk : 2 ≤ k) :
    aeval E (Pk k) (tailCount count k) = 0 := by
  funext m
  exact (open_minimal k hk _ 0).mpr dvd_rfl m (Nat.zero_le _)

theorem odd_required (s : ℕ) (hs : 1 ≤ s) (P : ℚ[X]) (N : ℕ)
    (h : ∀ m, N ≤ m → aeval E P (tailCount count (2*s+1)) m = 0) :
    (X-C ((s:ℚ)*(s+1)))^2 ∣ P :=
  dvd_trans (double_top s hs) ((open_minimal _ (by omega) P N).mp h)

theorem open_field {K : Type*} [Field K] [Algebra ℚ K]
    (k : ℕ) (hk : 2 ≤ k) (P : K[X]) (N : ℕ) :
    (∀ n, N ≤ n → applyRec P (tailCount count k) n = 0) ↔
    (Pk k).map (algebraMap ℚ K) ∣ P :=
  field_open_if_bridge k hk (open_bridge k hk) P N

/-- The statement at the original, unshifted indices. -/
theorem separated_permutations {K : Type*} [Field K] [Algebra ℚ K]
    (k : ℕ) (hk : 2 ≤ k) (P : K[X]) (N : ℕ) (hN : k-3 ≤ N) :
    (∀ n, N ≤ n → (∑ j ∈ Finset.range (P.natDegree+1),
      algebraMap ℚ K (count k (n+j) : ℚ) * P.coeff j) = 0) ↔
    (Pk k).map (algebraMap ℚ K) ∣ P := by
  rw [← open_field k hk P (N-(k-3))]
  simp only [applyRec, tailCount, ← Nat.add_assoc]
  constructor
  · intro h n hn
    exact h (k-3+n) (by omega)
  · intro h n hn
    have e := h (n-(k-3)) (by omega)
    rw [show k-3+(n-(k-3)) = n by omega] at e
    exact e

end Separated

end

/-! ## Module Oriented -/
section

/-! Read the finite function with its rotation fixed at zero. -/
namespace MinJump
open List
open scoped Classical
noncomputable section

def oriented (p : List ℕ) : Prop := ∀ x ∈ p.head?, ∀ y ∈ p.getLast?, x < y
def circular (n : ℕ) (p : List ℕ) : Prop := ((0 :: p) ++ [0]).IsChain (Jump n)
def rooted (n : ℕ) (s : List ℕ) : Prop :=
  s.head? = some 0 ∧ oriented s.tail ∧ (s ++ [0]).IsChain (Jump n)

theorem finite_root {N : ℕ} (hN : 3 ≤ N) (n : ℕ) (f : Fin N → Fin N) :
    ((∀ a, a.val = 0 → (f a).val = 0) ∧
    (∀ a b, a.val = 1 → b.val+1 = N → (f a).val < (f b).val) ∧
    ∀ a b, (b.val = a.val+1 ∨ (a.val+1 = N ∧ b.val = 0)) →
      n < Separated.jump (f a) (f b)) ↔ rooted n (values f) := by
  let z : Fin N := ⟨0,by omega⟩
  let u : Fin N := ⟨1,by omega⟩
  let v : Fin N := ⟨N-1,by omega⟩
  have h0 : (values f).head? = some (f z).val := by
    rw [head?_eq_getElem?, values, getElem?_eq_getElem (by simp; omega), List.getElem_ofFn]
  have h1 : (values f).tail.head? = some (f u).val := by
    rw [head?_eq_getElem?, values, getElem?_eq_getElem (by simp; omega),
      getElem_tail,List.getElem_ofFn]
  have hl : (values f).getLast? = some (f v).val := by
    rw [getLast?_eq_getElem?, values, length_ofFn, getElem?_eq_getElem (by simp; omega),
      List.getElem_ofFn]
  have ht : (values f).tail.getLast? = some (f v).val := by
    rw [getLast?_eq_getElem?, values, length_tail, length_ofFn,
      getElem?_eq_getElem (by simp; omega),getElem_tail,List.getElem_ofFn]
    have hv : (⟨N-1-1+1,by omega⟩ : Fin N) = v := Fin.ext (by dsimp [v]; omega)
    simp only [hv]
  simp only [rooted,oriented,h0,h1,ht, isChain_append,hl, head?_cons,
    Option.mem_def, Option.some.injEq, forall_eq']
  constructor
  · rintro ⟨zero,ori,h⟩
    have ha := zero z rfl
    refine ⟨ha,ori u v rfl (by dsimp [v]; omega),(values_chain n f).mp ?_,?_⟩
    · exact fun a b hab => h a b (.inl hab)
    · refine ⟨by simp,?_⟩
      rw [← ha]
      exact (jump_iff _ _ _).mp (h v z (.inr ⟨by dsimp [v]; omega,rfl⟩))
  · rintro ⟨zero,ori,chains,last⟩
    refine ⟨?_,?_,?_⟩
    · intro a ha
      rw [show a=z from Fin.ext ha]
      exact zero
    · intro a b ha hb
      rw [show a=u from Fin.ext ha,show b=v from Fin.ext (by dsimp [v]; omega)]
      exact ori
    · rintro a b (hab|⟨ha,hb⟩)
      · exact (values_chain n f).mpr chains a b hab
      · rw [show a=v from Fin.ext (by dsimp [v]; omega),show b=z from Fin.ext hb,
          jump_iff,zero]
        exact last.2

def ind (p : Prop) : ℚ := if p then 1 else 0

theorem order_filter (s : List ℕ) (Q : List ℕ → Prop) [DecidablePred Q] :
    orders s (fun p => ind (Q p)) =
      (((s.permutations).filter (fun p => decide (Q p))).length : ℚ) := by
  rw [orders, ((permutations_perm_permutations' _).map _).sum_eq.symm]
  induction s.permutations with
  | nil => simp
  | cons p s ih =>
    by_cases h : Q p <;> simp [h,ind,add_comm] at * <;> exact ih

theorem circle_filter (k n : ℕ) (hk : 3 ≤ k) :
    (Separated.circle k n : ℚ) =
      orders (range (2*n+k)) (fun p => ind (rooted n p)) := by
  rw [order_filter]
  unfold Separated.circle
  exact congrArg Nat.cast (transport _ _ (rooted n) (fun f _ => finite_root (by omega) n f))

theorem circle_orders (k n r : ℕ) (hk : 3 ≤ k) (hr : 2*n+k = r+1) :
    (Separated.circle k n : ℚ) = orders ((range r).map Nat.succ)
      (fun p => ind (oriented p ∧ circular n p)) := by
  rw [circle_filter k n hk,hr,range_succ_eq_map, orders_first]
  simp only [reduceCtorEq,↓reduceIte,zero_add,pick_cons]
  have h0 : pick ((range r).map Nat.succ) (fun a s =>
      orders (0 :: s) (fun p => ind (rooted n (a :: p)))) = 0 := by
    rw [pick_map, ← pick_zero (range r)]
    apply pick_congr
    intro b t _
    simp [rooted,ind,orders]
  rw [h0,add_zero]
  apply orders_congr
  intro p _
  simp [rooted,circular]

end
end MinJump

end

/-! ## Module Reversal -/
section

/-! For a fixed first label the two cyclic orientations are distinct. -/
namespace MinJump
open List
open scoped Classical
noncomputable section

lemma orders_reverse {s : List ℕ} (hs : s.Nodup) (f : List ℕ → ℚ) :
    orders s (fun p => f p.reverse) = orders s f := by
  have nd : s.permutations'.Nodup :=
    (permutations_perm_permutations' s).nodup_iff.mp (nodup_permutations s hs)
  have inj : Function.Injective (List.reverse (α:=ℕ)) :=
    fun x y h => by simpa using congrArg List.reverse h
  have h : (s.permutations'.map List.reverse).Perm s.permutations' := by
    rw [perm_ext_iff_of_nodup (nd.map inj) nd]
    intro p
    simp only [mem_map, mem_permutations']
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (reverse_perm _).trans hx
    · intro hp
      exact ⟨p.reverse,(reverse_perm _).trans hp,reverse_reverse _⟩
  simpa only [orders,map_map,Function.comp_def] using (h.map f).sum_eq

lemma circular_reverse (n : ℕ) (p : List ℕ) : circular n p.reverse ↔ circular n p := by
  have h : (0 :: p.reverse) ++ [0] = ((0 :: p) ++ [0]).reverse := by simp
  unfold circular
  rw [h,isChain_reverse,show (fun a b => Jump n b a) = Jump n from
    funext (fun a => funext (fun b => propext (or_comm)))]

lemma orient_reverse {p : List ℕ} (hn : p.Nodup) (hl : 2 ≤ p.length) :
    oriented p.reverse ↔ ¬ oriented p := by
  let i : Fin p.length := ⟨0,by omega⟩
  let j : Fin p.length := ⟨p.length-1,by omega⟩
  have he : p.get i ≠ p.get j := by
    intro e
    have eq := nodup_iff_injective_get.mp hn e
    have := congrArg Fin.val eq
    dsimp [i,j] at this
    omega
  have hf : p.head? = some (p.get i) := by
    rw [head?_eq_getElem?, getElem?_eq_getElem (by omega)]
    rfl
  have ht : p.getLast? = some (p.get j) := by
    rw [getLast?_eq_getElem?, getElem?_eq_getElem (by omega)]
    rfl
  simp only [oriented,head?_reverse,getLast?_reverse,hf,ht,Option.mem_def,
    Option.some.injEq,forall_eq']
  omega

theorem circle_double (k n r : ℕ) (hk : 3 ≤ k) (hr : 2*n+k = r+1) :
    orders ((range r).map Nat.succ) (fun p => ind (circular n p)) =
    2*(Separated.circle k n : ℚ) := by
  have nd : ((range r).map Nat.succ).Nodup := nodup_range.map Nat.succ_injective
  rw [circle_orders k n r hk hr,two_mul]
  let f := fun p => ind (oriented p ∧ circular n p)
  have e : orders ((range r).map Nat.succ) f + orders ((range r).map Nat.succ) f =
      orders ((range r).map Nat.succ) (fun p => f p + f p.reverse) := by
    rw [orders_add, orders_reverse nd]
  rw [e]
  apply orders_congr
  intro p hp
  have hlen : 2 ≤ p.length := by rw [hp.length_eq,length_map,length_range]; omega
  simp only [f,circular_reverse,orient_reverse (hp.nodup_iff.mpr nd) hlen]
  by_cases h : oriented p <;> simp [h,ind]

end
end MinJump

end

/-! ## Module Circle -/
section

/-! Remove the marker entirely for circular permutations. -/
namespace MinJump
open List Vertex
noncomputable section
variable {d m n : ℕ}

theorem return_walk (he : d+m=n+1) (x y : Vertex) (p : List Vertex)
    (hx : Valid d m x) (hy : Valid d m y) (hp : ∀ z ∈ p, Valid d m z) :
    word graph x y (p.map single) =
      2^p.length * indicator n (((x :: p).map (label d m)) ++ [label d m y]) := by
  induction p generalizing x with
  | nil => simp [word,valid_link he hx hy,indicator]
  | cons z p ih =>
    have hz := hp z mem_cons_self
    simp only [map_cons,word,single,valid_link he hx hz,
      ih z hz (fun w hw => hp w (mem_cons_of_mem _ hw)),length_cons,cons_append,
      indicator,isChain_cons_cons,pow_succ]
    by_cases h : Jump n (label d m x) (label d m z) <;> simp [h]
    split <;> ring

def unmarked (d : ℕ) : Seq := fun m => tour graph (input d m) / 4^m

theorem unmarked_eq (hd : 1 ≤ d) (he : d+m=n+1) :
    unmarked d m = 2^(3*d) * (Separated.circle (d+2) n : ℚ) := by
  let r := 3*d+2*m-1
  have hr : 2*n+(d+2) = r+1 := by dsimp [r]; omega
  have hn : 3*d+2*m = r+1 := by omega
  obtain ⟨x,s,hs⟩ : ∃ x s, names d m = x :: s := by
    cases h : names d m with
    | nil => have hl := names_len d m; rw [h,length_nil] at hl; omega
    | cons => exact ⟨_,_,rfl⟩
  have hv := valid_names d m
  rw [hs] at hv
  have hx := hv x mem_cons_self
  have hlabels := label_names d m
  rw [hs,map_cons,hn,range_succ_eq_map,cons.injEq] at hlabels
  have hlen : s.length = r := by
    have h := congrArg List.length hlabels.2
    simpa using h
  have ord : orders s (fun p => word graph x x (p.map single)) =
      orders s (fun p => 2^r * ind (circular n (p.map (label d m)))) := by
    apply orders_congr
    intro p hp
    rw [return_walk he x x p hx hx (fun z hz => hv z (mem_cons_of_mem _ (hp.mem_iff.mp hz))),
      hp.length_eq,hlen,map_cons,hlabels.1]
    by_cases h : ((0 :: p.map (label d m)) ++ [0]).IsChain (Jump n) <;>
      simp only [indicator,ind,circular,h,↓reduceIte]
  unfold unmarked
  rw [tour_perm graph_sym (input_perm d m), hs, map_cons, tour_cons]
  change path graph x x (s.map single) / 4^m = _
  rw [path,orders_map,ord,orders_mul,
    ← orders_map s (label d m) (fun p => ind (circular n p)),hlabels.2,
    circle_double _ _ _ (by omega) hr,← mul_assoc,← pow_succ,← hn,pow_add,pow_mul (2:ℚ) 2 m,
    show (2:ℚ)^2 = 4 by norm_num,mul_right_comm,mul_div_cancel_right₀ _ (by positivity)]

theorem unmarked_first (d : ℕ) (hd : 1 ≤ d) : HasFirst d (unmarked d) := by
  have h := tally_first (D:=d) hd (range d) [] (by simp) (by simp [Mixed])
  rw [append_nil] at h
  exact h

end
end MinJump

namespace Separated
open Polynomial

theorem circle_bridge (k : ℕ) (hk : 3 ≤ k) : Bridge circle k (k-2) := by
  obtain ⟨d,rfl⟩ : ∃ d, k = d+2 := ⟨k-2,by omega⟩
  rw [Nat.add_sub_cancel]
  apply MinJump.make_bridge (by omega) _ (2^(3*d)) (by positivity)
  suffices he : (fun m => (2:ℚ)^(3*d) * tailCount circle (d+2) m) = MinJump.unmarked d by
    rw [he]
    exact MinJump.unmarked_first d (by omega)
  funext m
  change 2^(3*d) * (circle (d+2) (d+2-3+m) : ℚ) = _
  exact (MinJump.unmarked_eq (by omega) (by omega)).symm

theorem circle_minimal (k : ℕ) (hk : 3 ≤ k) (P : ℚ[X]) (N : ℕ) :
    (∀ m, N ≤ m → aeval E P (tailCount circle k) m = 0) ↔ R (k-2) ∣ P :=
  circle_if_bridge k hk (circle_bridge k hk) P N

theorem circle_recurrence (k : ℕ) (hk : 3 ≤ k) :
    aeval E (R (k-2)) (tailCount circle k) = 0 := by
  funext m
  exact (circle_minimal _ hk _ 0).mpr dvd_rfl m (Nat.zero_le _)

theorem circle_field {K : Type*} [Field K] [Algebra ℚ K]
    (k : ℕ) (hk : 3 ≤ k) (P : K[X]) (N : ℕ) :
    (∀ n, N ≤ n → applyRec P (tailCount circle k) n = 0) ↔
    (R (k-2)).map (algebraMap ℚ K) ∣ P :=
  field_circle_if_bridge k hk (circle_bridge k hk) P N

end Separated

end

/-! ## Module Filters -/
section

/-! Successive first-order operators. Orient the first high factor toward positive
growth and subsequent high factors in the opposite direction. -/
namespace MinJump

def diff (x : ℚ) (f : Seq) : Seq := fun n => f (n+1) - x*f n
def direction (r : ℕ) : ℚ := if r = 0 then 1 else -1

def high (D : ℕ) : ℕ → Seq → Seq
  | 0, f => f
  | r+1, f => weightedSeq (direction r) (diff (root D (top D-r)) (high D r f))
where
  weightedSeq (x : ℚ) (f : Seq) : Seq := fun n => x * f n

def low (D : ℕ) (s : ℕ) : ℕ → Seq → Seq
  | 0, f => f
  | i+1, f => low D (s+1) i (diff (root D s) f)

theorem high_next (D r : ℕ) (f : Seq) (m : ℕ) :
    high D (r+1) f m = direction r *
      (high D r f (m+1) - root D (top D-r)*high D r f m) := rfl

theorem diff_add (x : ℚ) (f g : Seq) : diff x (f+g) = diff x f + diff x g := by
  funext n
  simp only [diff, Pi.add_apply]
  ring

theorem diff_scale (x c : ℚ) (f : Seq) : diff x (fun m => c*f m) = fun m => c*diff x f m := by
  funext n
  simp only [diff]
  ring

theorem diff_comm (x y : ℚ) (f : Seq) : diff x (diff y f) = diff y (diff x f) := by
  funext n
  simp only [diff]
  ring

theorem high_add (D r : ℕ) (f g : Seq) : high D r (f+g) = high D r f + high D r g := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext n
    simp only [Pi.add_apply, high_next, ih]
    ring

theorem high_zero (D r : ℕ) : high D r 0 = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => funext n; simp [high_next, ih]

theorem low_add (D s i : ℕ) (f g : Seq) :
    low D s i (f+g) = low D s i f + low D s i g := by
  induction i generalizing s f g with
  | zero => rfl
  | succ i ih => rw [low, low, low, diff_add, ih]

theorem low_scale (D s i : ℕ) (x : ℚ) (f : Seq) :
    low D s i (fun m => x*f m) = fun m => x*low D s i f m := by
  induction i generalizing s f with
  | zero => rfl
  | succ i ih => simp only [low, diff_scale, ih]

theorem low_zero (D s i : ℕ) : low D s i 0 = 0 := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    rw [low, show diff (root D s) 0 = 0 by funext n; simp [diff], ih]

theorem low_diff (D s i : ℕ) (x : ℚ) (f : Seq) :
    low D s i (diff x f) = diff x (low D s i f) := by
  induction i generalizing s f with
  | zero => rfl
  | succ i ih =>
    rw [low, low, diff_comm, ih]

theorem low_last (D s i : ℕ) (f : Seq) :
    low D s (i+1) f = diff (root D (s+i)) (low D s i f) := by
  induction i generalizing s f with
  | zero => simp [low]
  | succ i ih =>
    rw [low, ih, show s+1+i = s+(i+1) by omega]
    rfl

def Z (D r a : ℕ) := high D r (Y D a)

theorem Z_step {D a} (hD : 0 < D) (ha : a ≤ top D) (r m : ℕ) :
    Z D r a (m+1) = root D a * Z D r a m + rise D a * Z D r (a+1) m := by
  induction r generalizing m with
  | zero => exact Y_step hD ha m
  | succ r ih =>
    have hm := ih m
    have hnext := ih (m+1)
    unfold Z at *
    simp only [high_next]
    rw [hnext, hm]
    ring

theorem Z_next {D a} (hD : 0 < D) (ha : a ≤ top D) (r m : ℕ) :
    Z D (r+1) a m = direction r *
      ((root D a - root D (top D-r))*Z D r a m + rise D a * Z D r (a+1) m) := by
  change direction r * (Z D r a (m+1) - _ * Z D r a m) = _
  rw [Z_step hD ha]
  ring

end MinJump

end

/-! ## Module Signs -/
section

/-! A second non-cancellation argument. Positivity of successive filtered states
also gives monotonicity of the original ratios without a partial fraction argument. -/
namespace MinJump
variable {D a r : ℕ}

def gap (D : ℕ) : ℚ := (D:ℚ) - top D

lemma gap_pos (hd : 0 < D) : 0 < gap D := by
  unfold gap
  exact sub_pos.mpr (by exact_mod_cast (show top D < D by unfold top; omega))

lemma rise_split (D a : ℕ) :
    rise D a = ((top D:ℚ)-a)*(gap D-a-1/2) := by
  unfold gap rise
  rcases halves D with h|h
  · rw [show (D:ℚ) = 2*(top D:ℚ) by exact_mod_cast h]
    ring
  · rw [show (D:ℚ) = 2*(top D:ℚ)+1 by exact_mod_cast h]
    ring

def slope (r : ℕ) : ℚ := direction r * (1-2*(r:ℚ))

lemma slope_pos (r : ℕ) : 0 < slope r := by
  cases r with
  | zero => norm_num [slope,direction]
  | succ r => simp [slope,direction]; linarith [(Nat.cast_nonneg (α:=ℚ) r)]

def adjacent (D r : ℕ) := ∀ a : ℕ, a+r < top D →
  (2*(a:ℚ)+2*r+1)*((top D:ℚ)-a)*Z D r (a+1) 0 =
    2*(a+1)*((top D:ℚ)-a-r)*Z D r a 0

lemma sign_step (hd : 0 < D) (ha : a+r < top D) (had : adjacent D r) :
    (2*(a:ℚ)+2*r+1)*Z D (r+1) a 0 =
      slope r * (gap D + r)*((top D:ℚ)-a-r)*Z D r a 0 := by
  have ht : r ≤ top D := by omega
  rw [Z_next hd (by omega),rise_split]
  unfold slope root gap
  rw [Nat.cast_sub ht]
  linear_combination direction r * ((D:ℚ)-top D-a-1/2) * had a ha

lemma adjacent_all (hd : 0 < D) (r : ℕ) : adjacent D r := by
  induction r with
  | zero =>
    intro a ha
    change _ * _ * Y D (a+1) 0 = _ * _ * Y D a 0
    push_cast
    linear_combination ((top D:ℚ)-a) * Y_ratio (D:=D) (a:=a) ha
  | succ r ih =>
    intro a ha
    have e := sign_step (a:=a) hd (by omega) ih
    have e' := sign_step (a:=a+1) hd (by omega) ih
    push_cast at e' ⊢
    apply mul_left_cancel₀ (show (2*(a:ℚ)+2*r+1) ≠ 0 by positivity)
    linear_combination
      (2*(a:ℚ)+2*r+1)*((top D:ℚ)-a)*e'
      - 2*((a:ℚ)+1)*((top D:ℚ)-a-r-1)*e
      + slope r*(gap D+r)*((top D:ℚ)-a-r-1)*ih a (by omega)

lemma Z_initial (hd : 0 < D) (ha : a+r ≤ top D) : 0 < Z D r a 0 := by
  induction r with
  | zero => exact Y_start hd ha
  | succ r ih =>
    have e := sign_step (a:=a) hd (by omega) (adjacent_all hd r)
    have ht : (a:ℚ)+r < top D := by exact_mod_cast (show a+r < top D by omega)
    have hx : 0 < (top D:ℚ)-a-r := by linarith
    have hz := ih (by omega)
    have hg := gap_pos hd
    have hs := slope_pos r
    apply pos_of_mul_pos_right _ (show (0:ℚ) ≤ 2*a+2*r+1 by positivity)
    rw [e]
    positivity

lemma Z_vanish (hd : 0 < D) (ha : a ≤ top D) (hr : top D < a+r) (m : ℕ) :
    Z D r a m = 0 := by
  induction r generalizing a with
  | zero => omega
  | succ r ih =>
    rw [Z_next hd ha]
    have h₁ : (root D a - root D (top D-r))*Z D r a m = 0 := by
      rcases lt_or_eq_of_le (show top D ≤ a+r by omega) with h|h
      · rw [ih ha h,mul_zero]
      · rw [show top D-r = a by omega,sub_self,zero_mul]
    rw [h₁]
    rcases ha.eq_or_lt with h|h
    · rw [h,rise_top,zero_mul,add_zero,mul_zero]
    · rw [ih h (by omega),mul_zero,add_zero,mul_zero]

lemma Z_pos (hd : 0 < D) (ha : a+r ≤ top D) (m : ℕ) : 0 < Z D r a m := by
  induction m generalizing a with
  | zero => exact Z_initial hd ha
  | succ m ih =>
    have ht : a ≤ top D := by omega
    rw [Z_step hd ht]
    apply add_pos_of_pos_of_nonneg (mul_pos (root_pos hd ht) (ih ha))
    rcases ht.eq_or_lt with h|h
    · rw [h,rise_top,zero_mul]
    · by_cases h' : a+1+r ≤ top D
      · exact mul_nonneg (rise_pos h).le (ih h').le
      · rw [Z_vanish hd h (by omega),mul_zero]

theorem SumOf.high_nonneg (hd : 0 < D) {f : Seq} (hf : SumOf D f) (r m : ℕ) :
    0 ≤ high D r f m := by
  induction hf with
  | nil => simp [high_zero]
  | state a ha =>
    by_cases h : a+r ≤ top D
    · exact (Z_pos hd h m).le
    · exact (Z_vanish hd ha (show top D < a+r by omega) m).ge
  | plus _ _ h g => rw [high_add]; exact add_nonneg h g

theorem HasFirst.high_pos (hd : 0 < D) {f : Seq} (hf : HasFirst D f)
    (hr : r ≤ top D) (m : ℕ) : 0 < high D r f m := by
  obtain ⟨g,hg,rfl⟩ := hf
  rw [high_add]
  exact add_pos_of_pos_of_nonneg (Z_pos (a:=0) hd (by omega) m) (hg.high_nonneg hd r m)

end MinJump

end

/-! ## Module Isolation -/
section

/-! Lower differences isolate the last term of a finite exponential expansion. -/
namespace MinJump

variable {D a r s i : ℕ}

theorem root_strict {a b : ℕ} (ha : a < b) (hb : a+b+1 < D) :
    root D a < root D b := by
  have h₁ : (a:ℚ) < b := by exact_mod_cast ha
  have h₂ : (a:ℚ)+b+1 < D := by exact_mod_cast hb
  unfold root
  nlinarith only [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]

theorem low_state (hd : 0 < D) (ha : a ≤ top D) (hs : s ≤ a)
    (hi : s+i+r ≤ top D) (m : ℕ) :
    0 ≤ low D s i (Z D r a) m ∧ (s = a → 0 < low D s i (Z D r a) m) := by
  induction i generalizing a s with
  | zero =>
    have hz : 0 ≤ Z D r a m := by
      by_cases h : a+r ≤ top D
      · exact (Z_pos hd h m).le
      · exact (Z_vanish hd ha (by omega : top D < a+r) m).ge
    exact ⟨hz, fun he => Z_pos hd (by omega) m⟩
  | succ i ih =>
    have e : diff (root D s) (Z D r a) =
        (fun n => (root D a-root D s)*Z D r a n) +
        (fun n => rise D a * Z D r (a+1) n) := by
      funext n
      simp only [Pi.add_apply,diff,Z_step hd ha]
      ring
    rw [low,e,low_add,Pi.add_apply,low_scale,low_scale]
    dsimp only
    have h₁ : 0 ≤ (root D a-root D s)*low D (s+1) i (Z D r a) m := by
      rcases hs.eq_or_lt with h|h
      · rw [h,sub_self,zero_mul]
      · exact mul_nonneg (sub_nonneg.mpr (root_mono hs ha)) (ih ha h (by omega)).1
    rcases ha.eq_or_lt with h|h
    · rw [h,rise_top,zero_mul,add_zero]
      rw [h] at h₁
      exact ⟨h₁,fun _ => by omega⟩
    · have h₂ := ih (a:=a+1) (s:=s+1) h (by omega) (by omega)
      exact ⟨add_nonneg h₁ (mul_nonneg (rise_pos h).le h₂.1),
        fun he => add_pos_of_nonneg_of_pos h₁ (mul_pos (rise_pos h) (h₂.2 (by omega)))⟩

theorem HasFirst.isolate (hd : 0 < D) {f : Seq} (hf : HasFirst D f)
    (hi : i+r ≤ top D) (m : ℕ) : 0 < low D 0 i (high D r f) m := by
  have h : ∀ g : Seq, SumOf D g → 0 ≤ low D 0 i (high D r g) m := by
    intro g hg
    induction hg with
    | nil => simp [high_zero,low_zero]
    | state a ha => exact (low_state hd ha (Nat.zero_le a) (by omega) m).1
    | plus _ _ ih ig => rw [high_add,low_add]; exact add_nonneg ih ig
  obtain ⟨g,hg,rfl⟩ := hf
  rw [high_add,low_add]
  exact add_pos_of_pos_of_nonneg ((low_state hd (Nat.zero_le (top D)) le_rfl
    (by omega) m).2 rfl) (h g hg)

theorem SumOf.high_end (hd : 0 < D) {f : Seq} (hf : SumOf D f) :
    high D (top D+1) f = 0 := by
  induction hf with
  | nil => exact high_zero _ _
  | state a ha => exact funext fun m => Z_vanish hd ha (by omega) m
  | plus _ _ h g => rw [high_add,h,g,zero_add]

def powers (D i : ℕ) (c : Seq) : Seq :=
  fun m => ∑ j ∈ Finset.range i, c j * root D j ^ m

theorem powers_diff (D i : ℕ) (c : Seq) (x : ℚ) :
    diff x (powers D i c) = powers D i (fun j => c j * (root D j-x)) := by
  funext m
  simp only [diff,powers,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

theorem low_clear (D i : ℕ) (c : Seq) : low D 0 i (powers D i c) = 0 := by
  induction i generalizing c with
  | zero => funext m; simp [low,powers]
  | succ i ih =>
    rw [low_last,zero_add,← low_diff,powers_diff]
    have e : powers D (i+1) (fun j => c j*(root D j-root D i)) =
        powers D i (fun j => c j*(root D j-root D i)) := by
      funext m
      simp [powers,Finset.sum_range_succ]
    rw [e,ih]

theorem low_geometric (D i : ℕ) (x : ℚ) (hx : ∀ j < i, root D j < x) :
    0 < low D 0 i (fun m => x^m) 0 := by
  induction i with
  | zero => simp [low]
  | succ i ih =>
    rw [low_last,zero_add,← low_diff,show diff (root D i) (fun m => x^m) =
      (fun m => (x-root D i)*x^m) by funext m; simp only [diff,pow_succ]; ring,low_scale]
    exact mul_pos (sub_pos.mpr (hx i (by omega))) (ih (fun j h => hx j (by omega)))

lemma homogeneous (x : ℚ) (f : Seq) (h : diff x f = 0) (m : ℕ) : f m = f 0*x^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,← mul_assoc,← ih,mul_comm]
    exact sub_eq_zero.mp (congrFun h m)

end MinJump

end

/-! ## Module Modes -/
section

/-! Solve the successive first-order equations with controlled signs. -/
namespace MinJump
variable {D i r : ℕ}

def PositiveSum (D i : ℕ) (f : Seq) : Prop :=
  ∃ c : Seq, (∀ j < i, 0 < c j) ∧ f = powers D i c

lemma powers_congr {c d : Seq} (h : ∀ j < i, c j = d j) :
    powers D i c = powers D i d := by
  funext m
  exact Finset.sum_congr rfl (fun j hj => congrArg (· * root D j ^ m)
    (h j (Finset.mem_range.mp hj)))

lemma powers_extend (D i : ℕ) (c : Seq) (b : ℚ) :
    powers D (i+1) (fun j => if j=i then b else c j) =
      powers D i c + fun m => b * root D i ^ m := by
  have e : powers D i (fun j => if j=i then b else c j) = powers D i c :=
    powers_congr (fun j hj => if_neg hj.ne)
  rw [← e]
  funext m
  simp [powers,Finset.sum_range_succ]

theorem lift_positive {f : Seq}
    (hs : ∀ j < i, root D j < root D i)
    (hp : 0 < low D 0 i f 0)
    (h : PositiveSum D i (fun m => root D i * f m - f (m+1))) :
    PositiveSum D (i+1) f := by
  obtain ⟨c,hc,e⟩ := h
  let u := fun j => c j / (root D i-root D j)
  have hu : ∀ j < i, 0 < u j :=
    fun j hj => div_pos (hc j hj) (sub_pos.mpr (hs j hj))
  have hu' : diff (root D i) (powers D i u) = fun m => -(powers D i c m) := by
    rw [powers_diff]
    funext m
    simp only [powers,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hn := (sub_pos.mpr (hs j (Finset.mem_range.mp hj))).ne'
    unfold u
    rw [← neg_sub (root D i) (root D j),mul_neg,div_mul_cancel₀ _ hn,neg_mul]
  let g : Seq := fun m => f m - powers D i u m
  have hg : diff (root D i) g = 0 := by
    funext m
    have h₁ := congrFun hu' m
    have h₂ := congrFun e m
    simp only [g,diff,Pi.zero_apply] at h₁ h₂ ⊢
    linarith
  have hf : f = powers D i u + fun m => g 0 * root D i ^ m := by
    funext m
    rw [Pi.add_apply]
    exact (show f m = powers D i u m + g m by dsimp [g]; ring).trans
      (congrArg (powers D i u m + ·) (homogeneous _ _ hg m))
  have h0 : 0 < g 0 := by
    rw [hf,low_add,low_clear,zero_add,low_scale] at hp
    exact pos_of_mul_pos_left hp (low_geometric _ _ _ hs).le
  refine ⟨fun j => if j=i then g 0 else u j,?_,hf.trans (powers_extend _ _ _ _).symm⟩
  intro j hj
  dsimp only
  split
  · exact h0
  · exact hu _ (by omega)

theorem high_powers (hd : 0 < D) {f : Seq} (hf : HasFirst D f)
    (hr : 1 ≤ r) (hi : i+r = top D) : PositiveSum D (i+1) (high D r f) := by
  induction i generalizing r with
  | zero =>
    apply lift_positive (fun j h => by omega) (hf.isolate hd hi.le 0)
    have e : high D (r+1) f = 0 := by
      rw [show r=top D by omega]
      exact hf.weak.high_end hd
    refine ⟨0,fun j hj => by omega,?_⟩
    funext m
    have h := congrFun e m
    rw [high_next, show direction r = -1 by simp [direction,show r ≠ 0 by omega],
      show top D - r = 0 by omega, Pi.zero_apply] at h
    simp only [powers,Finset.range_zero,Finset.sum_empty]
    linarith
  | succ i ih =>
    have strict (j : ℕ) (hj : j < i+1) : root D j < root D (i+1) :=
      root_strict hj (by unfold top at hi; omega)
    apply lift_positive strict (hf.isolate hd hi.le 0)
    have eq : (fun m => root D (i+1)*high D r f m - high D r f (m+1)) = high D (r+1) f := by
      funext m
      rw [high_next,show direction r = -1 by simp [direction,show r ≠ 0 by omega],
        show top D-r=i+1 by omega]
      ring
    rw [eq]
    exact ih (by omega) (by omega)

theorem increment_expansion (hd : 2 ≤ D) {f : Seq} (hf : HasFirst D f) :
    PositiveSum D (top D) (diff (root D (top D)) f) := by
  have ht : 1 ≤ top D := by unfold top; omega
  have h := high_powers (i:=top D-1) (r:=1) (by omega) hf le_rfl (by omega)
  rw [Nat.sub_add_cancel ht] at h
  have e : high D 1 f = diff (root D (top D)) f := by
    funext m
    rw [high_next]
    simp [direction,high,diff]
  rw [← e]
  exact h
end MinJump

end

/-! ## Module Ratios -/
section

/-! The normalized count is strictly increasing and concave. -/
namespace MinJump

def peak (D : ℕ) := root D (top D)
def Curve (M : ℚ) (f : Seq) : Prop :=
  ∀ m, 0 < f m ∧ 0 < diff M f m ∧ diff M f (m+1) ≤ M * diff M f m

theorem HasFirst.curve {D : ℕ} (hd : 2 ≤ D) {f : Seq} (hf : HasFirst D f) :
    Curve (peak D) f := by
  have hd' : 0 < D := by omega
  have ht : 1 ≤ top D := by unfold top; omega
  have eq : high D 1 f = diff (peak D) f := by
    funext m
    rw [high_next]
    simp [direction,high,diff,peak]
  have pos (m) : 0 < diff (peak D) f m := eq ▸ hf.high_pos hd' ht m
  intro m
  refine ⟨hf.high_pos hd' (Nat.zero_le _) m,pos m,?_⟩
  have e := hf.weak.high_nonneg hd' 2 m
  rw [high_next, eq, show direction 1 = -1 by norm_num [direction]] at e
  have h := mul_le_mul_of_nonneg_right
    (root_mono (D:=D) (Nat.sub_le (top D) 1) le_rfl) (pos m).le
  unfold peak at *
  linarith

theorem Curve.cancel {M c : ℚ} {f : Seq} (hc : 0 < c)
    (hf : Curve M (fun m => c * f m)) : Curve M f := by
  intro m
  obtain ⟨hp,hd,he⟩ := hf m
  rw [diff_scale] at hd he
  rw [mul_left_comm M c] at he
  exact ⟨pos_of_mul_pos_right hp hc.le,pos_of_mul_pos_right hd hc.le,
    (mul_le_mul_iff_right₀ hc).mp he⟩

theorem Curve.ratios {M : ℚ} {f : Seq} (hf : Curve M f) (m : ℕ) :
    M < f (m+1) / f m ∧ f (m+2) / f (m+1) < f (m+1) / f m := by
  obtain ⟨h0,h1,h2⟩ := hf m
  have h3 := (hf (m+1)).1
  rw [lt_div_iff₀ h0, div_lt_div_iff₀ h3 h0]
  unfold diff at h1 h2
  refine ⟨sub_pos.mp h1,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_right h2 h0.le, mul_pos h1 h1]

theorem Curve.bound {M : ℚ} {f : Seq} (hm : 0 < M) (hf : Curve M f) (m : ℕ) :
    ((m:ℚ)+1)*diff M f (m+1) ≤ M * f (m+1) := by
  suffices ∀ i : ℕ, (i:ℚ)*diff M f i ≤ M*f i by
    simpa using this (m+1)
  intro i
  induction i with
  | zero => simpa using (mul_pos hm (hf 0).1).le
  | succ i ih =>
    rw [Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_left (hf i).2.2
      (show (0:ℚ) ≤ i+1 by positivity)
    unfold diff at *
    nlinarith only [h,mul_le_mul_of_nonneg_left ih hm.le]

theorem Curve.limit_bound {M : ℚ} {f : Seq} (hm : 0 < M) (hf : Curve M f) (m : ℕ) :
    f (m+2) / f (m+1) - M ≤ M / ((m:ℚ)+1) := by
  rw [div_sub' (hf (m+1)).1.ne',div_le_div_iff₀ (hf (m+1)).1 (by positivity)]
  have h := hf.bound hm m
  unfold diff at h
  linarith

theorem peak_formula (k : ℕ) (hk : 2 ≤ k) :
    peak (k-1) = ((k^2/4 : ℕ) : ℚ) := by
  let a := top (k-1)
  have hp : peak (k-1) = (a+1:ℚ)*((k:ℚ)-1-a) := by
    unfold peak root
    rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [hp]
  have e : k = 2*a+1 ∨ k = 2*a+2 := by unfold a top; omega
  rcases e with h|h
  · rw [h,show (2*a+1)^2/4 = a*(a+1) from
      Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)]
    push_cast
    ring
  · rw [h, show (2*a+2)^2/4 = (a+1)^2 from
      Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)]
    push_cast
    ring

end MinJump

namespace Separated
open MinJump

theorem open_curve (k : ℕ) (hk : 3 ≤ k) :
    Curve ((k^2/4 : ℕ) : ℚ) (tailCount Separated.count k) := by
  obtain ⟨d,rfl⟩ : ∃ d, k = d+2 := ⟨k-2,by omega⟩
  rw [← peak_formula _ (by omega),show d+2-1=d+1 by omega]
  apply Curve.cancel (show (0:ℚ) < 2^(3*d) by positivity)
  rw [show (fun m => (2:ℚ)^(3*d) * tailCount Separated.count (d+2) m) = total d by
    funext m
    change 2^(3*d) * (Separated.count (d+2) (d+2-3+m) : ℚ) = _
    rw [count_eq]
    exact (total_count (by omega)).symm]
  exact (total_first d).curve (by omega)

theorem circle_curve (k : ℕ) (hk : 4 ≤ k) :
    Curve (((k-1)^2/4 : ℕ) : ℚ) (tailCount circle k) := by
  obtain ⟨d,rfl⟩ : ∃ d, k = d+2 := ⟨k-2,by omega⟩
  rw [← peak_formula _ (by omega),show d+2-1-1=d by omega]
  apply Curve.cancel (show (0:ℚ) < 2^(3*d) by positivity)
  rw [show (fun m => (2:ℚ)^(3*d) * tailCount circle (d+2) m) = unmarked d by
    funext m
    change 2^(3*d) * (circle (d+2) (d+2-3+m) : ℚ) = _
    exact (unmarked_eq (by omega) (by omega)).symm]
  exact (unmarked_first d (by omega)).curve (by omega)

def ratio (k m : ℕ) : ℚ := tailCount Separated.count k (m+1) / tailCount Separated.count k m

theorem ratios (k : ℕ) (hk : 3 ≤ k) (m : ℕ) :
    ((k^2/4 : ℕ) : ℚ) < ratio k m ∧ ratio k (m+1) < ratio k m ∧
    ratio k (m+1) - ((k^2/4 : ℕ) : ℚ) ≤ ((k^2/4 : ℕ) : ℚ) / ((m:ℚ)+1) := by
  have h := open_curve k hk
  have hp : 0 < ((k^2/4 : ℕ) : ℚ) := by
    rw [← peak_formula k (by omega)]
    exact root_pos (by omega) le_rfl
  exact ⟨(h.ratios m).1,(h.ratios m).2,h.limit_bound hp m⟩

end Separated

end

/-! ## Module Spectrum -/
section

/-! Every lower exponential occurs with a negative coefficient. The leading
polynomial has degree one precisely when the two highest roots agree. -/
namespace MinJump
variable {D : ℕ} {f : Seq}

def lowerCount (D : ℕ) := (D-1)/2

def Spectrum (D : ℕ) (f : Seq) : Prop :=
  ∃ A B : ℚ, ∃ c : Seq, 0 < A ∧ (if D%2 = 0 then 0 < B else B = 0) ∧
    (∀ j < lowerCount D, 0 < c j) ∧
    ∀ m : ℕ, f m = (A+B*m)*peak D^m -
      ∑ j ∈ Finset.range (lowerCount D), c j * root D j ^ m

lemma increment_split (hd : 0 < D) (hf : HasFirst D f) :
    ∃ b : ℚ, ∃ c : Seq, (if D%2 = 0 then 0 < b else b = 0) ∧
      (∀ j < lowerCount D, 0 < c j) ∧
      ∀ m, diff (peak D) f m = powers D (lowerCount D) c m + b*peak D^m := by
  have h : PositiveSum D (top D) (diff (peak D) f) := by
    by_cases ht : 2 ≤ D
    · exact increment_expansion ht hf
    · have ht' : top D = 0 := by unfold top; omega
      have e := hf.weak.high_end hd
      rw [ht'] at e
      refine ⟨0,fun j hj => by omega,?_⟩
      funext m
      have hm := congrFun e m
      rw [high_next] at hm
      simp [high,direction,ht'] at hm
      simpa [diff,peak,ht',powers] using hm
  obtain ⟨c,hc,e⟩ := h
  by_cases he : D%2 = 0
  · have hl : lowerCount D + 1 = top D := by unfold lowerCount top; omega
    have eq : root D (lowerCount D) = peak D := by
      unfold peak root
      have hD : (D:ℚ) = 2*(lowerCount D:ℚ)+2 := by
        exact_mod_cast (show D = 2*lowerCount D+2 by unfold lowerCount; omega)
      rw [← hl,hD]
      push_cast
      ring
    refine ⟨c (lowerCount D),c,by rw [if_pos he]; exact hc _ hl.le,
      fun j hj => hc _ (by omega),?_⟩
    intro m
    rw [e,← hl]
    simp only [powers,Finset.sum_range_succ,eq]
  · have hl : lowerCount D = top D := by unfold lowerCount top; omega
    refine ⟨0,c,by simp [he],by rwa [hl],?_⟩
    intro m
    rw [e,hl,zero_mul,add_zero]

theorem HasFirst.spectrum (hd : 0 < D) (hf : HasFirst D f) : Spectrum D f := by
  obtain ⟨b,c,hb,hc,h⟩ := increment_split hd hf
  have hp : 0 < peak D := root_pos hd le_rfl
  have hs (j) (hj : j < lowerCount D) : root D j < peak D :=
    root_strict (by unfold lowerCount at hj; unfold top; omega)
      (by unfold lowerCount at hj; unfold top; omega)
  let u : Seq := fun j => c j/(peak D-root D j)
  have hu : ∀ j < lowerCount D, 0 < u j :=
    fun j hj => div_pos (hc j hj) (sub_pos.mpr (hs j hj))
  have eu : diff (peak D) (powers D (lowerCount D) u) =
      fun m => -(powers D (lowerCount D) c m) := by
    rw [powers_diff]
    funext m
    simp only [powers,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hn := (sub_pos.mpr (hs j (Finset.mem_range.mp hj))).ne'
    unfold u
    rw [← neg_sub (peak D) (root D j),mul_neg,div_mul_cancel₀ _ hn,neg_mul]
  let g := powers D (lowerCount D) u
  have hg : 0 ≤ g 0 := by
    exact Finset.sum_nonneg fun j hj =>
      mul_nonneg (hu j (Finset.mem_range.mp hj)).le (by simp)
  have hf0 : 0 < f 0 := hf.high_pos hd (Nat.zero_le _) 0
  refine ⟨f 0+g 0,b/peak D,u,add_pos_of_pos_of_nonneg hf0 hg,?_,hu,?_⟩
  · by_cases he : D%2 = 0
    · rw [if_pos he] at hb ⊢
      exact div_pos hb hp
    · rw [if_neg he] at hb ⊢
      simp [hb]
  intro m
  change f m = _ - g m
  induction m with
  | zero => simp
  | succ m ih =>
    have he := h m
    have ee := congrFun eu m
    change g (m+1) - peak D*g m = -powers D (lowerCount D) c m at ee
    unfold diff at he
    rw [pow_succ,Nat.cast_succ]
    have hb' := div_mul_cancel₀ b hp.ne'
    linear_combination he + ee + peak D * ih - peak D^m * hb'

theorem Spectrum.cancel {z : ℚ} (hz : 0 < z) (h : Spectrum D (fun m => z*f m)) :
    Spectrum D f := by
  obtain ⟨A,B,c,ha,hb,hc,e⟩ := h
  refine ⟨A/z,B/z,fun j => c j/z,div_pos ha hz,?_,fun j hj => div_pos (hc j hj) hz,?_⟩
  · by_cases he : D%2 = 0
    · rw [if_pos he] at hb ⊢
      exact div_pos hb hz
    · rw [if_neg he] at hb ⊢
      simp [hb]
  intro m
  apply mul_left_cancel₀ hz.ne'
  dsimp only at e ⊢
  rw [e,mul_sub,Finset.mul_sum]
  congr 1
  · field_simp
  · apply Finset.sum_congr rfl
    intro j _
    field_simp

end MinJump

namespace Separated
open MinJump

theorem open_spectrum (k : ℕ) (hk : 2 ≤ k) :
    Spectrum (k-1) (tailCount Separated.count k) := by
  obtain ⟨d,rfl⟩ : ∃ d, k = d+2 := ⟨k-2,by omega⟩
  rw [show d+2-1=d+1 by omega]
  apply Spectrum.cancel (show (0:ℚ) < 2^(3*d) by positivity)
  have h : (fun m => (2:ℚ)^(3*d) * tailCount Separated.count (d+2) m) = total d := by
    funext m
    change 2^(3*d) * (Separated.count (d+2) (d+2-3+m) : ℚ) = _
    rw [count_eq]
    by_cases hd : d=0
    · subst d
      have e : total 0 (m+1) = total 0 m := by
        have hz := (total_first 0).weak.high_end (by decide)
        have h' := congrFun hz m
        change high 1 (0+1) (total 0) m = 0 at h'
        rw [high_next] at h'
        simpa [high,direction,root,top,sub_eq_zero] using h'
      rw [← e]
      exact (total_count (by omega)).symm
    · exact (total_count (by omega)).symm
  rw [h]
  exact (total_first d).spectrum (by omega)

theorem circle_spectrum (k : ℕ) (hk : 3 ≤ k) :
    Spectrum (k-2) (tailCount circle k) := by
  obtain ⟨d,rfl⟩ : ∃ d, k = d+2 := ⟨k-2,by omega⟩
  rw [Nat.add_sub_cancel]
  apply Spectrum.cancel (show (0:ℚ) < 2^(3*d) by positivity)
  rw [show (fun m => (2:ℚ)^(3*d) * tailCount circle (d+2) m) = unmarked d by
    funext m
    change 2^(3*d) * (circle (d+2) (d+2-3+m) : ℚ) = _
    exact (unmarked_eq (by omega) (by omega)).symm]
  exact (unmarked_first d (by omega)).spectrum (by omega)

end Separated

end

/-! ## Module Consequences -/
section

/-! Exact order and a quantified limit. -/
namespace Separated
open Polynomial

theorem monic_Pk (k : ℕ) : (Pk k).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem degree_Pk (k : ℕ) : (Pk k).natDegree = (k+1)/2 := by
  unfold Pk
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C]
  simp

theorem exact_order (k : ℕ) (hk : 2 ≤ k) (P : ℚ[X]) (N : ℕ) (hne : P ≠ 0)
    (h : ∀ m, N ≤ m → aeval E P (tailCount count k) m = 0) :
    (k+1)/2 ≤ P.natDegree := by
  rw [← degree_Pk]
  exact natDegree_le_of_dvd ((open_minimal k hk P N).mp h) hne

theorem ratio_limit (k : ℕ) (hk : 3 ≤ k) (ε : ℚ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, |ratio k m - ((k^2/4 : ℕ) : ℚ)| < ε := by
  let M := ((k^2/4 : ℕ) : ℚ)
  obtain ⟨n,hn⟩ := exists_nat_gt (M/ε)
  refine ⟨n+1,?_⟩
  rintro (_|m) hm
  · omega
  rw [abs_of_pos (sub_pos.mpr (ratios _ hk _).1)]
  apply lt_of_le_of_lt (ratios k hk m).2.2
  have h : M/ε < (m:ℚ)+1 :=
    hn.trans_le (by exact_mod_cast (show n ≤ m+1 by omega))
  rw [div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ he).mp h

theorem no_short_jumps (k n : ℕ) : shortCount k n 0 = count k n := by
  classical
  unfold shortCount count
  congr 1
  apply Finset.ext
  intro f
  simp only [Finset.mem_filter,Finset.card_eq_zero]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h a b hab
    by_contra! hj
    have ha : a ∈ (Finset.univ.filter fun a => ∃ b, b.val = a.val+1 ∧
        jump (f a) (f b) ≤ n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hab,hj⟩
    rw [h] at ha
    exact Finset.notMem_empty a ha
  · intro h
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨_,b,hb,hj⟩ := Finset.mem_filter.mp ha
    exact (h a b hb).not_ge hj

end Separated

end

/-! ## Module ManyMarkers -/
section

/-! Allow any number of labelled markers with edge weight two between markers.
A repeated entry in the list still represents a distinct occurrence. -/
namespace MinJump
open List Out Vertex
noncomputable section

def withPins (d t : ℕ) (s : Frame) : Seq := fun m =>
  tour graph (replicate t (single pin) ++
    (fixed s ++ input d m)) / 4^m

def assign (s : Frame) (x y : Bool) : Frame := (flag x, flag y) :: s

theorem pins_zero (d : ℕ) (s : Frame) :
    withPins d 0 s = tally (range d) (pairs (range d) ++ s) := by
  funext m
  simp only [withPins,tally,replicate_zero,nil_append,input,fixed,map_append,← append_assoc]
  exact congrArg (· / (4:ℚ)^m) (tour_perm graph_sym ((perm_append_comm.append_right _).append_right _))

theorem pins_next (d t : ℕ) (s : Frame) :
    withPins d (t+1) s =
      (withPins d t (assign s false true) + withPins d t (assign s true true)) +
      (withPins d t (assign s true false) + withPins d t (assign s false false)) := by
  funext m
  let u := replicate t (single pin) ++ (fixed s ++ input d m)
  have h (a b : Bool) : withPins d t (assign s a b) m =
      path graph (mark a) (mark b) u / 4^m := by
    simp only [withPins,assign,fixed,map_cons,cons_append]
    rw [tour_perm graph_sym perm_middle]
    rfl
  simp only [Pi.add_apply,h]
  rw [show withPins d (t+1) s m = path graph pin pin u / 4^m by
    simp only [withPins,replicate_succ,cons_append]; rfl]
  rw [split_pin,path_sym graph_sym (mark true) pin,path_sym graph_sym (mark false) pin,
    split_pin (mark true),split_pin (mark false),
    add_comm (path graph (mark true) (mark true) _), add_div,add_div,add_div]

theorem pins_expand (d t D : ℕ) (hd : 1 ≤ D) (s : Frame) (h : d+t+s.length = D) :
    SumOf D (withPins d t s) ∧ (Mixed (s.map (liftBlock side)) → HasFirst D (withPins d t s)) := by
  induction t generalizing s with
  | zero =>
    rw [pins_zero]
    exact ⟨tally_sum hd _ _ (by simp; omega),tally_first hd _ _ (by simp; omega)⟩
  | succ t ih =>
    have each (a b : Bool) := ih (assign s a b) (by simp [assign]; omega)
    have rest := ((each true false).1).plus (each false false).1
    rw [pins_next]
    refine ⟨((each false true).1.plus (each true true).1).plus rest,fun hm => ?_⟩
    have hmix : Mixed ((assign s false true).map (liftBlock side)) := by
      simp only [assign,map_cons,Mixed,mem_cons]
      rintro p (rfl|hp)
      · decide
      · exact hm p hp
    exact (((each false true).2 hmix).plus (each true true).1).plus rest

def markedCount (d t : ℕ) : Seq :=
  let c : ℚ := if t = 0 then 1 else 2^(t-1) * (t-1).factorial
  fun m => withPins d t [] m / (2^(3*d)*c)

theorem marked_vector (d t : ℕ) (hd : 1 ≤ d+t) :
    ∃ u : Separated.V, Separated.Fits (d+t) u ∧ 0 < u 0 ∧ (∀ j, 0 ≤ u j) ∧
    markedCount d t = Separated.output (d+t) (Separated.closing (d+t)) u := by
  have h := (pins_expand d t (d+t) hd [] (by simp)).2 (by simp [Mixed])
  obtain ⟨u,hu,hp,hn,e⟩ := h.vector hd
  let c : ℚ := if t = 0 then 1 else 2^(t-1) * (t-1).factorial
  have hc : 0 < c := by
    unfold c
    split
    · norm_num
    · exact mul_pos (by positivity) (by exact_mod_cast Nat.factorial_pos (t-1))
  let z := (2^(3*d)*c)⁻¹
  have hz : 0 < z := by unfold z; positivity
  refine ⟨z • u,fun j hj => by simp [hu j hj],mul_pos hz hp,
    fun j => mul_nonneg hz.le (hn j),?_⟩
  rw [map_smul,← e]
  funext m
  exact div_eq_inv_mul _ _

theorem marked_minimal {K : Type*} [Field K] [Algebra ℚ K] (d t : ℕ) (hd : 1 ≤ d+t)
    (P : Polynomial K) (N : ℕ) :
    (∀ m, N ≤ m → Separated.applyRec P (markedCount d t) m = 0) ↔
      (Separated.R (d+t)).map (algebraMap ℚ K) ∣ P := by
  obtain ⟨u,hu,hp,hn,e⟩ := marked_vector d t hd
  rw [e]
  exact Separated.field_minimal hd (Separated.closing_good _) hu hp hn P N

end
end MinJump

end

open Polynomial Separated

theorem solution (k : ℕ) (hk : 2 ≤ k) (P : ℚ[X]) (N : ℕ) :
    (∀ m, N ≤ m → aeval E P (tailCount count k) m = 0) ↔ Pk k ∣ P := Separated.open_minimal k hk P N
