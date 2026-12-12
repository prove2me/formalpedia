-- Prove2me | solution 1 for PolyTimeFactorization.trial_division_computable
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T13:40:39.103302+00:00
-- url     : https://prove2.me/submissions/d62a1477-e2f2-4958-9ff3-48ef21f246bc

import Mathlib

set_option autoImplicit false

open Computability Turing

namespace TrialDivTM

private inductive K | I | O | B | N | T | D | E | Q
  deriving DecidableEq

private instance : Fintype K :=
  Fintype.ofList [.I, .O, .B, .N, .T, .D, .E, .Q] (by intro x; cases x <;> simp)

@[reducible] private def Γ : K → Type
  | .I => Bool
  | .O => Bool ⊕ Bool
  | .B => Bool
  | .N => Unit
  | .T => Unit
  | .D => Unit
  | .E => Unit
  | .Q => Unit

private inductive RC | div | found | nf
  deriving DecidableEq

private instance : Fintype RC := Fintype.ofList [.div, .found, .nf] (by intro x; cases x <;> simp)

private inductive L
  | rev | horner | dbl1 (b : Bool) | dbl2 (b : Bool) | div | refill (c : RC) | check
  | clrT | clrQ | restore | conv (s : Bool) | half (s : Bool) | back (s : Bool) | emit (s : Bool)
  | mvD
  deriving DecidableEq

private instance : Fintype L :=
  Fintype.ofList ([.rev, .horner, .div, .check, .clrT, .clrQ, .restore, .mvD,
      .refill .div, .refill .found, .refill .nf] ++
    ([true, false].flatMap fun b => [.dbl1 b, .dbl2 b, .conv b, .half b, .back b, .emit b]))
    (by intro x; cases x <;> simp <;> rename_i c <;> cases c <;> simp)

private abbrev St := TM2.Stmt Γ L (Option Bool)

open TM2.Stmt

private def go (l : L) : St := load (fun _ => none) (goto fun _ => l)

/-- pop result of a unary stack, recorded as `some true` / `none` -/
private def pu {α : Type} : Option Bool → Option α → Option Bool := fun _ o => o.map fun _ => true

private def isS : Option Bool → Bool := fun v => v.isSome

private def prog : L → St
  | .rev => pop .I (fun _ o => o) (branch isS (push .B (fun v => v.getD false) (go .rev)) (go .horner))
  | .horner => pop .B (fun _ o => o)
      (branch isS (branch (fun v => v.getD false) (go (.dbl1 true)) (go (.dbl1 false)))
        (push .D (fun _ => ()) (push .D (fun _ => ()) (go .div))))
  | .dbl1 b => pop .N pu (branch isS (push .T (fun _ => ()) (push .T (fun _ => ()) (go (.dbl1 b))))
      (go (.dbl2 b)))
  | .dbl2 b => pop .T pu (branch isS (push .N (fun _ => ()) (go (.dbl2 b)))
      (if b then push .N (fun _ => ()) (go .horner) else go .horner))
  | .div => pop .N pu (branch isS
      (push .T (fun _ => ()) (pop .D pu (push .E (fun _ => ()) (peek .D pu
        (branch isS (go .div) (push .Q (fun _ => ()) (go (.refill .div))))))))
      (go .check))
  | .refill c => pop .E pu (branch isS (push .D (fun _ => ()) (go (.refill c)))
      (match c with
        | .div => go .div
        | .found => go .clrT
        | .nf => push .D (fun _ => ()) (go .restore)))
  | .check => peek .E pu (branch isS
      (peek .Q pu (branch isS (go .clrQ) (go (.refill .found))))
      (go (.refill .found)))
  | .clrT => pop .T pu (branch isS (go .clrT) (go (.conv false)))
  | .clrQ => pop .Q pu (branch isS (go .clrQ) (go (.refill .nf)))
  | .restore => pop .T pu (branch isS (push .N (fun _ => ()) (go .restore)) (go .div))
  | .conv s => peek .Q pu (branch isS (go (.half s)) (go (.emit s)))
  | .half s => pop .Q pu (branch isS
      (pop .Q pu (branch isS (push .E (fun _ => ()) (go (.half s)))
        (push .B (fun _ => true) (go (.back s)))))
      (push .B (fun _ => false) (go (.back s))))
  | .back s => pop .E pu (branch isS (push .Q (fun _ => ()) (go (.back s))) (go (.conv s)))
  | .emit s => pop .B (fun _ o => o) (branch isS
      (push .O (fun v => if s then Sum.inl (v.getD false) else Sum.inr (v.getD false)) (go (.emit s)))
      (if s then load (fun _ => none) halt else go .mvD))
  | .mvD => pop .D pu (branch isS (push .Q (fun _ => ()) (go .mvD)) (go (.conv true)))

private instance : Fintype (Γ K.I) := inferInstanceAs (Fintype Bool)

private def tm : FinTM2 where
  K := K
  k₀ := .I
  k₁ := .O
  Γ := Γ
  Λ := L
  main := .rev
  σ := Option Bool
  initialState := none
  m := prog

private def stk (i b : List Bool) (o : List (Bool ⊕ Bool)) (n t d e q : ℕ) : ∀ k, List (Γ k)
  | .I => i
  | .O => o
  | .B => b
  | .N => List.replicate n ()
  | .T => List.replicate t ()
  | .D => List.replicate d ()
  | .E => List.replicate e ()
  | .Q => List.replicate q ()

section stkl
variable (i b : List Bool) (o : List (Bool ⊕ Bool)) (n t d e q : ℕ)
@[simp] private theorem sI : stk i b o n t d e q K.I = i := rfl
@[simp] private theorem sO : stk i b o n t d e q K.O = o := rfl
@[simp] private theorem sB : stk i b o n t d e q K.B = b := rfl
@[simp] private theorem sN : stk i b o n t d e q K.N = List.replicate n () := rfl
@[simp] private theorem sT : stk i b o n t d e q K.T = List.replicate t () := rfl
@[simp] private theorem sD : stk i b o n t d e q K.D = List.replicate d () := rfl
@[simp] private theorem sE : stk i b o n t d e q K.E = List.replicate e () := rfl
@[simp] private theorem sQ : stk i b o n t d e q K.Q = List.replicate q () := rfl
end stkl

private abbrev Cfg := TM2.Cfg Γ L (Option Bool)

private def C (l : Option L) (i b : List Bool) (o : List (Bool ⊕ Bool)) (n t d e q : ℕ) : Cfg :=
  ⟨l, none, stk i b o n t d e q⟩

private def Rch (a b : Cfg) : Prop := Nonempty (StateTransition.EvalsTo (TM2.step prog) a (some b))

private theorem Rch.refl (a : Cfg) : Rch a a := ⟨StateTransition.EvalsTo.refl _ a⟩

private theorem Rch.trans {a b c : Cfg} (h₁ : Rch a b) (h₂ : Rch b c) : Rch a c :=
  ⟨StateTransition.EvalsTo.trans _ a b (some c) h₁.some h₂.some⟩

private theorem Rch.single {a b : Cfg} (h : TM2.step prog a = some b) : Rch a b :=
  ⟨⟨1, by simp [flip, h]⟩⟩

private theorem Rch.head {a b c : Cfg} (h : TM2.step prog a = some b) (h₂ : Rch b c) : Rch a c :=
  (Rch.single h).trans h₂

private theorem lu (l : List Unit) : l = List.replicate l.length () :=
  List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩

section upd
variable (i b : List Bool) (o : List (Bool ⊕ Bool)) (n t d e q : ℕ)

@[simp] private theorem uI (l : List (Γ K.I)) : Function.update (stk i b o n t d e q) K.I l =
    stk l b o n t d e q := by
  funext k; cases k <;> simp [Function.update, stk] <;> rfl
@[simp] private theorem uB (l : List (Γ K.B)) : Function.update (stk i b o n t d e q) K.B l =
    stk i l o n t d e q := by
  funext k; cases k <;> simp [Function.update, stk] <;> rfl
@[simp] private theorem uO (l : List (Γ K.O)) : Function.update (stk i b o n t d e q) K.O l =
    stk i b l n t d e q := by
  funext k; cases k <;> simp [Function.update, stk] <;> rfl
@[simp] private theorem uN (l : List (Γ K.N)) : Function.update (stk i b o n t d e q) K.N l =
    stk i b o l.length t d e q := by
  funext k; cases k <;> simp [Function.update, stk] <;> first | rfl | exact lu l
@[simp] private theorem uT (l : List (Γ K.T)) : Function.update (stk i b o n t d e q) K.T l =
    stk i b o n l.length d e q := by
  funext k; cases k <;> simp [Function.update, stk] <;> first | rfl | exact lu l
@[simp] private theorem uD (l : List (Γ K.D)) : Function.update (stk i b o n t d e q) K.D l =
    stk i b o n t l.length e q := by
  funext k; cases k <;> simp [Function.update, stk] <;> first | rfl | exact lu l
@[simp] private theorem uE (l : List (Γ K.E)) : Function.update (stk i b o n t d e q) K.E l =
    stk i b o n t d l.length q := by
  funext k; cases k <;> simp [Function.update, stk] <;> first | rfl | exact lu l
@[simp] private theorem uQ (l : List (Γ K.Q)) : Function.update (stk i b o n t d e q) K.Q l =
    stk i b o n t d e l.length := by
  funext k; cases k <;> simp [Function.update, stk] <;> first | rfl | exact lu l

end upd


private theorem Rch.of_eq {a b b' : Cfg} (h : Rch a b) (e : b = b') : Rch a b' := e ▸ h

private theorem Rch.of_eq_left {a a' b : Cfg} (e : a = a') (h : Rch a' b) : Rch a b := e ▸ h


/-! ### Phase 1: reverse the input onto `B` -/

private theorem rev_loop (o : List (Bool ⊕ Bool)) (n t d e q : ℕ) :
    ∀ (l b : List Bool), Rch (C (some .rev) l b o n t d e q)
      (C (some .horner) [] (l.reverse ++ b) o n t d e q)
  | [], b => Rch.single (by simp [C, prog, go, pu, isS, List.replicate_succ])
  | x :: l, b => Rch.head (b := C (some .rev) l (x :: b) o n t d e q) (by simp [C, prog, go, pu, isS, List.replicate_succ])
      ((rev_loop o n t d e q l (x :: b)).of_eq (by simp))

/-! ### Phase 2: Horner evaluation into unary `N` -/

private theorem dbl1_loop (c : Bool) (i b : List Bool) (o : List (Bool ⊕ Bool)) (d e q : ℕ) :
    ∀ n t, Rch (C (some (.dbl1 c)) i b o n t d e q) (C (some (.dbl2 c)) i b o 0 (t + 2 * n) d e q)
  | 0, t => Rch.single (by simp [C, prog, go, pu, isS, List.replicate_succ])
  | n + 1, t => Rch.head (b := C (some (.dbl1 c)) i b o n (t + 2) d e q) (by simp [C, prog, go, pu, isS, List.replicate_succ])
      ((dbl1_loop c i b o d e q n (t + 2)).of_eq (by congr 1; ring))

private theorem dbl2_loop (c : Bool) (i b : List Bool) (o : List (Bool ⊕ Bool)) (d e q : ℕ) :
    ∀ t n, Rch (C (some (.dbl2 c)) i b o n t d e q)
      (C (some .horner) i b o (n + t + c.toNat) 0 d e q)
  | 0, n => Rch.single (by cases c <;> simp [C, prog, go, pu, isS, List.replicate_succ])
  | t + 1, n => Rch.head (b := C (some (.dbl2 c)) i b o (n + 1) t d e q) (by simp [C, prog, go, pu, isS, List.replicate_succ])
      ((dbl2_loop c i b o d e q t (n + 1)).of_eq (by congr 1; ring))

private def hv (n : ℕ) (l : List Bool) : ℕ := l.foldl (fun a x => 2 * a + x.toNat) n

private theorem horner_loop (o : List (Bool ⊕ Bool)) :
    ∀ (l : List Bool) (n : ℕ), Rch (C (some .horner) [] l o n 0 0 0 0)
      (C (some .div) [] [] o (hv n l) 0 2 0 0)
  | [], n => Rch.single (by simp only [hv, List.foldl_nil]; simp [C, prog, go, pu, isS, List.replicate_succ])
  | x :: l, n => by
      refine Rch.head (b := C (some (.dbl1 x)) [] l o n 0 0 0 0) (by cases x <;> simp [C, prog, go, pu, isS, List.replicate_succ]) ?_
      refine (dbl1_loop x [] l o 0 0 0 n 0).trans ((dbl2_loop x [] l o 0 0 0 _ 0).trans ?_)
      exact (horner_loop o l _).of_eq (by simp [hv])

/-! ### Phase 3: trial division -/

private theorem refill_loop (c : RC) (i b : List Bool) (o : List (Bool ⊕ Bool)) (n t q : ℕ) :
    ∀ e d, Rch (C (some (.refill c)) i b o n t d e q) (C (some (.refill c)) i b o n t (d + e) 0 q)
  | 0, d => Rch.refl _
  | e + 1, d => Rch.head (b := C (some (.refill c)) i b o n t (d + 1) e q) (by simp [C, prog, go, pu, isS, List.replicate_succ])
      ((refill_loop c i b o n t q e (d + 1)).of_eq (by congr 1; ring))

private theorem div_loop (o : List (Bool ⊕ Bool)) (m : ℕ) (hm : 0 < m) :
    ∀ a t dd e qq, dd + e = m → 1 ≤ dd →
      Rch (C (some .div) [] [] o a t dd e qq)
        (C (some .check) [] [] o 0 (t + a) (m - (e + a) % m) ((e + a) % m) (qq + (e + a) / m))
  | 0, t, dd, e, qq, h1, h2 => by
      refine Rch.single ?_
      have he : e < m := by omega
      simp only [add_zero]
      rw [Nat.mod_eq_of_lt he, Nat.div_eq_of_lt he]
      obtain rfl : dd = m - e := by omega
      simp [C, prog, go, pu, isS, List.replicate_succ]
  | a + 1, t, dd, e, qq, h1, h2 => by
      obtain ⟨k, rfl⟩ : ∃ k, dd = k + 1 := ⟨dd - 1, by omega⟩
      rcases k with _ | k
      · -- block complete
        refine Rch.head (b := C (some (.refill .div)) [] [] o a (t + 1) 0 (e + 1) (qq + 1))
          (by simp [C, prog, go, pu, isS, List.replicate_succ]) ?_
        refine (refill_loop .div [] [] o a (t + 1) (qq + 1) (e + 1) 0).trans ?_
        refine Rch.head (b := C (some .div) [] [] o a (t + 1) m 0 (qq + 1))
          (by have : 0 + (e + 1) = m := by omega
              rw [this]; simp [C, prog, go, pu, isS, List.replicate_succ]) ?_
        refine (div_loop o m hm a (t + 1) m 0 (qq + 1) (by omega) (by omega)).of_eq ?_
        have h3 : e + (a + 1) = a + m := by omega
        rw [h3, Nat.add_mod_right, Nat.add_div_right _ hm]
        congr 1 <;> ring
      · refine Rch.head (b := C (some .div) [] [] o a (t + 1) (k + 1) (e + 1) qq) (by simp [C, prog, go, pu, isS, List.replicate_succ]) ?_
        refine (div_loop o m hm a (t + 1) (k + 1) (e + 1) qq (by omega) (by omega)).of_eq ?_
        congr 1 <;> ring

private theorem clr_loop (o : List (Bool ⊕ Bool)) (n d e : ℕ) :
    ∀ t, Rch (C (some .clrT) [] [] o 0 t d e n) (C (some (.conv false)) [] [] o 0 0 d e n)
  | 0 => Rch.single (by simp [C, prog, go, pu, isS, List.replicate_succ])
  | t + 1 => Rch.head (b := C (some .clrT) [] [] o 0 t d e n) (by simp [C, prog, go, pu, isS, List.replicate_succ]) (clr_loop o n d e t)

private theorem clrQ_loop (o : List (Bool ⊕ Bool)) (n t d e : ℕ) :
    ∀ q, Rch (C (some .clrQ) [] [] o n t d e q) (C (some (.refill .nf)) [] [] o n t d e 0)
  | 0 => Rch.single (by simp [C, prog, go, pu, isS, List.replicate_succ])
  | q + 1 => Rch.head (b := C (some .clrQ) [] [] o n t d e q) (by simp [C, prog, go, pu, isS, List.replicate_succ]) (clrQ_loop o n t d e q)

private theorem restore_loop (o : List (Bool ⊕ Bool)) (d : ℕ) :
    ∀ t n, Rch (C (some .restore) [] [] o n t d 0 0) (C (some .div) [] [] o (n + t) 0 d 0 0)
  | 0, n => Rch.single (by simp [C, prog, go, pu, isS, List.replicate_succ])
  | t + 1, n => Rch.head (b := C (some .restore) [] [] o (n + 1) t d 0 0) (by simp [C, prog, go, pu, isS, List.replicate_succ])
      ((restore_loop o d t (n + 1)).of_eq (by congr 1; ring))

/-- the first `d ≥ 2` with `n % d = 0 ∨ n / d = 0` -/
private def g (n : ℕ) : ℕ := if n = 1 then 2 else n.minFac

private theorem g_two_le (n : ℕ) : 2 ≤ g n := by
  unfold g; split_ifs with h
  · exact le_rfl
  · exact (Nat.minFac_prime h).two_le

private theorem g_stop (n : ℕ) : n % g n = 0 ∨ n / g n = 0 := by
  unfold g; split_ifs with h
  · subst h; right; rfl
  · left; exact Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)

private theorem g_min (n d : ℕ) (hd : 2 ≤ d) (hs : n % d = 0 ∨ n / d = 0) : g n ≤ d := by
  unfold g; split_ifs with h
  · exact hd
  · rcases hs with hs | hs
    · exact Nat.minFac_le_of_dvd hd (Nat.dvd_of_mod_eq_zero hs)
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using hd
      · have := (Nat.div_eq_zero_iff_lt (by omega)).1 hs
        exact (Nat.minFac_le hn).trans this.le


/-- the outer trial-division loop -/
private theorem outer (n : ℕ) : ∀ j d, g n = d + j → 2 ≤ d →
    Rch (C (some .div) [] [] [] n 0 d 0 0) (C (some .clrT) [] [] [] 0 n (g n) 0 (n / g n))
  | j, d, hj, hd => by
      have hm : 0 < d := by omega
      refine (div_loop [] d hm n 0 d 0 0 (by omega) (by omega)).trans ?_
      simp only [zero_add]
      by_cases hs : n % d = 0 ∨ n / d = 0
      · have hg : g n = d := le_antisymm (g_min n d hd hs) (by omega)
        rw [hg]
        have key : Rch (C (some .check) [] [] [] 0 n (d - n % d) (n % d) (n / d))
            (C (some (.refill .found)) [] [] [] 0 n (d - n % d) (n % d) (n / d)) := by
          by_cases h0 : n % d = 0
          · rw [h0]; exact Rch.single (by simp [C, prog, go, pu, isS, List.replicate_succ])
          · have hs' : n / d = 0 := hs.resolve_left h0
            obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero h0
            rw [he, hs']; exact Rch.single (by simp [C, prog, go, pu, isS, List.replicate_succ])
        refine key.trans ((refill_loop .found [] [] [] 0 n _ _ _).trans ?_)
        have h3 : d - n % d + n % d = d := Nat.sub_add_cancel (Nat.mod_lt _ hm).le
        rw [h3]; exact Rch.single (by simp [C, prog, go, pu, isS, List.replicate_succ])
      · push Not at hs
        obtain ⟨hs1, hs2⟩ := hs
        obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hs1
        obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hs2
        have hmod := Nat.mod_lt n hm
        have hlt : d < g n := by
          rcases Nat.lt_or_ge d (g n) with h | h
          · exact h
          · exfalso
            have : g n = d := by omega
            have := g_stop n; rw [‹g n = d›] at this; omega
        rw [he, hq]
        refine Rch.head (b := C (some .clrQ) [] [] [] 0 n (d - (e + 1)) (e + 1) (q + 1))
          (by simp [C, prog, go, pu, isS, List.replicate_succ]) ?_
        refine (clrQ_loop [] 0 n _ _ _).trans ((refill_loop .nf [] [] [] 0 n 0 _ _).trans ?_)
        have h3 : d - (e + 1) + (e + 1) = d := by omega
        rw [h3]
        refine Rch.head (b := C (some .restore) [] [] [] 0 n (d + 1) 0 0) (by simp [C, prog, go, pu, isS, List.replicate_succ]) ?_
        refine (restore_loop [] (d + 1) n 0).trans ?_
        rw [zero_add]
        exact outer n (j - 1) (d + 1) (by omega) (by omega)
  termination_by j => j
  decreasing_by omega

/-! ### Phase 4: unary to binary -/

private def bits : ℕ → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: bits ((n + 1) / 2)

@[simp] private theorem bits_zero : bits 0 = [] := by rw [bits]

private theorem bits_pos (x : ℕ) (hx : 0 < x) : bits x = (x % 2 == 1) :: bits (x / 2) := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  rw [bits]

private theorem half_loop (s : Bool) (b : List Bool) (o : List (Bool ⊕ Bool)) (d r : ℕ) :
    ∀ k j, Rch (C (some (.half s)) [] b o 0 0 d j (2 * k + r)) (C (some (.half s)) [] b o 0 0 d (j + k) r)
  | 0, j => Rch.refl _ |>.of_eq (by simp)
  | k + 1, j => by
      refine Rch.head (b := C (some (.half s)) [] b o 0 0 d (j + 1) (2 * k + r)) ?_
        ((half_loop s b o d r k (j + 1)).of_eq (by congr 1; ring))
      have : 2 * (k + 1) + r = 2 * k + r + 1 + 1 := by ring
      rw [this]; simp [C, prog, go, pu, isS, List.replicate_succ]

private theorem back_loop (s : Bool) (b : List Bool) (o : List (Bool ⊕ Bool)) (d : ℕ) :
    ∀ j q, Rch (C (some (.back s)) [] b o 0 0 d j q) (C (some (.conv s)) [] b o 0 0 d 0 (q + j))
  | 0, q => Rch.single (by simp [C, prog, go, pu, isS, List.replicate_succ])
  | j + 1, q => Rch.head (b := C (some (.back s)) [] b o 0 0 d j (q + 1)) (by simp [C, prog, go, pu, isS, List.replicate_succ])
      ((back_loop s b o d j (q + 1)).of_eq (by congr 1; ring))

private theorem conv_loop (s : Bool) (o : List (Bool ⊕ Bool)) (d : ℕ) :
    ∀ x b, Rch (C (some (.conv s)) [] b o 0 0 d 0 x)
      (C (some (.emit s)) [] ((bits x).reverse ++ b) o 0 0 d 0 0)
  | 0, b => Rch.single (by simp [bits]; simp [C, prog, go, pu, isS, List.replicate_succ])
  | x + 1, b => by
      have hx := Nat.div_add_mod (x + 1) 2
      refine Rch.head (b := C (some (.half s)) [] b o 0 0 d 0 (x + 1)) (by simp [C, prog, go, pu, isS, List.replicate_succ]) ?_
      have h1 : x + 1 = 2 * ((x + 1) / 2) + (x + 1) % 2 := hx.symm
      have hlt : (x + 1) / 2 < x + 1 := by omega
      rw [bits_pos _ (by omega)]
      have hfin : Rch (C (some (.half s)) [] b o 0 0 d ((x + 1) / 2) ((x + 1) % 2))
          (C (some (.back s)) [] (((x + 1) % 2 == 1) :: b) o 0 0 d ((x + 1) / 2) 0) := by
        rcases Nat.mod_two_eq_zero_or_one (x + 1) with h | h <;> rw [h] <;> exact Rch.single (by simp [C, prog, go, pu, isS, List.replicate_succ])
      refine (Rch.of_eq_left (by rw [← h1]) (half_loop s b o d _ ((x + 1) / 2) 0)).trans ?_
      rw [zero_add]
      refine hfin.trans ((back_loop s _ o d _ 0).trans ?_)
      rw [zero_add]
      exact (conv_loop s o d ((x + 1) / 2) _).of_eq (by simp)
  termination_by x => x
  decreasing_by omega


private def tag (s : Bool) (x : Bool) : Bool ⊕ Bool := if s then Sum.inl x else Sum.inr x

private theorem emit_loop (s : Bool) (d : ℕ) :
    ∀ (l : List Bool) (o : List (Bool ⊕ Bool)), Rch (C (some (.emit s)) [] l o 0 0 d 0 0)
      (C (some (.emit s)) [] [] (l.reverse.map (tag s) ++ o) 0 0 d 0 0)
  | [], o => Rch.refl _ |>.of_eq (by simp)
  | x :: l, o => Rch.head (b := C (some (.emit s)) [] l (tag s x :: o) 0 0 d 0 0)
      (by cases s <;> simp [C, prog, go, isS, tag])
      ((emit_loop s d l _).of_eq (by simp))

private theorem mvD_loop (o : List (Bool ⊕ Bool)) :
    ∀ d q, Rch (C (some .mvD) [] [] o 0 0 d 0 q) (C (some (.conv true)) [] [] o 0 0 0 0 (q + d))
  | 0, q => Rch.single (by simp [C, prog, go, pu, isS, List.replicate_succ])
  | d + 1, q => Rch.head (b := C (some .mvD) [] [] o 0 0 d 0 (q + 1)) (by simp [C, prog, go, pu, isS, List.replicate_succ])
      ((mvD_loop o d (q + 1)).of_eq (by congr 1; ring))

/-! ### Encodings -/

private theorem bits_encodePosNum (p : PosNum) : bits (p : ℕ) = encodePosNum p := by
  induction p with
  | one =>
    show bits 1 = [true]
    rw [bits_pos 1 (by norm_num)]; simp
  | bit1 p ih =>
    have hp : 0 < (p : ℕ) := PosNum.cast_pos p
    rw [PosNum.cast_bit1, bits_pos _ (by omega)]
    simp only [encodePosNum]
    rw [show ((p : ℕ) + p + 1) / 2 = p by omega, ih]
    congr 1
    simp; omega
  | bit0 p ih =>
    have hp : 0 < (p : ℕ) := PosNum.cast_pos p
    rw [PosNum.cast_bit0, bits_pos _ (by omega)]
    simp only [encodePosNum]
    rw [show ((p : ℕ) + p) / 2 = p by omega, ih]
    congr 1
    simp; omega

private theorem encodeNat_eq_bits (n : ℕ) : encodeNat n = bits n := by
  unfold encodeNat
  have h := Num.to_of_nat n
  rcases hn : (n : Num) with _ | p
  · rw [hn] at h; simp at h; subst h; simp [encodeNum]
  · rw [hn] at h
    simp only [encodeNum]
    rw [← bits_encodePosNum, ← h]
    rfl

private theorem foldr_bits (n : ℕ) : (bits n).foldr (fun x a => 2 * a + x.toNat) 0 = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [bits_pos n hn, List.foldr_cons, ih _ (by omega)]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

private theorem hv_bits (n : ℕ) : hv 0 (bits n).reverse = n := by
  rw [hv, List.foldl_reverse]; exact foldr_bits n

/-! ### Main run -/

private def fout (n : ℕ) : ℕ × ℕ := (g n, n / g n)

private theorem run (n : ℕ) : Rch (C (some .rev) (encodeNat n) [] [] 0 0 0 0 0)
    (C none [] [] ((encodingProd encodingNatBool encodingNatBool).encode (fout n)) 0 0 0 0 0) := by
  refine (rev_loop [] 0 0 0 0 0 _ []).trans ?_
  rw [List.append_nil, encodeNat_eq_bits]
  refine (horner_loop [] _ 0).trans ?_
  rw [hv_bits]
  refine (outer n (g n - 2) 2 (by have := g_two_le n; omega) le_rfl).trans ?_
  refine (clr_loop [] (n / g n) (g n) 0 n).trans ?_
  refine (conv_loop false [] (g n) (n / g n) []).trans ?_
  refine (emit_loop false (g n) _ []).trans ?_
  simp only [List.append_nil, List.reverse_reverse]
  refine Rch.head (b := C (some .mvD) [] [] ((bits (n / g n)).map (tag false)) 0 0 (g n) 0 0)
    (by simp [C, prog, go, pu, isS, List.replicate_succ]) ?_
  refine (mvD_loop _ (g n) 0).trans ?_
  rw [zero_add]
  refine (conv_loop true _ 0 (g n) []).trans ?_
  refine (emit_loop true 0 _ _).trans ?_
  simp only [List.append_nil, List.reverse_reverse]
  refine Rch.single ?_
  have h1 : tag true = Sum.inl := by funext x; rfl
  have h2 : tag false = Sum.inr := by funext x; rfl
  simp [C, prog, go, isS, fout, encodingProd, encodingNatBool, encodeNat_eq_bits, h1, h2]


private theorem initList_eq (l : List Bool) : initList tm l = C (some .rev) l [] [] 0 0 0 0 0 := by
  simp only [initList, C]
  congr 1
  funext k; cases k <;> rfl

private theorem haltList_eq (l : List (Bool ⊕ Bool)) : haltList tm l = C none [] [] l 0 0 0 0 0 := by
  simp only [haltList, C]
  congr 1
  funext k; cases k <;> rfl

private theorem g_semiprime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) : g (p * q) = min p q := by
  have hne : p * q ≠ 1 := fun h => hp.ne_one (mul_eq_one.1 h).1
  unfold g; rw [if_neg hne]
  have hmp := Nat.minFac_prime hne
  have hdvd := Nat.minFac_dvd (p * q)
  have hle : (p * q).minFac ≤ min p q :=
    le_min (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q))
      (Nat.minFac_le_of_dvd hq.two_le (dvd_mul_left q p))
  rcases (Nat.Prime.dvd_mul hmp).1 hdvd with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hmp hp).1 h
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hmp hq).1 h
    omega

private theorem fout_semiprime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    fout (p * q) = (min p q, max p q) := by
  unfold fout; rw [g_semiprime p q hp hq]
  congr 1
  rcases le_total p q with h | h
  · rw [min_eq_left h, max_eq_right h, Nat.mul_div_cancel_left _ hp.pos]
  · rw [min_eq_right h, max_eq_left h, Nat.mul_div_cancel _ hq.pos]

private noncomputable def out_of (l : List Bool) (l' : List (Bool ⊕ Bool))
    (h : Rch (C (some .rev) l [] [] 0 0 0 0 0) (C none [] [] l' 0 0 0 0 0)) :
    TM2Outputs tm l (some l') := by
  have h' := h.some
  rw [← initList_eq, ← haltList_eq] at h'
  exact h'

end TrialDivTM

open TrialDivTM in
theorem solution :
    ∃ f : ℕ → ℕ × ℕ,
      Nonempty (TM2Computable encodeNat (encodingProd encodingNatBool encodingNatBool).encode f) ∧
      ∀ p q : ℕ, p.Prime → q.Prime → f (p * q) = (min p q, max p q) := by
  refine ⟨fout, ⟨⟨⟨tm, Equiv.refl Bool, Equiv.refl (Bool ⊕ Bool)⟩, fun a => out_of _ _ ?_⟩⟩,
    fout_semiprime⟩
  have e1 : ∀ l : List Bool, List.map (Equiv.refl Bool).invFun l = l := List.map_id
  have e2 : ∀ l : List (Bool ⊕ Bool), List.map (Equiv.refl (Bool ⊕ Bool)).invFun l = l :=
    List.map_id
  exact (e1 (encodeNat a)).symm ▸ (e2 _).symm ▸ run a

