-- Prove2me | solution 1 for ContiguousCake597.Approximate.MEM.eol_instance_tool
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:36:39.00032+00:00
-- url     : https://prove2.me/submissions/7f52e4d6-396d-48ce-95bd-45d80edd45fa

import Definitions.hex_10.hex_5e.Def_ContiguousCake597_Approximate_MEMDefs
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Definitions.hex_3f.hex_3c.Def_ConstrSOSP_Circuit_eval
import Definitions.hex_4e.hex_d1.Def_ConstrSOSP_Circuit_WF
import Definitions.hex_31.hex_f2.Def_ConstrSOSP_encCircuit
import Theorems.hex_81.hex_8d.Thm_NadlerCLS_decoder_of_clib
import Theorems.hex_80.hex_c3.Thm_CookPvsNP_polyTimeComputable_tagged_pair
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp

set_option autoImplicit false


namespace ContiguousCake597.Approximate.MC
open CookPvsNP

section
variable {Γ : Type} (M : TM Γ)

/-- tape content at absolute position `p` when the head is at absolute position `h` -/
def tapeAt (c : Cfg Γ M.Q) (h p : ℤ) : Option Γ :=
  if p = h then c.head
  else if p < h then c.left.getD (h - 1 - p).toNat none
  else c.right.getD (p - h - 1).toNat none

def cellAt (c : Cfg Γ M.Q) (h p : ℤ) : Option Γ × Option M.Q :=
  (tapeAt M c h p, if p = h then some c.state else none)

def isH (q : M.Q) : Bool := decide (q = M.qaccept) || decide (q = M.qreject)

def fromL (l : Option Γ × Option M.Q) : Option M.Q :=
  match l.2 with
  | some q => if isH M q = false ∧ (M.δ q l.1).2.2 = Move.right then some (M.δ q l.1).1 else none
  | none => none

def fromR (r : Option Γ × Option M.Q) : Option M.Q :=
  match r.2 with
  | some q => if isH M q = false ∧ (M.δ q r.1).2.2 = Move.left then some (M.δ q r.1).1 else none
  | none => none

def rule (l c r : Option Γ × Option M.Q) : Option Γ × Option M.Q :=
  match c.2 with
  | some q => if isH M q = true then (c.1, some q) else ((M.δ q c.1).2.1, none)
  | none => (c.1, match fromL M l with
      | some q => some q
      | none => fromR M r)

def hstep (c : Cfg Γ M.Q) (h : ℤ) : ℤ :=
  if M.IsHalting c then h else
    match (M.δ c.state c.head).2.2 with
    | Move.right => h + 1
    | Move.left => h - 1

theorem isH_iff (q : M.Q) : isH M q = true ↔ (q = M.qaccept ∨ q = M.qreject) := by
  simp [isH]

theorem tn {z : ℤ} {n : ℕ} (h : z = n) : z.toNat = n := by subst h; simp

theorem rule_blank : rule M (none, none) (none, none) (none, none) = (none, none) := by
  simp [rule, fromL, fromR]

theorem cellAt_eq (c : Cfg Γ M.Q) (h : ℤ) : cellAt M c h h = (c.head, some c.state) := by
  simp [cellAt, tapeAt]

theorem cellAt_ne (c : Cfg Γ M.Q) (h p : ℤ) (hp : p ≠ h) : cellAt M c h p = (tapeAt M c h p, none) := by
  simp [cellAt, hp]

theorem tapeAt_lt (c : Cfg Γ M.Q) (h p : ℤ) (hp : p < h) :
    tapeAt M c h p = c.left.getD (h - 1 - p).toNat none := by
  simp [tapeAt, hp, show p ≠ h by omega]

theorem tapeAt_gt (c : Cfg Γ M.Q) (h p : ℤ) (hp : h < p) :
    tapeAt M c h p = c.right.getD (p - h - 1).toNat none := by
  simp [tapeAt, show p ≠ h by omega, show ¬ p < h by omega]

theorem getD_cons_pos {α : Type} (a d : α) (l : List α) (z : ℤ) (hz : 1 ≤ z) :
    (a :: l).getD z.toNat d = l.getD (z - 1).toNat d := by
  rw [show z.toNat = (z - 1).toNat + 1 by omega]; rfl

theorem getD_cons_zero {α : Type} (a d : α) (l : List α) (z : ℤ) (hz : z ≤ 0) :
    (a :: l).getD z.toNat d = a := by
  rw [show z.toNat = 0 by omega]; rfl

theorem getD_tail {α : Type} (d : α) (l : List α) (z : ℤ) (hz : 0 ≤ z) :
    l.tail.getD z.toNat d = l.getD (z + 1).toNat d := by
  rw [show (z + 1).toNat = z.toNat + 1 by omega]
  cases l <;> simp

theorem getD_idx {α : Type} (d : α) (l : List α) (z z' : ℤ) (hz : z = z') :
    l.getD z.toNat d = l.getD z'.toNat d := by rw [hz]

theorem step_cell (c : Cfg Γ M.Q) (h p : ℤ) :
    cellAt M (M.step c) (hstep M c h) p =
      rule M (cellAt M c h (p - 1)) (cellAt M c h p) (cellAt M c h (p + 1)) := by
  by_cases hH : M.IsHalting c
  · have hs : M.step c = c := by simp [TM.step, hH]
    have hh : hstep M c h = h := by simp [hstep, hH]
    have hq : isH M c.state = true := (isH_iff M _).2 hH
    rw [hs, hh]
    rcases lt_trichotomy p h with hp | hp | hp
    · rw [cellAt_ne M c h p (by omega), cellAt_ne M c h (p - 1) (by omega)]
      by_cases hp1 : p + 1 = h
      · rw [← hp1, cellAt_eq]; simp [rule, fromL, fromR, hq]
      · rw [cellAt_ne M c h (p + 1) hp1]; simp [rule, fromL, fromR]
    · subst hp; rw [cellAt_eq]; simp [rule, hq]
    · rw [cellAt_ne M c h p (by omega), cellAt_ne M c h (p + 1) (by omega)]
      by_cases hp1 : p - 1 = h
      · rw [← hp1, cellAt_eq]; simp [rule, fromL, fromR, hq]
      · rw [cellAt_ne M c h (p - 1) hp1]; simp [rule, fromL, fromR]
  · have hq : isH M c.state = false := by
      have := (isH_iff M c.state); unfold TM.IsHalting at hH
      cases h' : isH M c.state
      · rfl
      · exact absurd (this.1 h') hH
    rcases hd : M.δ c.state c.head with ⟨q', s', mv⟩
    cases mv with
    | right =>
      have hs : M.step c = (⟨q', s' :: c.left, c.right.headD none, c.right.tail⟩ : Cfg Γ M.Q) := by
        simp [TM.step, hH, hd]
      have hh : hstep M c h = h + 1 := by simp [hstep, hH, hd]
      rw [hs, hh]
      rcases lt_trichotomy p h with hp | hp | hp
      · rw [cellAt_ne M _ _ p (by omega), tapeAt_lt M _ _ p (by omega), cellAt_ne M c h p (by omega),
          tapeAt_lt M c h p hp, cellAt_ne M c h (p - 1) (by omega)]
        simp only [getD_cons_pos _ _ _ _ (show 1 ≤ h + 1 - 1 - p by omega)]
        rw [getD_idx _ _ (h + 1 - 1 - p - 1) (h - 1 - p) (by omega)]
        by_cases hp1 : p + 1 = h
        · rw [← hp1, cellAt_eq]; simp [rule, fromL, fromR, hq, hd, ← hp1]
        · rw [cellAt_ne M c h (p + 1) hp1]; simp [rule, fromL, fromR]
      · subst hp
        rw [cellAt_ne M _ _ p (by omega), tapeAt_lt M _ _ p (by omega), cellAt_eq]
        simp only [getD_cons_zero _ _ _ _ (show p + 1 - 1 - p ≤ 0 by omega)]
        simp [rule, hq, hd]
      · by_cases hp1 : p = h + 1
        · subst hp1
          rw [cellAt_eq, cellAt_ne M c h (h + 1) (by omega), tapeAt_gt M c h (h + 1) (by omega),
            show h + 1 - 1 = h by omega, cellAt_eq]
          simp only [show h + 1 - h - 1 = 0 by omega]
          simp [rule, fromL, fromR, hq, hd]
          cases c.right <;> simp
        · rw [cellAt_ne M _ _ p (by omega), tapeAt_gt M _ _ p (by omega), cellAt_ne M c h p (by omega),
            tapeAt_gt M c h p hp, cellAt_ne M c h (p - 1) (by omega), cellAt_ne M c h (p + 1) (by omega),
            getD_tail _ _ _ (by omega)]
          rw [getD_idx _ _ (p - (h + 1) - 1 + 1) (p - h - 1) (by omega)]
          simp [rule, fromL, fromR]
    | left =>
      have hh : hstep M c h = h - 1 := by simp [hstep, hH, hd]
      rw [hh]
      have hR : ∀ (L : List (Option Γ)) (a : Option Γ), p > h →
          cellAt M (⟨q', L, a, s' :: c.right⟩ : Cfg Γ M.Q) (h - 1) p =
            rule M (cellAt M c h (p - 1)) (cellAt M c h p) (cellAt M c h (p + 1)) := by
        intro L a hp
        rw [cellAt_ne M _ _ p (by omega), tapeAt_gt M _ _ p (by omega), cellAt_ne M c h p (by omega),
          tapeAt_gt M c h p hp, cellAt_ne M c h (p + 1) (by omega)]
        simp only [getD_cons_pos _ _ _ _ (show 1 ≤ p - (h - 1) - 1 by omega)]
        rw [getD_idx _ _ (p - (h - 1) - 1 - 1) (p - h - 1) (by omega)]
        by_cases hp1 : p - 1 = h
        · rw [hp1, cellAt_eq]; simp [rule, fromL, fromR, hq, hd]
        · rw [cellAt_ne M c h (p - 1) hp1]; simp [rule, fromL, fromR]
      have hE : ∀ (L : List (Option Γ)) (a : Option Γ),
          cellAt M (⟨q', L, a, s' :: c.right⟩ : Cfg Γ M.Q) (h - 1) h =
            rule M (cellAt M c h (h - 1)) (cellAt M c h h) (cellAt M c h (h + 1)) := by
        intro L a
        rw [cellAt_ne M _ _ h (by omega), tapeAt_gt M _ _ h (by omega), cellAt_eq]
        simp only [getD_cons_zero _ _ _ _ (show h - (h - 1) - 1 ≤ 0 by omega)]
        simp [rule, hq, hd]
      cases hl : c.left with
      | nil =>
        have hs : M.step c = (⟨q', [], none, s' :: c.right⟩ : Cfg Γ M.Q) := by
          simp [TM.step, hH, hd, hl]
        rw [hs]
        rcases lt_trichotomy p h with hp | hp | hp
        · by_cases hp1 : p + 1 = h
          · subst hp1
            rw [show p + 1 - 1 = p by ring, cellAt_eq, cellAt_ne M c (p + 1) p (by omega),
              tapeAt_lt M c (p + 1) p (by omega), cellAt_ne M c (p + 1) (p - 1) (by omega), cellAt_eq]
            simp [rule, fromL, fromR, hq, hd, hl]
          · rw [cellAt_ne M _ _ p (by omega), tapeAt_lt M _ _ p (by omega), cellAt_ne M c h p (by omega),
              tapeAt_lt M c h p hp, cellAt_ne M c h (p - 1) (by omega), cellAt_ne M c h (p + 1) hp1]
            simp [rule, fromL, fromR, hl]
        · subst hp; exact hE _ _
        · exact hR _ _ hp
      | cons a x' =>
        have hs : M.step c = (⟨q', x', a, s' :: c.right⟩ : Cfg Γ M.Q) := by
          simp [TM.step, hH, hd, hl]
        rw [hs]
        rcases lt_trichotomy p h with hp | hp | hp
        · by_cases hp1 : p + 1 = h
          · subst hp1
            rw [show p + 1 - 1 = p by ring, cellAt_eq, cellAt_ne M c (p + 1) p (by omega),
              tapeAt_lt M c (p + 1) p (by omega), cellAt_ne M c (p + 1) (p - 1) (by omega), cellAt_eq]
            simp only [show p + 1 - 1 - p = 0 by omega]
            simp [rule, fromL, fromR, hq, hd, hl]
          · rw [cellAt_ne M _ _ p (by omega), tapeAt_lt M _ _ p (by omega), cellAt_ne M c h p (by omega),
              tapeAt_lt M c h p hp, cellAt_ne M c h (p - 1) (by omega), cellAt_ne M c h (p + 1) hp1, hl,
              getD_cons_pos _ _ _ _ (show 1 ≤ h - 1 - p by omega)]
            rw [getD_idx _ _ (h - 1 - p - 1) (h - 1 - 1 - p) (by omega)]
            simp [rule, fromL, fromR]
        · subst hp; exact hE _ _
        · exact hR _ _ hp

/-! ### runs -/

def cfgT (w : List Γ) (t : ℕ) : Cfg Γ M.Q := M.run t (M.init w)

def hT (w : List Γ) : ℕ → ℤ
  | 0 => 0
  | t + 1 => hstep M (cfgT M w t) (hT w t)

def cellT (w : List Γ) (t : ℕ) (p : ℤ) : Option Γ × Option M.Q := cellAt M (cfgT M w t) (hT M w t) p

theorem cfgT_succ (w : List Γ) (t : ℕ) : cfgT M w (t + 1) = M.step (cfgT M w t) := by
  simp only [cfgT, TM.run]
  exact Function.iterate_succ_apply' _ _ _

theorem cellT_succ (w : List Γ) (t : ℕ) (p : ℤ) :
    cellT M w (t + 1) p = rule M (cellT M w t (p - 1)) (cellT M w t p) (cellT M w t (p + 1)) := by
  simp only [cellT, cfgT_succ, hT]
  exact step_cell M _ _ _

theorem cellT_zero_blank (w : List Γ) (hw : 1 ≤ w.length) (p : ℤ) (hp : p < 0 ∨ (w.length : ℤ) ≤ p) :
    cellT M w 0 p = (none, none) := by
  simp only [cellT, cfgT, hT, TM.run, Function.iterate_zero, id, cellAt, tapeAt, TM.init]
  rcases hp with hp | hp
  · simp [show p ≠ 0 by omega, hp]
  · have hn : ¬ p < 0 := by omega
    simp only [show p ≠ 0 by omega, if_false, hn]
    refine Prod.ext ?_ rfl
    simp only
    apply List.getD_eq_default
    simp only [List.length_tail, List.length_map]
    omega

theorem cellT_blank (w : List Γ) (hw : 1 ≤ w.length) :
    ∀ (t : ℕ) (p : ℤ), (p < -(t : ℤ) ∨ (w.length : ℤ) + t ≤ p) → cellT M w t p = (none, none) := by
  intro t
  induction t with
  | zero => intro p hp; exact cellT_zero_blank M w hw p (by simpa using hp)
  | succ t ih =>
    intro p hp
    rw [cellT_succ, ih (p - 1) (by push_cast at hp ⊢; omega), ih p (by push_cast at hp ⊢; omega),
      ih (p + 1) (by push_cast at hp ⊢; omega)]
    exact rule_blank M

theorem cellT_zero (w : List Γ) (p : ℕ) (hp : p < w.length) :
    cellT M w 0 p = (some w[p], if p = 0 then some M.q₀ else none) := by
  simp only [cellT, cfgT, hT, TM.run, Function.iterate_zero, id, cellAt, tapeAt, TM.init]
  rcases Nat.eq_zero_or_pos p with h0 | h0
  · subst h0
    cases w with
    | nil => simp at hp
    | cons a l => simp
  · have h1 : (p : ℤ) ≠ 0 := by omega
    have h2 : ¬ (p : ℤ) < 0 := by omega
    have h3 : ((p : ℤ) - 0 - 1).toNat = p - 1 := tn (by omega)
    simp only [h1, h2, if_false, h3, show p ≠ 0 by omega]
    refine Prod.ext ?_ rfl
    simp only
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp [List.getElem_tail, show p - 1 + 1 = p by omega]

theorem cellT_snd (w : List Γ) (t : ℕ) (p : ℤ) :
    (cellT M w t p).2 = if p = hT M w t then some (cfgT M w t).state else none := rfl

theorem hT_bound (w : List Γ) (hw : 1 ≤ w.length) (t : ℕ) :
    -(t : ℤ) ≤ hT M w t ∧ hT M w t < (w.length : ℤ) + t := by
  have key : (cellT M w t (hT M w t)).2 ≠ none := by simp [cellT_snd]
  by_contra hc
  apply key
  rw [cellT_blank M w hw t _ (by omega)]

theorem tapeAt_output (c : Cfg Γ M.Q) (h : ℤ) (j : ℕ) (hj : j < (M.output c).length) :
    tapeAt M c h (h + j) = (M.output c)[j] := by
  have hpre : M.output c <+: (c.head :: c.right) := by
    have := List.rdropWhile_prefix (p := Option.isNone) (l := c.head :: c.right)
    simpa [List.rdropWhile, TM.output] using this
  obtain ⟨u, hu⟩ := hpre
  have e : (M.output c)[j] = (c.head :: c.right).getD j none := by
    rw [← hu, List.getD_eq_getElem _ _ (by simp; omega)]
    rw [List.getElem_append_left hj]
  rw [e]
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0; simp [tapeAt]
  · have h1 : h + (j : ℤ) ≠ h := by omega
    have h2 : ¬ h + (j : ℤ) < h := by omega
    have h3 : (h + (j : ℤ) - h - 1).toNat = j - 1 := tn (by omega)
    simp only [tapeAt, h1, h2, if_false, h3]
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp

end

end ContiguousCake597.Approximate.MC


namespace ContiguousCake597.Approximate.MC
open Turing.MultiTapeTM ConstrSOSP

abbrev GT := ℕ × ℕ × ℕ
abbrev encGT : GT ↪ List Bool := encPair encNat (encPair encNat encNat)
abbrev encGU : GT ↪ List Bool := encPair Turing.MultiTapeTM.encUnary (encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
abbrev CT := ℕ × List GT × List ℕ
abbrev encCT : CT ↪ List Bool := encPair encNat (encPair (encList encGT) (encList encNat))

@[fun_prop] theorem rtget {α : Type} {input : α ↪ List Bool} (rt : List ℕ) {i : α → ℕ}
    (hi : ComputableTidilyInPolyTime i input Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun a => rt.getD (i a) 0) input Turing.MultiTapeTM.encUnary :=
  (ComputableTidilyInPolyTime.listGetD (encA := Turing.MultiTapeTM.encUnary) (encL := encList Turing.MultiTapeTM.encUnary) 0).comp
    (g := fun a => (rt, i a)) ((ComputableTidilyInPolyTime.const rt).prod hi)

@[fun_prop] theorem btget {α : Type} {input : α ↪ List Bool} (rt : List Bool) {i : α → ℕ}
    (hi : ComputableTidilyInPolyTime i input Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun a => rt.getD (i a) false) input encBool :=
  (ComputableTidilyInPolyTime.listGetD (encA := encBool) (encL := encList encBool) false).comp
    (g := fun a => (rt, i a)) ((ComputableTidilyInPolyTime.const rt).prod hi)

theorem gu_gt : ComputableTidilyInPolyTime (fun g : GT => g) encGU encGT := by
  refine (ComputableTidilyInPolyTime.unary_to_binary.comp (g := fun g : GT => g.1) (by fun_prop)).prod
    ((ComputableTidilyInPolyTime.unary_to_binary.comp (g := fun g : GT => g.2.1) (by fun_prop)).prod
     (ComputableTidilyInPolyTime.unary_to_binary.comp (g := fun g : GT => g.2.2) (by fun_prop)))

def pBin (m : ℕ) : List Bool := (m.bits).flatMap (fun b => [true, b]) ++ [false, false]

theorem pBin_poly : ComputableTidilyInPolyTime pBin encNat encBits := by
  unfold pBin
  have hb : ComputableTidilyInPolyTime (fun m : ℕ => m.bits) encNat (encList encBool) :=
    (bits_encList_polyTime encBool).1.tidy.comp ComputableTidilyInPolyTime.natBits
  refine ComputableTidilyInPolyTime.bitsAppend ?_ (ComputableTidilyInPolyTime.const _)
  exact ComputableTidilyInPolyTime.flatMapToBitsWithInput hb (by fun_prop)

def pGate (g : GT) : List Bool :=
  if g.1 = 0 then [false, false] ++ pBin g.2.1 ++ pBin g.2.2
  else if g.1 = 1 then [false, true] ++ pBin g.2.1 ++ pBin g.2.2
  else [true, false] ++ pBin g.2.1

theorem pGate_poly : ComputableTidilyInPolyTime pGate encGT encBits := by
  unfold pGate
  have hi : ComputableTidilyInPolyTime (fun g : GT => pBin g.2.1) encGT encBits := pBin_poly.comp (by fun_prop)
  have hj : ComputableTidilyInPolyTime (fun g : GT => pBin g.2.2) encGT encBits := pBin_poly.comp (by fun_prop)
  have ht : ComputableTidilyInPolyTime (fun g : GT => g.1) encGT encNat := by fun_prop
  open ComputableTidilyInPolyTime in
  exact ite_decide (decide_eq' ht (const 0)) (bitsAppend (bitsAppend (const _) hi) hj)
    (ite_decide (decide_eq' ht (const 1)) (bitsAppend (bitsAppend (const _) hi) hj)
      (bitsAppend (const _) hi))

def pCirc (c : CT) : List Bool :=
  pBin c.1 ++ pBin c.2.1.length ++ c.2.1.flatMap pGate ++ pBin c.2.2.length ++ c.2.2.flatMap pBin

theorem pCirc_poly : ComputableTidilyInPolyTime pCirc encCT encBits := by
  unfold pCirc
  have := pBin_poly
  have := pGate_poly
  have h1 : ComputableTidilyInPolyTime (fun c : CT => c.2.1.flatMap pGate) encCT encBits :=
    ComputableTidilyInPolyTime.flatMapToBitsWithInput (by fun_prop) (pGate_poly.comp (ComputableTidilyInPolyTime.snd _ _))
  have h2 : ComputableTidilyInPolyTime (fun c : CT => c.2.2.flatMap pBin) encCT encBits :=
    ComputableTidilyInPolyTime.flatMapToBitsWithInput (by fun_prop) (pBin_poly.comp (ComputableTidilyInPolyTime.snd _ _))
  have a1 : ComputableTidilyInPolyTime (fun c : CT => pBin c.1) encCT encBits := pBin_poly.comp (by fun_prop)
  have a2 : ComputableTidilyInPolyTime (fun c : CT => pBin c.2.1.length) encCT encBits :=
    pBin_poly.comp (ComputableTidilyInPolyTime.unary_to_binary.comp (by fun_prop))
  have a3 : ComputableTidilyInPolyTime (fun c : CT => pBin c.2.2.length) encCT encBits :=
    pBin_poly.comp (ComputableTidilyInPolyTime.unary_to_binary.comp (by fun_prop))
  open ComputableTidilyInPolyTime in
  exact bitsAppend (bitsAppend (bitsAppend (bitsAppend a1 a2) h1) a3) h2

def toGate (t : GT) : Gate :=
  if t.1 = 0 then Gate.andG t.2.1 t.2.2 else if t.1 = 1 then Gate.orG t.2.1 t.2.2 else Gate.notG t.2.1

def toCirc (c : CT) : Circuit := ⟨c.1, c.2.1.map toGate, c.2.2⟩

theorem pBin_eq (m : ℕ) : pBin m = QAlgorithms.LocalHamiltonian.encBin m := rfl

theorem pGate_eq (t : GT) : pGate t = encGate (toGate t) := by
  unfold pGate toGate
  split_ifs <;> simp [encGate, pBin_eq]

theorem pCirc_eq (c : CT) : pCirc c = encCircuit (toCirc c) := by
  unfold pCirc encCircuit toCirc
  have h1 : pGate = fun a => encGate (toGate a) := funext pGate_eq
  have h2 : pBin = QAlgorithms.LocalHamiltonian.encBin := funext pBin_eq
  simp [h1, h2, List.flatMap_map]

/-! ### generic evaluation -/

def gval (V : ℕ → Bool) : Gate → Bool
  | Gate.andG i j => V i && V j
  | Gate.orG i j => V i || V j
  | Gate.notG i => !(V i)

def gReads (b : ℕ) : Gate → Prop
  | Gate.andG i j => i < b ∧ j < b
  | Gate.orG i j => i < b ∧ j < b
  | Gate.notG i => i < b

def wires (gs : List Gate) (inp : List Bool) : List Bool :=
  gs.foldl (fun ws g => ws ++ [gval (fun i => ws.getD i false) g]) inp

theorem eval_eq (C : Circuit) (inp : List Bool) :
    C.eval inp = C.outs.map (fun o => (wires C.gates inp).getD o false) := by
  unfold Circuit.eval wires
  congr 2

theorem wires_append (gs : List Gate) (g : Gate) (inp : List Bool) :
    wires (gs ++ [g]) inp = wires gs inp ++ [gval (fun i => (wires gs inp).getD i false) g] := by
  simp [wires, List.foldl_append]

theorem wires_length (gs : List Gate) (inp : List Bool) :
    (wires gs inp).length = inp.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [wires]
  | append_singleton gs g ih => rw [wires_append]; simp [ih]; omega

theorem wires_prefix (gs gs' : List Gate) (inp : List Bool) : wires gs inp <+: wires (gs ++ gs') inp := by
  induction gs' using List.reverseRecOn with
  | nil => simp
  | append_singleton gs' g ih =>
    rw [← List.append_assoc, wires_append]
    exact ih.trans (List.prefix_append _ _)

theorem getD_prefix {l l' : List Bool} (h : l <+: l') (i : ℕ) (hi : i < l.length) :
    l.getD i false = l'.getD i false := by
  obtain ⟨u, rfl⟩ := h
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left]

theorem gval_congr (V V' : ℕ → Bool) (b : ℕ) (g : Gate) (hg : gReads b g) (h : ∀ i < b, V i = V' i) :
    gval V g = gval V' g := by
  cases g with
  | andG i j => simp only [gReads] at hg; simp [gval, h _ hg.1, h _ hg.2]
  | orG i j => simp only [gReads] at hg; simp [gval, h _ hg.1, h _ hg.2]
  | notG i => simp only [gReads] at hg; simp [gval, h _ hg]

theorem wires_input (gs : List Gate) (inp : List Bool) (i : ℕ) (hi : i < inp.length) :
    (wires gs inp).getD i false = inp.getD i false := by
  have := getD_prefix (wires_prefix [] gs inp) i (by simp [wires]; exact hi)
  simpa [wires] using this.symm

theorem wires_gate (gs : List Gate) (inp : List Bool) (k : ℕ) (hk : k < gs.length)
    (hr : gReads (inp.length + k) gs[k]) :
    (wires gs inp).getD (inp.length + k) false =
      gval (fun i => (wires gs inp).getD i false) gs[k] := by
  have hsplit : gs = (gs.take k ++ [gs[k]]) ++ gs.drop (k + 1) := by
    simp [List.take_append_drop]
  have hP := wires_prefix (gs.take k ++ [gs[k]]) (gs.drop (k + 1)) inp
  rw [← hsplit] at hP
  have hlen : (wires (gs.take k) inp).length = inp.length + k := by
    rw [wires_length]; simp; omega
  rw [← getD_prefix hP _ (by rw [wires_length]; simp; omega), wires_append,
    List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
  simp only [hlen, Nat.sub_self, List.getElem_singleton]
  apply gval_congr _ _ _ _ hr
  intro i hi
  have hP2 := wires_prefix (gs.take k) ([gs[k]] ++ gs.drop (k + 1)) inp
  rw [← List.append_assoc, ← hsplit] at hP2
  exact getD_prefix hP2 i (by omega)

end ContiguousCake597.Approximate.MC


namespace ContiguousCake597.Approximate.MC
open ConstrSOSP

/-- constant tables of a tableau compiler -/
structure TP where
  Kc : ℕ
  kk : ℕ
  rt : List ℕ
  hd : List Bool
  tr : List Bool
  kB : ℕ
  kS : Bool → Bool → ℕ
  kSep : Bool → ℕ
  kX : Bool → Bool → ℕ

section
variable (P : TP)

def N3 : ℕ := P.Kc * P.Kc * P.Kc
def BB : ℕ := 2 * N3 P + P.Kc * N3 P
def R1 (n W : ℕ) : ℕ := 2 * n + 3 + W * P.Kc
def OB (n T W : ℕ) : ℕ := R1 P n W + T * (W * BB P)
def OB2 (n T W : ℕ) : ℕ := OB P n T W + 2 * P.Kc * W
def EN (n T W : ℕ) : ℕ := OB2 P n T W + 2 * W * n
def TT (sl n : ℕ) : ℕ := (sl + 1 + n) ^ P.kk + P.kk
def WW (sl n : ℕ) : ℕ := 2 * TT P sl n + (sl + 1 + n) + n + 1

def cst (n : ℕ) (b : Bool) : ℕ := if b then n + 2 else n + 1

def entry (n W t c κ : ℕ) : ℕ :=
  if t == 0 then 2 * n + 3 + c * P.Kc + κ
  else R1 P n W + (t - 1) * (W * BB P) + c * BB P + 2 * N3 P + κ * N3 P + (N3 P - 1)

def kS' (b h : Bool) : ℕ :=
  if b then (if h then P.kS true true else P.kS true false)
  else (if h then P.kS false true else P.kS false false)
def kSep' (h : Bool) : ℕ := if h then P.kSep true else P.kSep false
def kX' (b h : Bool) : ℕ :=
  if b then (if h then P.kX true true else P.kX true false)
  else (if h then P.kX false true else P.kX false false)

theorem kS'_eq (b h : Bool) : kS' P b h = P.kS b h := by cases b <;> cases h <;> rfl
theorem kSep'_eq (h : Bool) : kSep' P h = P.kSep h := by cases h <;> rfl
theorem kX'_eq (b h : Bool) : kX' P b h = P.kX b h := by cases b <;> cases h <;> rfl

/-- source wire of the row-0 copy gate of cell `c`, entry `κ` -/
def src0 (s : List Bool) (n T c κ : ℕ) : ℕ :=
  if c < T then cst n (κ == P.kB)
  else if c < T + (s.length + 1 + n) then
    (if c - T < s.length then cst n (κ == kS' P (s.getD (c - T) false) (c - T == 0))
     else if c - T == s.length then cst n (κ == kSep' P (c - T == 0))
     else if κ == kX' P true (c - T == 0) then c - T - s.length - 1
     else if κ == kX' P false (c - T == 0) then n + 3 + (c - T - s.length - 1)
     else n + 1)
  else cst n (κ == P.kB)

/-- gate of row `t ≥ 1`, cell `c`, local index `l`, at wire `w` -/
def blk (n W t c l w : ℕ) : GT :=
  if l < 2 * N3 P then
    (if l % 2 == 0 then
      (0, (if c == 0 then cst n (l / 2 / (P.Kc * P.Kc) == P.kB)
           else entry P n W (t - 1) (c - 1) (l / 2 / (P.Kc * P.Kc))),
          entry P n W (t - 1) c (l / 2 / P.Kc % P.Kc))
     else
      (0, w - 1, (if c + 1 == W then cst n (l / 2 % P.Kc == P.kB)
                  else entry P n W (t - 1) (c + 1) (l / 2 % P.Kc))))
  else
    (1, (if (l - 2 * N3 P) % N3 P == 0 then n + 1 else w - 1),
        (if P.rt.getD ((l - 2 * N3 P) % N3 P) 0 == (l - 2 * N3 P) / N3 P
         then w - l + 2 * ((l - 2 * N3 P) % N3 P) + 1 else n + 1))

def hdw (n T W c : ℕ) : ℕ := OB P n T W + 2 * P.Kc * c + P.Kc - 1
def trw (n T W c : ℕ) : ℕ := OB P n T W + 2 * P.Kc * c + 2 * P.Kc - 1

/-- head / target-symbol OR chains of the last row; `d = w - OB` -/
def og1 (n T W d w : ℕ) : GT :=
  if d % (2 * P.Kc) < P.Kc then
    (1, (if d % (2 * P.Kc) == 0 then n + 1 else w - 1),
        (if P.hd.getD (d % (2 * P.Kc)) false then entry P n W T (d / (2 * P.Kc)) (d % (2 * P.Kc))
         else n + 1))
  else
    (1, (if d % (2 * P.Kc) == P.Kc then n + 1 else w - 1),
        (if P.tr.getD (d % (2 * P.Kc) - P.Kc) false
         then entry P n W T (d / (2 * P.Kc)) (d % (2 * P.Kc) - P.Kc) else n + 1))

/-- output chains; `d = w - OB2` -/
def og2 (n T W d w : ℕ) : GT :=
  if d % (2 * W) % 2 == 0 then
    (0, hdw P n T W (d % (2 * W) / 2),
        if d % (2 * W) / 2 + d / (2 * W) < W then trw P n T W (d % (2 * W) / 2 + d / (2 * W)) else n + 1)
  else
    (1, (if d % (2 * W) / 2 == 0 then n + 1 else w - 2), w - 1)

def gateAt (s : List Bool) (n T W w : ℕ) : GT :=
  if w < n + 1 then (2, 0, 0)
  else if w < n + 2 then (0, 0, n)
  else if w < n + 3 then (2, n + 1, 0)
  else if w < 2 * n + 3 then (2, w - (n + 3), 0)
  else if w < R1 P n W then
    (0, src0 P s n T ((w - (2 * n + 3)) / P.Kc) ((w - (2 * n + 3)) % P.Kc),
        src0 P s n T ((w - (2 * n + 3)) / P.Kc) ((w - (2 * n + 3)) % P.Kc))
  else if w < OB P n T W then
    blk P n W ((w - R1 P n W) / (W * BB P) + 1) ((w - R1 P n W) % (W * BB P) / BB P)
      ((w - R1 P n W) % (W * BB P) % BB P) w
  else if w < OB2 P n T W then og1 P n T W (w - OB P n T W) w
  else og2 P n T W (w - OB2 P n T W) w

def outW (n T W j : ℕ) : ℕ := OB2 P n T W + 2 * W * j + 2 * (W - 1) + 1

def mkCT' (s : List Bool) (n T W : ℕ) : CT :=
  (n, (List.range (EN P n T W - n)).map (fun k => gateAt P s n T W (n + k)),
    (List.range n).map (fun j => outW P n T W j))

def mkCT (s : List Bool) (n : ℕ) : CT := mkCT' P s n (TT P s.length n) (WW P s.length n)

/-! ### arithmetic -/

theorem dm (a r Y : ℕ) (hr : r < Y) : (a * Y + r) / Y = a ∧ (a * Y + r) % Y = r := by
  have hY : 0 < Y := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hY, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem lt_mul_of_lt {c W B l : ℕ} (hc : c < W) (hl : l < B) : c * B + l < W * B := by
  have : (c + 1) * B ≤ W * B := Nat.mul_le_mul_right _ hc
  rw [Nat.add_mul] at this; omega

theorem kc_pos_N3 (hK : 1 ≤ P.Kc) : 1 ≤ N3 P := by
  unfold N3; exact Nat.one_le_iff_ne_zero.2 (by positivity)

theorem BB_pos (hK : 1 ≤ P.Kc) : 1 ≤ BB P := by unfold BB; have := kc_pos_N3 P hK; omega

theorem TT_pos (sl n : ℕ) : 1 ≤ TT P sl n := by
  unfold TT; have : 1 ≤ (sl + 1 + n) ^ P.kk := Nat.one_le_pow _ _ (by omega); omega

/-! ### the sections of `gateAt` -/

variable {P}

theorem gateAt_row0 (s : List Bool) (n T W c κ : ℕ) (hc : c < W) (hκ : κ < P.Kc) :
    gateAt P s n T W (2 * n + 3 + c * P.Kc + κ) = (0, src0 P s n T c κ, src0 P s n T c κ) := by
  have h1 := lt_mul_of_lt hc hκ
  have h2 := dm c κ P.Kc hκ
  unfold gateAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by unfold R1; omega)]
  rw [show 2 * n + 3 + c * P.Kc + κ - (2 * n + 3) = c * P.Kc + κ by omega, h2.1, h2.2]

theorem gateAt_blk (s : List Bool) (n T W t c l : ℕ) (ht : 1 ≤ t) (htT : t ≤ T) (hc : c < W)
    (hl : l < BB P) :
    gateAt P s n T W (R1 P n W + (t - 1) * (W * BB P) + c * BB P + l) =
      blk P n W t c l (R1 P n W + (t - 1) * (W * BB P) + c * BB P + l) := by
  have h1 := lt_mul_of_lt hc hl
  have h3 : (t - 1) * (W * BB P) + (W * BB P) ≤ T * (W * BB P) := by
    have := Nat.mul_le_mul_right (W * BB P) (show t - 1 + 1 ≤ T by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have h2 := dm (t - 1) (c * BB P + l) (W * BB P) h1
  have h4 := dm c l (BB P) hl
  unfold gateAt
  rw [if_neg (by unfold R1; omega), if_neg (by unfold R1; omega), if_neg (by unfold R1; omega),
    if_neg (by unfold R1; omega), if_neg (by omega), if_pos (by unfold OB; omega)]
  rw [show R1 P n W + (t - 1) * (W * BB P) + c * BB P + l - R1 P n W =
    (t - 1) * (W * BB P) + (c * BB P + l) by omega, h2.1, h2.2, h4.1, h4.2,
    show t - 1 + 1 = t by omega]

theorem gateAt_og1 (s : List Bool) (n T W c r : ℕ) (hc : c < W) (hr : r < 2 * P.Kc) :
    gateAt P s n T W (OB P n T W + c * (2 * P.Kc) + r) =
      og1 P n T W (c * (2 * P.Kc) + r) (OB P n T W + c * (2 * P.Kc) + r) := by
  have h1 := lt_mul_of_lt hc hr
  unfold gateAt
  rw [if_neg (by unfold OB R1; omega), if_neg (by unfold OB R1; omega), if_neg (by unfold OB R1; omega),
    if_neg (by unfold OB R1; omega), if_neg (by unfold OB R1; omega), if_neg (by omega),
    if_pos (by unfold OB2; rw [show 2 * P.Kc * W = W * (2 * P.Kc) by ring]; omega)]
  rw [show OB P n T W + c * (2 * P.Kc) + r - OB P n T W = c * (2 * P.Kc) + r by omega]

theorem gateAt_og2 (s : List Bool) (n T W j r : ℕ) (hj : j < n) (hr : r < 2 * W) :
    gateAt P s n T W (OB2 P n T W + j * (2 * W) + r) =
      og2 P n T W (j * (2 * W) + r) (OB2 P n T W + j * (2 * W) + r) := by
  unfold gateAt
  rw [if_neg (by unfold OB2 OB R1; omega), if_neg (by unfold OB2 OB R1; omega),
    if_neg (by unfold OB2 OB R1; omega), if_neg (by unfold OB2 OB R1; omega),
    if_neg (by unfold OB2 OB R1; omega), if_neg (by unfold OB2; omega), if_neg (by omega)]
  rw [show OB2 P n T W + j * (2 * W) + r - OB2 P n T W = j * (2 * W) + r by omega]

end

end ContiguousCake597.Approximate.MC


namespace ContiguousCake597.Approximate.MC
open Turing.MultiTapeTM

section
variable (P : TP) {α : Type} {input : α ↪ List Bool}

@[fun_prop] theorem cst_p {n : α → ℕ} {b : α → Bool}
    (hn : ComputableTidilyInPolyTime n input Turing.MultiTapeTM.encUnary) (hb : ComputableTidilyInPolyTime b input encBool) :
    ComputableTidilyInPolyTime (fun a => cst (n a) (b a)) input Turing.MultiTapeTM.encUnary := by
  unfold cst; fun_prop

@[fun_prop] theorem entry_p {n W t c κ : α → ℕ}
    (hn : ComputableTidilyInPolyTime n input Turing.MultiTapeTM.encUnary) (hW : ComputableTidilyInPolyTime W input Turing.MultiTapeTM.encUnary)
    (ht : ComputableTidilyInPolyTime t input Turing.MultiTapeTM.encUnary) (hc : ComputableTidilyInPolyTime c input Turing.MultiTapeTM.encUnary)
    (hκ : ComputableTidilyInPolyTime κ input Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun a => entry P (n a) (W a) (t a) (c a) (κ a)) input Turing.MultiTapeTM.encUnary := by
  unfold entry R1 BB N3; fun_prop

@[fun_prop] theorem kS'_p {b h : α → Bool}
    (hb : ComputableTidilyInPolyTime b input encBool) (hh : ComputableTidilyInPolyTime h input encBool) :
    ComputableTidilyInPolyTime (fun a => kS' P (b a) (h a)) input Turing.MultiTapeTM.encUnary := by
  unfold kS'; fun_prop

@[fun_prop] theorem kSep'_p {h : α → Bool} (hh : ComputableTidilyInPolyTime h input encBool) :
    ComputableTidilyInPolyTime (fun a => kSep' P (h a)) input Turing.MultiTapeTM.encUnary := by
  unfold kSep'; fun_prop

@[fun_prop] theorem kX'_p {b h : α → Bool}
    (hb : ComputableTidilyInPolyTime b input encBool) (hh : ComputableTidilyInPolyTime h input encBool) :
    ComputableTidilyInPolyTime (fun a => kX' P (b a) (h a)) input Turing.MultiTapeTM.encUnary := by
  unfold kX'; fun_prop

@[fun_prop] theorem src0_p {s : α → List Bool} {n T c κ : α → ℕ}
    (hs : ComputableTidilyInPolyTime s input encBits) (hn : ComputableTidilyInPolyTime n input Turing.MultiTapeTM.encUnary)
    (hT : ComputableTidilyInPolyTime T input Turing.MultiTapeTM.encUnary) (hc : ComputableTidilyInPolyTime c input Turing.MultiTapeTM.encUnary)
    (hκ : ComputableTidilyInPolyTime κ input Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun a => src0 P (s a) (n a) (T a) (c a) (κ a)) input Turing.MultiTapeTM.encUnary := by
  unfold src0; fun_prop

@[fun_prop] theorem blk_p {n W t c l w : α → ℕ}
    (hn : ComputableTidilyInPolyTime n input Turing.MultiTapeTM.encUnary) (hW : ComputableTidilyInPolyTime W input Turing.MultiTapeTM.encUnary)
    (ht : ComputableTidilyInPolyTime t input Turing.MultiTapeTM.encUnary) (hc : ComputableTidilyInPolyTime c input Turing.MultiTapeTM.encUnary)
    (hl : ComputableTidilyInPolyTime l input Turing.MultiTapeTM.encUnary) (hw : ComputableTidilyInPolyTime w input Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun a => blk P (n a) (W a) (t a) (c a) (l a) (w a)) input encGU := by
  unfold blk N3; fun_prop

@[fun_prop] theorem hdw_p {n T W c : α → ℕ}
    (hn : ComputableTidilyInPolyTime n input Turing.MultiTapeTM.encUnary) (hT : ComputableTidilyInPolyTime T input Turing.MultiTapeTM.encUnary)
    (hW : ComputableTidilyInPolyTime W input Turing.MultiTapeTM.encUnary) (hc : ComputableTidilyInPolyTime c input Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun a => hdw P (n a) (T a) (W a) (c a)) input Turing.MultiTapeTM.encUnary := by
  unfold hdw OB R1 BB N3; fun_prop

@[fun_prop] theorem trw_p {n T W c : α → ℕ}
    (hn : ComputableTidilyInPolyTime n input Turing.MultiTapeTM.encUnary) (hT : ComputableTidilyInPolyTime T input Turing.MultiTapeTM.encUnary)
    (hW : ComputableTidilyInPolyTime W input Turing.MultiTapeTM.encUnary) (hc : ComputableTidilyInPolyTime c input Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun a => trw P (n a) (T a) (W a) (c a)) input Turing.MultiTapeTM.encUnary := by
  unfold trw OB R1 BB N3; fun_prop

@[fun_prop] theorem og1_p {n T W d w : α → ℕ}
    (hn : ComputableTidilyInPolyTime n input Turing.MultiTapeTM.encUnary) (hT : ComputableTidilyInPolyTime T input Turing.MultiTapeTM.encUnary)
    (hW : ComputableTidilyInPolyTime W input Turing.MultiTapeTM.encUnary) (hd : ComputableTidilyInPolyTime d input Turing.MultiTapeTM.encUnary)
    (hw : ComputableTidilyInPolyTime w input Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun a => og1 P (n a) (T a) (W a) (d a) (w a)) input encGU := by
  unfold og1; fun_prop

@[fun_prop] theorem og2_p {n T W d w : α → ℕ}
    (hn : ComputableTidilyInPolyTime n input Turing.MultiTapeTM.encUnary) (hT : ComputableTidilyInPolyTime T input Turing.MultiTapeTM.encUnary)
    (hW : ComputableTidilyInPolyTime W input Turing.MultiTapeTM.encUnary) (hd : ComputableTidilyInPolyTime d input Turing.MultiTapeTM.encUnary)
    (hw : ComputableTidilyInPolyTime w input Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun a => og2 P (n a) (T a) (W a) (d a) (w a)) input encGU := by
  unfold og2; fun_prop

@[fun_prop] theorem gateAt_p {s : α → List Bool} {n T W w : α → ℕ}
    (hs : ComputableTidilyInPolyTime s input encBits) (hn : ComputableTidilyInPolyTime n input Turing.MultiTapeTM.encUnary)
    (hT : ComputableTidilyInPolyTime T input Turing.MultiTapeTM.encUnary)
    (hW : ComputableTidilyInPolyTime W input Turing.MultiTapeTM.encUnary) (hw : ComputableTidilyInPolyTime w input Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun a => gateAt P (s a) (n a) (T a) (W a) (w a)) input encGU := by
  unfold gateAt OB2 OB R1 BB N3; fun_prop

end

section
variable (P : TP)

theorem TT_p : ComputableTidilyInPolyTime (fun q : List Bool × ℕ => TT P q.1.length q.2)
    (encPair encBits Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary := by
  unfold TT; fun_prop

theorem WW_p : ComputableTidilyInPolyTime (fun q : List Bool × ℕ => WW P q.1.length q.2)
    (encPair encBits Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary := by
  have := TT_p P
  unfold WW; fun_prop

theorem mkCT_poly : ComputableTidilyInPolyTime (fun q : List Bool × ℕ => mkCT P q.1 q.2)
    (encPair encBits Turing.MultiTapeTM.encUnary) encCT := by
  have hT := TT_p P
  have hW := WW_p P
  unfold mkCT mkCT'
  refine (ComputableTidilyInPolyTime.unary_to_binary.comp (g := fun q : List Bool × ℕ => q.2) (by fun_prop)).prod
    (ComputableTidilyInPolyTime.prod ?_ ?_)
  · refine ComputableTidilyInPolyTime.mapWithInput (by unfold EN OB2 OB R1 BB N3; fun_prop) ?_
    refine gu_gt.comp (f := fun g : GT => g)
      (g := fun p : (List Bool × ℕ) × ℕ => gateAt P p.1.1 p.1.2 (TT P p.1.1.length p.1.2) (WW P p.1.1.length p.1.2)
        (p.1.2 + p.2)) ?_
    have hT' : ComputableTidilyInPolyTime (fun p : (List Bool × ℕ) × ℕ => TT P p.1.1.length p.1.2)
        (encPair (encPair encBits Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary := hT.comp (by fun_prop)
    have hW' : ComputableTidilyInPolyTime (fun p : (List Bool × ℕ) × ℕ => WW P p.1.1.length p.1.2)
        (encPair (encPair encBits Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary := hW.comp (by fun_prop)
    fun_prop
  · refine ComputableTidilyInPolyTime.mapWithInput (by fun_prop) ?_
    refine ComputableTidilyInPolyTime.unary_to_binary.comp
      (g := fun p : (List Bool × ℕ) × ℕ => outW P p.1.2 (TT P p.1.1.length p.1.2) (WW P p.1.1.length p.1.2) p.2) ?_
    have hT' : ComputableTidilyInPolyTime (fun p : (List Bool × ℕ) × ℕ => TT P p.1.1.length p.1.2)
        (encPair (encPair encBits Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary := hT.comp (by fun_prop)
    have hW' : ComputableTidilyInPolyTime (fun p : (List Bool × ℕ) × ℕ => WW P p.1.1.length p.1.2)
        (encPair (encPair encBits Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary := hW.comp (by fun_prop)
    unfold outW OB2 OB R1 BB N3; fun_prop

attribute [local irreducible] mkCT pCirc in
theorem H_poly (P1 P2 : TP) : ComputableInPolyTime
    (fun q : List Bool × List Bool => pCirc (mkCT P1 q.1 q.2.length) ++ pCirc (mkCT P2 q.1 q.2.length))
    (encPair encBits encBits) encBits := by
  refine .of_tidy ?_
  have h1 : ComputableTidilyInPolyTime (fun q : List Bool × ℕ => pCirc (mkCT P1 q.1 q.2))
      (encPair encBits Turing.MultiTapeTM.encUnary) encBits :=
    pCirc_poly.comp (f := pCirc) (g := fun q : List Bool × ℕ => mkCT P1 q.1 q.2) (mkCT_poly P1)
  have h2 : ComputableTidilyInPolyTime (fun q : List Bool × ℕ => pCirc (mkCT P2 q.1 q.2))
      (encPair encBits Turing.MultiTapeTM.encUnary) encBits :=
    pCirc_poly.comp (f := pCirc) (g := fun q : List Bool × ℕ => mkCT P2 q.1 q.2) (mkCT_poly P2)
  have hq : ComputableTidilyInPolyTime (fun q : List Bool × List Bool => (q.1, q.2.length))
      (encPair encBits encBits) (encPair encBits Turing.MultiTapeTM.encUnary) := by fun_prop
  exact ComputableTidilyInPolyTime.bitsAppend
    (h1.comp (f := fun q : List Bool × ℕ => pCirc (mkCT P1 q.1 q.2)) (g := fun q : List Bool × List Bool => (q.1, q.2.length)) hq)
    (h2.comp (f := fun q : List Bool × ℕ => pCirc (mkCT P2 q.1 q.2)) (g := fun q : List Bool × List Bool => (q.1, q.2.length)) hq)
end

end ContiguousCake597.Approximate.MC


namespace ContiguousCake597.Approximate.MC
open ConstrSOSP

theorem dec (A X Y w : ℕ) (hY : 0 < Y) (h1 : A ≤ w) (h2 : w < A + X * Y) :
    ∃ c r, c < X ∧ r < Y ∧ w = A + c * Y + r := by
  refine ⟨(w - A) / Y, (w - A) % Y, ?_, Nat.mod_lt _ hY, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul hY).2 (by omega)
  · have := Nat.div_add_mod' (w - A) Y; omega

theorem toGate_reads (w : ℕ) (g : GT) (h1 : g.2.1 < w) (h2 : g.2.2 < w) : gReads w (toGate g) := by
  unfold toGate; split_ifs <;> simp [gReads, h1, h2]

section
variable {P : TP}

theorem cst_lt (n : ℕ) (b : Bool) : cst n b < 2 * n + 3 := by unfold cst; split_ifs <;> omega

theorem src0_lt (s : List Bool) (n T c κ : ℕ) : src0 P s n T c κ < 2 * n + 3 := by
  have := cst_lt n (κ == P.kB)
  unfold src0
  split_ifs <;> (try simp only [beq_iff_eq] at *) <;> first | exact cst_lt _ _ | omega

theorem entry_lt (hK : 1 ≤ P.Kc) (n W t c κ : ℕ) (hc : c < W) (hκ : κ < P.Kc) :
    entry P n W t c κ < R1 P n W + t * (W * BB P) := by
  unfold entry
  split_ifs with ht
  · have : t = 0 := by simpa using ht
    subst this
    have := lt_mul_of_lt hc hκ
    unfold R1; omega
  · have ht : t ≠ 0 := by simpa using ht
    have hN := kc_pos_N3 P hK
    have h1 : 2 * N3 P + κ * N3 P + (N3 P - 1) < BB P := by
      have : (κ + 1) * N3 P ≤ P.Kc * N3 P := Nat.mul_le_mul_right _ hκ
      unfold BB; rw [Nat.add_mul] at this; omega
    have h2 := lt_mul_of_lt hc h1
    have h3 : t * (W * BB P) = (t - 1) * (W * BB P) + W * BB P := by
      conv_lhs => rw [show t = t - 1 + 1 by omega]
      rw [Nat.add_mul, Nat.one_mul]
    omega

theorem div_lt_kc (hK : 1 ≤ P.Kc) (l : ℕ) (hl : l < 2 * N3 P) : l / 2 / (P.Kc * P.Kc) < P.Kc := by
  apply (Nat.div_lt_iff_lt_mul (by positivity)).2
  unfold N3 at hl
  have : l / 2 < P.Kc * P.Kc * P.Kc := by omega
  rw [Nat.mul_comm]; exact this

theorem blk_lt (hK : 1 ≤ P.Kc) (n W t c l : ℕ) (ht : 1 ≤ t) (hc : c < W) (hl : l < BB P) :
    (blk P n W t c l (R1 P n W + (t - 1) * (W * BB P) + c * BB P + l)).2.1 <
        R1 P n W + (t - 1) * (W * BB P) + c * BB P + l ∧
    (blk P n W t c l (R1 P n W + (t - 1) * (W * BB P) + c * BB P + l)).2.2 <
        R1 P n W + (t - 1) * (W * BB P) + c * BB P + l := by
  have hN := kc_pos_N3 P hK
  have hR : 2 * n + 3 ≤ R1 P n W := by unfold R1; omega
  have hc1 := cst_lt n (l / 2 / (P.Kc * P.Kc) == P.kB)
  have hc2 := cst_lt n (l / 2 % P.Kc == P.kB)
  have he2 := entry_lt hK n W (t - 1) c (l / 2 / P.Kc % P.Kc) hc (Nat.mod_lt _ (by omega))
  have he1 : l < 2 * N3 P → entry P n W (t - 1) (c - 1) (l / 2 / (P.Kc * P.Kc)) <
      R1 P n W + (t - 1) * (W * BB P) := fun h => entry_lt hK n W (t - 1) (c - 1) _ (by omega) (div_lt_kc hK l h)
  have he3 : c + 1 < W → entry P n W (t - 1) (c + 1) (l / 2 % P.Kc) < R1 P n W + (t - 1) * (W * BB P) :=
    fun h => entry_lt hK n W (t - 1) (c + 1) _ h (Nat.mod_lt _ (by omega))
  have hj := Nat.mod_lt (l - 2 * N3 P) (show 0 < N3 P by omega)
  unfold blk
  split_ifs <;> (try simp only [beq_iff_eq] at *) <;> constructor <;> omega

theorem og1_lt (hK : 1 ≤ P.Kc) (n T W c r : ℕ) (hT : 1 ≤ T) (hc : c < W) (hr : r < 2 * P.Kc) :
    (og1 P n T W (c * (2 * P.Kc) + r) (OB P n T W + c * (2 * P.Kc) + r)).2.1 <
        OB P n T W + c * (2 * P.Kc) + r ∧
    (og1 P n T W (c * (2 * P.Kc) + r) (OB P n T W + c * (2 * P.Kc) + r)).2.2 <
        OB P n T W + c * (2 * P.Kc) + r := by
  have h2 := dm c r (2 * P.Kc) hr
  have hR : n + 2 < OB P n T W := by unfold OB R1; omega
  have he1 : r < P.Kc → entry P n W T c r < R1 P n W + T * (W * BB P) := fun h => entry_lt hK n W T c r hc h
  have he2 : P.Kc ≤ r → entry P n W T c (r - P.Kc) < R1 P n W + T * (W * BB P) :=
    fun h => entry_lt hK n W T c (r - P.Kc) hc (by omega)
  unfold og1
  rw [h2.1, h2.2]
  split_ifs <;> (try simp only [beq_iff_eq] at *) <;> constructor <;> unfold OB at * <;> omega

theorem og2_lt (hK : 1 ≤ P.Kc) (n T W j r : ℕ) (hr : r < 2 * W) :
    (og2 P n T W (j * (2 * W) + r) (OB2 P n T W + j * (2 * W) + r)).2.1 <
        OB2 P n T W + j * (2 * W) + r ∧
    (og2 P n T W (j * (2 * W) + r) (OB2 P n T W + j * (2 * W) + r)).2.2 <
        OB2 P n T W + j * (2 * W) + r := by
  have h2 := dm j r (2 * W) hr
  have hR : n + 2 < OB2 P n T W := by unfold OB2 OB R1; omega
  have hc : r / 2 < W := by omega
  have hh : ∀ c, c < W → 2 * P.Kc * c + 2 * P.Kc - 1 < 2 * P.Kc * W := by
    intro c hc
    have : 2 * P.Kc * (c + 1) ≤ 2 * P.Kc * W := Nat.mul_le_mul_left _ hc
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  have hd := hh _ hc
  have ht : r / 2 + j < W → 2 * P.Kc * (r / 2 + j) + 2 * P.Kc - 1 < 2 * P.Kc * W := fun h => hh _ h
  unfold og2
  rw [h2.1, h2.2]
  split_ifs <;> (try simp only [beq_iff_eq] at *) <;> constructor <;> simp only [hdw, trw, OB2] at * <;> omega

/-- every gate reads earlier wires -/
theorem gateAt_reads (hK : 1 ≤ P.Kc) (s : List Bool) (n T W w : ℕ) (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hw1 : n ≤ w) (hw2 : w < EN P n T W) :
    (gateAt P s n T W w).2.1 < w ∧ (gateAt P s n T W w).2.2 < w := by
  have hB := BB_pos P hK
  by_cases s1 : w < 2 * n + 3
  · unfold gateAt
    split_ifs <;> simp only <;> omega
  by_cases s2 : w < R1 P n W
  · obtain ⟨c, κ, hc, hκ, rfl⟩ := dec (2 * n + 3) W P.Kc w (by omega) (by omega) (by unfold R1 at s2; linarith)
    rw [gateAt_row0 s n T W c κ hc hκ]
    have := src0_lt (P := P) s n T c κ
    simp only; omega
  by_cases s3 : w < OB P n T W
  · have hW : 0 < W := by
      rcases Nat.eq_zero_or_pos W with h | h
      · subst h; simp [OB] at s3; omega
      · exact h
    obtain ⟨q, r, hq, hr, rfl⟩ := dec (R1 P n W) T (W * BB P) w
      (Nat.mul_pos hW (by omega)) (by omega) (by unfold OB at s3; exact s3)
    obtain ⟨c, l, hc, hl, hr'⟩ := dec 0 W (BB P) r (by omega) (by omega) (by simpa using hr)
    have e : R1 P n W + q * (W * BB P) + r = R1 P n W + (q + 1 - 1) * (W * BB P) + c * BB P + l := by
      rw [hr']; simp; omega
    rw [e, gateAt_blk s n T W (q + 1) c l (by omega) (by omega) hc hl]
    exact blk_lt hK n W (q + 1) c l (by omega) hc hl
  by_cases s4 : w < OB2 P n T W
  · have hW : 0 < W := by
      rcases Nat.eq_zero_or_pos W with h | h
      · subst h; unfold OB2 at s4; simp at s4; omega
      · exact h
    obtain ⟨c, r, hc, hr, rfl⟩ := dec (OB P n T W) W (2 * P.Kc) w (by omega) (by omega)
      (by unfold OB2 at s4; rw [show 2 * P.Kc * W = W * (2 * P.Kc) by ring] at s4; exact s4)
    rw [gateAt_og1 s n T W c r hc hr]
    exact og1_lt hK n T W c r hT hc hr
  · have hW : 0 < W := by
      rcases Nat.eq_zero_or_pos W with h | h
      · subst h; unfold EN at hw2; simp at hw2; omega
      · exact h
    obtain ⟨j, r, hj, hr, rfl⟩ := dec (OB2 P n T W) n (2 * W) w (by omega) (by omega)
      (by unfold EN at hw2; rw [show 2 * W * n = n * (2 * W) by ring] at hw2; exact hw2)
    rw [gateAt_og2 s n T W j r hj hr]
    exact og2_lt hK n T W j r hr

theorem outW_lt (n T W j : ℕ) (hW : 1 ≤ W) (hj : j < n) : outW P n T W j < EN P n T W := by
  unfold outW EN
  have : 2 * W * (j + 1) ≤ 2 * W * n := Nat.mul_le_mul_left _ hj
  rw [Nat.mul_add, Nat.mul_one] at this; omega

theorem EN_ge (n T W : ℕ) : 2 * n + 3 ≤ EN P n T W := by unfold EN OB2 OB R1; omega

theorem mkCT_WF (hK : 1 ≤ P.Kc) (s : List Bool) (n : ℕ) (hn : 1 ≤ n) : (toCirc (mkCT P s n)).WF := by
  have hT := TT_pos P s.length n
  have hW : 1 ≤ WW P s.length n := by unfold WW; omega
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hk' : k < EN P n (TT P s.length n) (WW P s.length n) - n := by
      simpa [toCirc, mkCT, mkCT'] using hk
    simp only [toCirc, mkCT, mkCT', List.getElem_map, List.getElem_range]
    have h := gateAt_reads hK s n (TT P s.length n) (WW P s.length n) (n + k) hn hT (by omega) (by omega)
    have h2 := toGate_reads (n + k) _ h.1 h.2
    revert h2
    cases toGate (gateAt P s n (TT P s.length n) (WW P s.length n) (n + k)) <;> simp [gReads]
  · simp [toCirc, mkCT, mkCT']
  · intro o ho
    simp only [toCirc, mkCT, mkCT', List.mem_map, List.mem_range] at ho
    obtain ⟨j, hj, rfl⟩ := ho
    simp only [toCirc, mkCT, mkCT', List.length_map, List.length_range]
    have := outW_lt (P := P) n (TT P s.length n) (WW P s.length n) j hW hj
    have := EN_ge (P := P) n (TT P s.length n) (WW P s.length n)
    omega

end

end ContiguousCake597.Approximate.MC


namespace ContiguousCake597.Approximate.MC
open ConstrSOSP

section
variable (P : TP) (s x : List Bool)

/-- wire values of the compiled circuit on input `x` -/
def Vf (i : ℕ) : Bool := (wires (toCirc (mkCT P s x.length)).gates x).getD i false

theorem gval0 (V : ℕ → Bool) (i j : ℕ) : gval V (toGate (0, i, j)) = (V i && V j) := by
  simp [toGate, gval]
theorem gval1 (V : ℕ → Bool) (i j : ℕ) : gval V (toGate (1, i, j)) = (V i || V j) := by
  simp [toGate, gval]
theorem gval2 (V : ℕ → Bool) (i j : ℕ) : gval V (toGate (2, i, j)) = !(V i) := by
  simp [toGate, gval]

variable {P s x}

theorem Vf_gate (hK : 1 ≤ P.Kc) (hn : 1 ≤ x.length) (w : ℕ) (hw1 : x.length ≤ w)
    (hw2 : w < EN P x.length (TT P s.length x.length) (WW P s.length x.length)) :
    Vf P s x w = gval (Vf P s x)
      (toGate (gateAt P s x.length (TT P s.length x.length) (WW P s.length x.length) w)) := by
  have hT := TT_pos P s.length x.length
  obtain ⟨k, rfl⟩ : ∃ k, w = x.length + k := ⟨w - x.length, by omega⟩
  have hk : k < (toCirc (mkCT P s x.length)).gates.length := by
    simp [toCirc, mkCT, mkCT']; omega
  have hg : (toCirc (mkCT P s x.length)).gates[k] =
      toGate (gateAt P s x.length (TT P s.length x.length) (WW P s.length x.length) (x.length + k)) := by
    simp [toCirc, mkCT, mkCT']
  have h := gateAt_reads hK s x.length (TT P s.length x.length) (WW P s.length x.length) (x.length + k)
    hn hT (by omega) hw2
  have hr := toGate_reads (x.length + k) _ h.1 h.2
  rw [← hg] at hr ⊢
  exact wires_gate _ x k hk hr

theorem Vf_input (j : ℕ) (hj : j < x.length) : Vf P s x j = x.getD j false :=
  wires_input _ x j hj

theorem EN_big (n T W : ℕ) : 2 * n + 3 ≤ EN P n T W := EN_ge n T W

theorem Vf_F (hK : 1 ≤ P.Kc) (hn : 1 ≤ x.length) : Vf P s x (x.length + 1) = false := by
  have := EN_big (P := P) x.length (TT P s.length x.length) (WW P s.length x.length)
  rw [Vf_gate hK hn _ (by omega) (by omega)]
  have e : gateAt P s x.length (TT P s.length x.length) (WW P s.length x.length) (x.length + 1) =
      (0, 0, x.length) := by unfold gateAt; simp
  rw [e, gval0, Vf_gate hK hn x.length le_rfl (by omega)]
  have e2 : gateAt P s x.length (TT P s.length x.length) (WW P s.length x.length) x.length = (2, 0, 0) := by
    unfold gateAt; simp
  rw [e2, gval2]; cases Vf P s x 0 <;> rfl

theorem Vf_Tr (hK : 1 ≤ P.Kc) (hn : 1 ≤ x.length) : Vf P s x (x.length + 2) = true := by
  have := EN_big (P := P) x.length (TT P s.length x.length) (WW P s.length x.length)
  rw [Vf_gate hK hn _ (by omega) (by omega)]
  have e : gateAt P s x.length (TT P s.length x.length) (WW P s.length x.length) (x.length + 2) =
      (2, x.length + 1, 0) := by unfold gateAt; simp
  rw [e, gval2, Vf_F hK hn]; rfl

theorem Vf_cst (hK : 1 ≤ P.Kc) (hn : 1 ≤ x.length) (b : Bool) : Vf P s x (cst x.length b) = b := by
  unfold cst; cases b
  · exact Vf_F hK hn
  · exact Vf_Tr hK hn

theorem Vf_neg (hK : 1 ≤ P.Kc) (hn : 1 ≤ x.length) (j : ℕ) (hj : j < x.length) :
    Vf P s x (x.length + 3 + j) = !(x.getD j false) := by
  have := EN_big (P := P) x.length (TT P s.length x.length) (WW P s.length x.length)
  rw [Vf_gate hK hn _ (by omega) (by omega)]
  have e : gateAt P s x.length (TT P s.length x.length) (WW P s.length x.length) (x.length + 3 + j) =
      (2, j, 0) := by
    unfold gateAt
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 2; omega
  rw [e, gval2, Vf_input j hj]

theorem Vf_gate' (hK : 1 ≤ P.Kc) (n T W : ℕ) (hnx : x.length = n) (hTd : TT P s.length n = T)
    (hWd : WW P s.length n = W) (hn : 1 ≤ n) (w : ℕ) (hw1 : n ≤ w) (hw2 : w < EN P n T W) :
    Vf P s x w = gval (Vf P s x) (toGate (gateAt P s n T W w)) := by
  subst hnx hTd hWd; exact Vf_gate hK hn w hw1 hw2

theorem Vf_cst' (hK : 1 ≤ P.Kc) (n : ℕ) (hnx : x.length = n) (hn : 1 ≤ n) (b : Bool) :
    Vf P s x (cst n b) = b := by subst hnx; exact Vf_cst hK hn b

theorem Vf_F' (hK : 1 ≤ P.Kc) (n : ℕ) (hnx : x.length = n) (hn : 1 ≤ n) :
    Vf P s x (n + 1) = false := by subst hnx; exact Vf_F hK hn

end

theorem getD_inj {K : Type} {ks : List K} (hks : ks.Nodup) (d : K) {i j : ℕ} (hi : i < ks.length)
    (hj : j < ks.length) : ks.getD i d = ks.getD j d ↔ i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  exact hks.getElem_inj_iff

theorem getD_of_mem {K : Type} {ks : List K} (d v : K) (hv : v ∈ ks) : ∃ i < ks.length, ks.getD i d = v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  exact ⟨i, hi, List.getD_eq_getElem _ _ hi⟩

theorem getD_mem {K : Type} {ks : List K} (d : K) {i : ℕ} (hi : i < ks.length) : ks.getD i d ∈ ks := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

open Classical in
/-- hypotheses describing the intended contents of the tableau rows -/
structure RowHyp (P : TP) (s x : List Bool) (K : Type) where
  ks : List K
  dK : K
  nodup : ks.Nodup
  len : ks.length = P.Kc
  ρ : K → K → K → K
  kB_lt : P.kB < P.Kc
  rt_lt : ∀ i < N3 P, P.rt.getD i 0 < P.Kc
  rt_eq : ∀ i < N3 P, ks.getD (P.rt.getD i 0) dK =
    ρ (ks.getD (i / (P.Kc * P.Kc)) dK) (ks.getD (i / P.Kc % P.Kc) dK) (ks.getD (i % P.Kc) dK)
  cell : ℕ → ℕ → K
  mem : ∀ t c, cell t c ∈ ks
  step : ∀ t < TT P s.length x.length, ∀ c < WW P s.length x.length,
    cell (t + 1) c = ρ (if c = 0 then ks.getD P.kB dK else cell t (c - 1)) (cell t c)
      (if c + 1 = WW P s.length x.length then ks.getD P.kB dK else cell t (c + 1))
  row0 : ∀ c < WW P s.length x.length, ∀ κ < P.Kc,
    Vf P s x (src0 P s x.length (TT P s.length x.length) c κ) = decide (ks.getD κ dK = cell 0 c)

section rows
open Classical
variable {P : TP} {s x : List Bool} {K : Type}

theorem decode3 (Kc a b e : ℕ) (ha : a < Kc) (hb : b < Kc) (he : e < Kc) :
    ((a * Kc + b) * Kc + e) / (Kc * Kc) = a ∧ ((a * Kc + b) * Kc + e) / Kc % Kc = b ∧
      ((a * Kc + b) * Kc + e) % Kc = e ∧ (a * Kc + b) * Kc + e < Kc * Kc * Kc := by
  have hK : 0 < Kc := by omega
  have h1 : (a * Kc + b) * Kc + e = a * (Kc * Kc) + (b * Kc + e) := by ring
  have h2 : b * Kc + e < Kc * Kc := lt_mul_of_lt hb he
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; exact (dm a _ _ h2).1
  · rw [(dm (a * Kc + b) e Kc he).1, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  · exact (dm (a * Kc + b) e Kc he).2
  · rw [h1]
    have := Nat.mul_le_mul_right (Kc * Kc) (show a + 1 ≤ Kc by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    have e : Kc * Kc * Kc = Kc * (Kc * Kc) := by ring
    omega

/-- the main row invariant -/
theorem rows (H : RowHyp P s x K) (hK : 1 ≤ P.Kc) (hn : 1 ≤ x.length) :
    ∀ t ≤ TT P s.length x.length, ∀ c < WW P s.length x.length, ∀ κ < P.Kc,
      Vf P s x (entry P x.length (WW P s.length x.length) t c κ) = decide (H.ks.getD κ H.dK = H.cell t c) := by
  obtain ⟨n, hnx⟩ : ∃ n, x.length = n := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T, TT P s.length n = T := ⟨_, rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W, WW P s.length n = W := ⟨_, rfl⟩
  have hstep := H.step
  have hrow0 := H.row0
  rw [hnx, hTd, hWd] at hstep hrow0
  rw [hnx, hTd, hWd]
  rw [hnx] at hn
  have hT1 : 1 ≤ T := hTd ▸ TT_pos P _ _
  have hN := kc_pos_N3 P hK
  have hB := BB_pos P hK
  intro t
  induction t with
  | zero =>
    intro _ c hc κ hκ
    have e : entry P n W 0 c κ = 2 * n + 3 + c * P.Kc + κ := by simp [entry]
    rw [e, Vf_gate' hK n T W hnx hTd hWd hn _ (by omega)
      (by have := lt_mul_of_lt hc hκ; unfold EN OB2 OB R1; omega), gateAt_row0 s n T W c κ hc hκ, gval0,
      Bool.and_self]
    exact hrow0 c hc κ hκ
  | succ t ih =>
    intro htT c hc κ hκ
    have IH := ih (by omega)
    set cur := R1 P n W + (t + 1 - 1) * (W * BB P) + c * BB P with hcur
    have hEN : ∀ l, l < BB P → cur + l < EN P n T W := by
      intro l hl
      have h1 := lt_mul_of_lt hc hl
      have h3 : (t + 1 - 1) * (W * BB P) + (W * BB P) ≤ T * (W * BB P) := by
        have := Nat.mul_le_mul_right (W * BB P) (show t + 1 - 1 + 1 ≤ T by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; exact this
      unfold EN OB2 OB; omega
    have hge : ∀ l, n ≤ cur + l := by intro l; simp only [hcur, R1]; omega
    have hblk : ∀ l, l < BB P → Vf P s x (cur + l) = gval (Vf P s x) (toGate (blk P n W (t + 1) c l (cur + l))) := by
      intro l hl
      rw [Vf_gate' hK n T W hnx hTd hWd hn _ (hge l) (hEN l hl), hcur, gateAt_blk s n T W (t + 1) c l (by omega) htT hc hl]
    -- neighbour cells (with blanks at the edges)
    let Lc : K := if c = 0 then H.ks.getD P.kB H.dK else H.cell t (c - 1)
    let Rc : K := if c + 1 = W then H.ks.getD P.kB H.dK else H.cell t (c + 1)
    have hlen := H.len
    have hLmem : Lc ∈ H.ks := by
      simp only [Lc]; split_ifs
      · exact getD_mem _ (by rw [hlen]; exact H.kB_lt)
      · exact H.mem _ _
    have hRmem : Rc ∈ H.ks := by
      simp only [Rc]; split_ifs
      · exact getD_mem _ (by rw [hlen]; exact H.kB_lt)
      · exact H.mem _ _
    -- products
    have hprod : ∀ i < N3 P, Vf P s x (cur + (2 * i + 1)) =
        (decide (H.ks.getD (i / (P.Kc * P.Kc)) H.dK = Lc) && decide (H.ks.getD (i / P.Kc % P.Kc) H.dK = H.cell t c) &&
          decide (H.ks.getD (i % P.Kc) H.dK = Rc)) := by
      intro i hi
      have hl1 : 2 * i + 1 < BB P := by simp only [BB]; omega
      have ha : i / (P.Kc * P.Kc) < P.Kc := div_lt_kc hK (2 * i) (by omega) |>.trans_eq' (by
        rw [show 2 * i / 2 = i by omega])
      have hb : i / P.Kc % P.Kc < P.Kc := Nat.mod_lt _ (by omega)
      have he : i % P.Kc < P.Kc := Nat.mod_lt _ (by omega)
      rw [hblk _ hl1]
      unfold blk
      rw [if_pos (by omega), if_neg (by simp <;> omega), gval0,
        show cur + (2 * i + 1) - 1 = cur + 2 * i by omega,
        show (2 * i + 1) / 2 = i by omega]
      rw [hblk _ (by omega)]
      unfold blk
      rw [if_pos (by omega), if_pos (by simp <;> omega), gval0, show 2 * i / 2 = i by omega]
      congr 1
      · congr 1
        · simp only [Lc]
          by_cases hc0 : c = 0
          · simp only [hc0, beq_self_eq_true, if_true, Vf_cst' hK n hnx hn]
            rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff,
              getD_inj H.nodup H.dK (by rw [hlen]; exact ha) (by rw [hlen]; exact H.kB_lt)]
          · have hc0' : (c == 0) = false := by simp [hc0]
            simp only [hc0', hc0, if_false, Bool.false_eq_true]
            rw [show t + 1 - 1 = t by omega]
            exact IH (c - 1) (by omega) _ ha
        · rw [show t + 1 - 1 = t by omega]; exact IH c hc _ hb
      · simp only [Rc]
        by_cases hcW : c + 1 = W
        · simp only [hcW, beq_self_eq_true, if_true, Vf_cst' hK n hnx hn]
          rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff,
            getD_inj H.nodup H.dK (by rw [hlen]; exact he) (by rw [hlen]; exact H.kB_lt)]
        · have hcW' : (c + 1 == W) = false := by simp [hcW]
          simp only [hcW', hcW, if_false, Bool.false_eq_true]
          rw [show t + 1 - 1 = t by omega]
          exact IH (c + 1) (by omega) _ he
    -- OR chains
    have hchain : ∀ j < N3 P, Vf P s x (cur + (2 * N3 P + κ * N3 P + j)) =
        decide (∃ j' ≤ j, P.rt.getD j' 0 = κ ∧ Vf P s x (cur + (2 * j' + 1)) = true) := by
      intro j
      induction j with
      | zero =>
        intro hj
        have hl : 2 * N3 P + κ * N3 P + 0 < BB P := by
          have : (κ + 1) * N3 P ≤ P.Kc * N3 P := Nat.mul_le_mul_right _ hκ
          simp only [BB]; rw [Nat.add_mul] at this; omega
        rw [hblk _ hl]
        unfold blk
        have e1 : (2 * N3 P + κ * N3 P + 0 - 2 * N3 P) % N3 P = 0 := by
          rw [show 2 * N3 P + κ * N3 P + 0 - 2 * N3 P = κ * N3 P by omega]; simp
        have e2 : (2 * N3 P + κ * N3 P + 0 - 2 * N3 P) / N3 P = κ := by
          rw [show 2 * N3 P + κ * N3 P + 0 - 2 * N3 P = κ * N3 P by omega]
          exact Nat.mul_div_cancel _ (by omega)
        rw [if_neg (by omega), e1, e2, gval1]
        simp only [beq_self_eq_true, if_true, Vf_F' hK n hnx hn, Bool.false_or]
        rw [show cur + (2 * N3 P + κ * N3 P + 0) - (2 * N3 P + κ * N3 P + 0) + 2 * 0 + 1 = cur + (2 * 0 + 1) by omega]
        by_cases hr : P.rt.getD 0 0 = κ
        · have : (P.rt.getD 0 0 == κ) = true := by rw [beq_iff_eq]; exact hr
          rw [if_pos this, Bool.eq_iff_iff, decide_eq_true_iff]
          constructor
          · intro h; exact ⟨0, le_rfl, hr, h⟩
          · rintro ⟨j', hj', _, h2⟩
            obtain rfl : j' = 0 := by omega
            exact h2
        · have : ¬ (P.rt.getD 0 0 == κ) = true := by rw [beq_iff_eq]; exact hr
          rw [if_neg this, Vf_F' hK n hnx hn]
          symm; rw [decide_eq_false_iff_not]
          rintro ⟨j', hj', h1, _⟩
          obtain rfl : j' = 0 := by omega
          exact hr h1
      | succ j ihj =>
        intro hj
        have hl : 2 * N3 P + κ * N3 P + (j + 1) < BB P := by
          have : (κ + 1) * N3 P ≤ P.Kc * N3 P := Nat.mul_le_mul_right _ hκ
          simp only [BB]; rw [Nat.add_mul] at this; omega
        rw [hblk _ hl]
        unfold blk
        have e0 : 2 * N3 P + κ * N3 P + (j + 1) - 2 * N3 P = κ * N3 P + (j + 1) := by omega
        have e1 : (2 * N3 P + κ * N3 P + (j + 1) - 2 * N3 P) % N3 P = j + 1 := by
          rw [e0, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have e2 : (2 * N3 P + κ * N3 P + (j + 1) - 2 * N3 P) / N3 P = κ := by
          rw [e0, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
          simp
        rw [if_neg (by omega), e1, e2, gval1]
        have hne : (j + 1 == 0) = false := by simp
        simp only [hne, if_false, Bool.false_eq_true]
        rw [show cur + (2 * N3 P + κ * N3 P + (j + 1)) - 1 = cur + (2 * N3 P + κ * N3 P + j) by omega,
          ihj (by omega),
          show cur + (2 * N3 P + κ * N3 P + (j + 1)) - (2 * N3 P + κ * N3 P + (j + 1)) + 2 * (j + 1) + 1 =
            cur + (2 * (j + 1) + 1) by omega]
        by_cases hr : P.rt.getD (j + 1) 0 = κ
        · simp only [hr, beq_self_eq_true, if_true]
          rw [Bool.eq_iff_iff]
          simp only [Bool.or_eq_true, decide_eq_true_iff]
          constructor
          · rintro (⟨j', hj', h1, h2⟩ | h)
            · exact ⟨j', by omega, h1, h2⟩
            · exact ⟨j + 1, le_rfl, hr, h⟩
          · rintro ⟨j', hj', h1, h2⟩
            rcases Nat.lt_or_ge j' (j + 1) with h | h
            · exact Or.inl ⟨j', by omega, h1, h2⟩
            · obtain rfl : j' = j + 1 := by omega
              exact Or.inr h2
        · have : (P.rt.getD (j + 1) 0 == κ) = false := by rw [beq_eq_false_iff_ne]; exact hr
          simp only [this, if_false, Bool.false_eq_true, Vf_F' hK n hnx hn, Bool.or_false]
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_iff]
          constructor
          · rintro ⟨j', hj', h1, h2⟩; exact ⟨j', by omega, h1, h2⟩
          · rintro ⟨j', hj', h1, h2⟩
            rcases Nat.lt_or_ge j' (j + 1) with h | h
            · exact ⟨j', by omega, h1, h2⟩
            · obtain rfl : j' = j + 1 := by omega
              exact absurd h1 hr
    -- conclusion
    have hent : entry P n W (t + 1) c κ = cur + (2 * N3 P + κ * N3 P + (N3 P - 1)) := by
      simp only [entry, hcur]
      simp
      omega
    rw [hent, hchain (N3 P - 1) (by omega)]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    rw [hstep t (by omega) c hc]
    obtain ⟨iL, hiL, hL⟩ := getD_of_mem H.dK Lc hLmem
    obtain ⟨iM, hiM, hM⟩ := getD_of_mem H.dK (H.cell t c) (H.mem t c)
    obtain ⟨iR, hiR, hR⟩ := getD_of_mem H.dK Rc hRmem
    rw [hlen] at hiL hiM hiR
    constructor
    · rintro ⟨j', hj', h1, h2⟩
      rw [hprod j' (by omega)] at h2
      simp only [Bool.and_eq_true, decide_eq_true_iff] at h2
      rw [← h1, H.rt_eq j' (by omega), h2.1.1, h2.1.2, h2.2]
    · intro hκeq
      obtain ⟨d1, d2, d3, d4⟩ := decode3 P.Kc iL iM iR hiL hiM hiR
      refine ⟨(iL * P.Kc + iM) * P.Kc + iR, by simp only [N3] at *; omega, ?_, ?_⟩
      · have h1 := H.rt_eq ((iL * P.Kc + iM) * P.Kc + iR) d4
        rw [d1, d2, d3, hL, hM, hR] at h1
        have h2 := H.rt_lt ((iL * P.Kc + iM) * P.Kc + iR) d4
        rw [← getD_inj H.nodup H.dK (by rw [hlen]; exact h2) (by rw [hlen]; exact hκ), h1, hκeq]
      · rw [hprod _ d4, d1, d2, d3, hL, hM, hR]; simp

end rows

end ContiguousCake597.Approximate.MC


namespace ContiguousCake597.Approximate.MC
open ConstrSOSP

section out
open Classical
variable {P : TP} {s x : List Bool} {K : Type}

/-- a generic OR chain over the Kc entries of a cell of the last row -/
theorem chain_kc (H : RowHyp P s x K) (hK : 1 ≤ P.Kc) (n T W : ℕ) (hnx : x.length = n)
    (hTd : TT P s.length n = T) (hWd : WW P s.length n = W) (hn : 1 ≤ n) (c : ℕ) (hc : c < W)
    (off : ℕ) (tab : List Bool) (hoff : off = 0 ∨ off = P.Kc)
    (hgate : ∀ r, r < P.Kc → gateAt P s n T W (OB P n T W + c * (2 * P.Kc) + (off + r)) =
      (1, (if r = 0 then n + 1 else OB P n T W + c * (2 * P.Kc) + (off + r) - 1),
        (if tab.getD r false then entry P n W T c r else n + 1)))
    (hrow : ∀ κ < P.Kc, Vf P s x (entry P n W T c κ) = decide (H.ks.getD κ H.dK = H.cell T c)) :
    ∀ r < P.Kc, Vf P s x (OB P n T W + c * (2 * P.Kc) + (off + r)) =
      decide (∃ κ ≤ r, tab.getD κ false = true ∧ H.ks.getD κ H.dK = H.cell T c) := by
  have hlt : ∀ r, r < P.Kc → OB P n T W + c * (2 * P.Kc) + (off + r) < EN P n T W := by
    intro r hr
    have h1 := lt_mul_of_lt hc (show off + r < 2 * P.Kc by omega)
    unfold EN OB2; rw [show 2 * P.Kc * W = W * (2 * P.Kc) by ring]; omega
  have hge : ∀ r, n ≤ OB P n T W + c * (2 * P.Kc) + (off + r) := by intro r; unfold OB R1; omega
  intro r
  induction r with
  | zero =>
    intro hr
    rw [Vf_gate' hK n T W hnx hTd hWd hn _ (hge 0) (hlt 0 hr), hgate 0 hr, gval1]
    simp only [if_true, Vf_F' hK n hnx hn, Bool.false_or]
    by_cases ht : tab.getD 0 false = true
    · rw [if_pos ht, hrow 0 hr, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · intro h; exact ⟨0, le_rfl, ht, h⟩
      · rintro ⟨κ, hκ, _, h2⟩; obtain rfl : κ = 0 := (by omega); exact h2
    · rw [if_neg ht, Vf_F' hK n hnx hn]
      symm; rw [decide_eq_false_iff_not]
      rintro ⟨κ, hκ, h1, _⟩; obtain rfl : κ = 0 := (by omega); exact ht h1
  | succ r ih =>
    intro hr
    rw [Vf_gate' hK n T W hnx hTd hWd hn _ (hge _) (hlt _ hr), hgate _ hr, gval1]
    simp only [show r + 1 ≠ 0 by omega, if_false]
    rw [show OB P n T W + c * (2 * P.Kc) + (off + (r + 1)) - 1 = OB P n T W + c * (2 * P.Kc) + (off + r) by omega,
      ih (by omega)]
    by_cases ht : tab.getD (r + 1) false = true
    · rw [if_pos ht, hrow _ hr, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_iff]
      constructor
      · rintro (⟨κ, hκ, h1, h2⟩ | h)
        · exact ⟨κ, by omega, h1, h2⟩
        · exact ⟨r + 1, le_rfl, ht, h⟩
      · rintro ⟨κ, hκ, h1, h2⟩
        rcases Nat.lt_or_ge κ (r + 1) with h | h
        · exact Or.inl ⟨κ, by omega, h1, h2⟩
        · obtain rfl : κ = r + 1 := by omega
          exact Or.inr h2
    · rw [if_neg ht, Vf_F' hK n hnx hn, Bool.or_false, Bool.eq_iff_iff]
      simp only [decide_eq_true_iff]
      constructor
      · rintro ⟨κ, hκ, h1, h2⟩; exact ⟨κ, by omega, h1, h2⟩
      · rintro ⟨κ, hκ, h1, h2⟩
        rcases Nat.lt_or_ge κ (r + 1) with h | h
        · exact ⟨κ, by omega, h1, h2⟩
        · obtain rfl : κ = r + 1 := by omega
          exact absurd h1 ht

theorem chain_end (H : RowHyp P s x K) (pr : K → Bool) (tab : List Bool) (htab : tab = H.ks.map pr) (c : K)
    (hc : c ∈ H.ks) :
    (∃ κ ≤ P.Kc - 1, tab.getD κ false = true ∧ H.ks.getD κ H.dK = c) ↔ pr c = true := by
  have hlen := H.len
  constructor
  · rintro ⟨κ, hκ, h1, h2⟩
    have hκ' : κ < H.ks.length := by
      rcases Nat.lt_or_ge κ H.ks.length with h | h
      · exact h
      · exfalso; rw [htab, List.getD_eq_default _ _ (by simp; omega)] at h1; exact Bool.false_ne_true h1
    rw [htab, List.getD_eq_getElem _ _ (by simp; exact hκ'), List.getElem_map] at h1
    rw [List.getD_eq_getElem _ _ hκ'] at h2
    rw [← h2]; exact h1
  · intro hp
    obtain ⟨κ, hκ, rfl⟩ := getD_of_mem H.dK c hc
    refine ⟨κ, by omega, ?_, rfl⟩
    rw [htab, List.getD_eq_getElem _ _ (by simp; exact hκ), List.getElem_map]
    rw [List.getD_eq_getElem _ _ hκ] at hp; exact hp

/-- value of the output wires -/
theorem out_val (H : RowHyp P s x K) (hK : 1 ≤ P.Kc) (hn : 1 ≤ x.length) (hdP trP : K → Bool)
    (hhd : P.hd = H.ks.map hdP) (htr : P.tr = H.ks.map trP) (j : ℕ) (hj : j < x.length) :
    Vf P s x (outW P x.length (TT P s.length x.length) (WW P s.length x.length) j) =
      decide (∃ c < WW P s.length x.length, hdP (H.cell (TT P s.length x.length) c) = true ∧
        c + j < WW P s.length x.length ∧
        trP (H.cell (TT P s.length x.length) (c + j)) = true) := by
  have hrows := rows H hK hn
  obtain ⟨n, hnx⟩ : ∃ n, x.length = n := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T, TT P s.length n = T := ⟨_, rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W, WW P s.length n = W := ⟨_, rfl⟩
  rw [hnx, hTd, hWd] at hrows
  rw [hnx, hTd, hWd]
  rw [hnx] at hn hj
  have hT1 : 1 ≤ T := hTd ▸ TT_pos P _ _
  have hW1 : 1 ≤ W := by rw [← hWd]; unfold WW; omega
  -- head / symbol chains
  have hhdw : ∀ c < W, Vf P s x (hdw P n T W c) = hdP (H.cell T c) := by
    intro c hc
    have hch := chain_kc H hK n T W hnx hTd hWd hn c hc 0 P.hd (Or.inl rfl) (by
      intro r hr
      rw [show OB P n T W + c * (2 * P.Kc) + (0 + r) = OB P n T W + c * (2 * P.Kc) + r by omega,
        gateAt_og1 s n T W c r hc (by omega)]
      unfold og1
      rw [(dm c r _ (by omega)).1, (dm c r _ (by omega)).2, if_pos hr]
      simp only [beq_iff_eq]) (fun κ hκ => hrows T le_rfl c hc κ hκ) (P.Kc - 1) (by omega)
    rw [show hdw P n T W c = OB P n T W + c * (2 * P.Kc) + (0 + (P.Kc - 1)) by unfold hdw; rw [Nat.mul_comm c]; ring_nf; omega,
      hch, Bool.eq_iff_iff, decide_eq_true_iff]
    exact chain_end H hdP P.hd hhd _ (H.mem _ _)
  have htrw : ∀ c < W, Vf P s x (trw P n T W c) = trP (H.cell T c) := by
    intro c hc
    have hch := chain_kc H hK n T W hnx hTd hWd hn c hc P.Kc P.tr (Or.inr rfl) (by
      intro r hr
      rw [gateAt_og1 s n T W c (P.Kc + r) hc (by omega)]
      unfold og1
      rw [(dm c (P.Kc + r) _ (by omega)).1, (dm c (P.Kc + r) _ (by omega)).2, if_neg (by omega),
        show P.Kc + r - P.Kc = r by omega]
      simp only [beq_iff_eq, show (P.Kc + r = P.Kc) ↔ r = 0 by omega]) (fun κ hκ => hrows T le_rfl c hc κ hκ)
      (P.Kc - 1) (by omega)
    rw [show trw P n T W c = OB P n T W + c * (2 * P.Kc) + (P.Kc + (P.Kc - 1)) by unfold trw; rw [Nat.mul_comm c]; ring_nf; omega,
      hch, Bool.eq_iff_iff, decide_eq_true_iff]
    exact chain_end H trP P.tr htr _ (H.mem _ _)
  -- output chain
  have hlt : ∀ r, r < 2 * W → OB2 P n T W + j * (2 * W) + r < EN P n T W := by
    intro r hr
    have := lt_mul_of_lt hj hr
    unfold EN; rw [show 2 * W * n = n * (2 * W) by ring]; omega
  have hge : ∀ r, n ≤ OB2 P n T W + j * (2 * W) + r := by intro r; unfold OB2 OB R1; omega
  have hand : ∀ c < W, Vf P s x (OB2 P n T W + j * (2 * W) + 2 * c) =
      (hdP (H.cell T c) && decide (c + j < W ∧ trP (H.cell T (c + j)) = true)) := by
    intro c hc
    rw [Vf_gate' hK n T W hnx hTd hWd hn _ (hge _) (hlt _ (by omega)), gateAt_og2 s n T W j (2 * c) hj (by omega)]
    unfold og2
    rw [(dm j (2 * c) _ (by omega)).1, (dm j (2 * c) _ (by omega)).2, if_pos (by simp), gval0,
      show 2 * c / 2 = c by omega, hhdw c hc]
    congr 1
    by_cases hcj : c + j < W
    · rw [if_pos hcj, htrw _ hcj]; simp [hcj]
    · rw [if_neg hcj, Vf_F' hK n hnx hn]; simp [hcj]
  have hor : ∀ c < W, Vf P s x (OB2 P n T W + j * (2 * W) + (2 * c + 1)) =
      decide (∃ c' ≤ c, hdP (H.cell T c') = true ∧ c' + j < W ∧ trP (H.cell T (c' + j)) = true) := by
    intro c
    induction c with
    | zero =>
      intro hc
      rw [Vf_gate' hK n T W hnx hTd hWd hn _ (hge _) (hlt _ (by omega)), gateAt_og2 s n T W j _ hj (by omega)]
      unfold og2
      rw [(dm j _ _ (by omega)).1, (dm j _ _ (by omega)).2, if_neg (by simp), gval1]
      simp only [show (2 * 0 + 1) / 2 = 0 by rfl, beq_self_eq_true, if_true, Vf_F' hK n hnx hn, Bool.false_or]
      rw [show OB2 P n T W + j * (2 * W) + (2 * 0 + 1) - 1 = OB2 P n T W + j * (2 * W) + 2 * 0 by omega, hand 0 hc,
        Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨0, le_rfl, h1, h2, h3⟩
      · rintro ⟨c', hc', h1, h2, h3⟩; obtain rfl : c' = 0 := (by omega); exact ⟨h1, h2, h3⟩
    | succ c ih =>
      intro hc
      rw [Vf_gate' hK n T W hnx hTd hWd hn _ (hge _) (hlt _ (by omega)), gateAt_og2 s n T W j _ hj (by omega)]
      unfold og2
      rw [(dm j _ _ (by omega)).1, (dm j _ _ (by omega)).2, if_neg (by simp <;> omega), gval1,
        show (2 * (c + 1) + 1) / 2 = c + 1 by omega]
      have hne : (c + 1 == 0) = false := by simp
      simp only [hne, Bool.false_eq_true, if_false]
      rw [show OB2 P n T W + j * (2 * W) + (2 * (c + 1) + 1) - 2 = OB2 P n T W + j * (2 * W) + (2 * c + 1) by omega,
        show OB2 P n T W + j * (2 * W) + (2 * (c + 1) + 1) - 1 = OB2 P n T W + j * (2 * W) + 2 * (c + 1) by omega,
        ih (by omega), hand _ hc, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]
      constructor
      · rintro (⟨c', hc', h⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨c', by omega, h⟩
        · exact ⟨c + 1, le_rfl, h1, h2, h3⟩
      · rintro ⟨c', hc', h1, h2, h3⟩
        rcases Nat.lt_or_ge c' (c + 1) with h | h
        · exact Or.inl ⟨c', by omega, h1, h2, h3⟩
        · obtain rfl : c' = c + 1 := by omega
          exact Or.inr ⟨h1, h2, h3⟩
  rw [show outW P n T W j = OB2 P n T W + j * (2 * W) + (2 * (W - 1) + 1) by unfold outW; ring_nf,
    hor (W - 1) (by omega), Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨c, hc, h⟩; exact ⟨c, by omega, h⟩
  · rintro ⟨c, hc, h⟩; exact ⟨c, by omega, h⟩

end out

end ContiguousCake597.Approximate.MC


namespace ContiguousCake597.Approximate.MC
open ConstrSOSP CookPvsNP Classical

def pe (s t : List Bool) : List (Option (Bool ⊕ Bool)) :=
  s.map (some ∘ Sum.inl) ++ none :: t.map (some ∘ Sum.inr)

theorem pe_length (s t : List Bool) : (pe s t).length = s.length + 1 + t.length := by
  simp [pe]; omega

theorem pe_get_s (s t : List Bool) (p : ℕ) (hp : p < s.length) :
    (pe s t)[p]'(by rw [pe_length]; omega) = some (Sum.inl (s.getD p false)) := by
  simp only [pe]
  rw [List.getElem_append_left (by simpa using hp)]
  simp [List.getElem?_eq_getElem hp]

theorem pe_get_sep (s t : List Bool) :
    (pe s t)[s.length]'(by rw [pe_length]; omega) = none := by
  simp only [pe]
  rw [List.getElem_append_right (by simp)]
  simp

theorem pe_get_t (s t : List Bool) (j : ℕ) (hj : j < t.length) :
    (pe s t)[s.length + 1 + j]'(by rw [pe_length]; omega) = some (Sum.inr (t.getD j false)) := by
  simp only [pe]
  rw [List.getElem_append_right (by simp; omega)]
  simp only [List.length_map, show s.length + 1 + j - s.length = j + 1 by omega, List.getElem_cons_succ,
    List.getElem_map, Function.comp_apply]
  simp [List.getElem?_eq_getElem hj]

theorem getD_map_range (f : ℕ → ℕ) (N i : ℕ) (hi : i < N) : ((List.range N).map f).getD i 0 = f i := by
  simp [hi]

section
variable {Γ : Type} [Fintype Γ] (M : TM Γ) (ι₁ : Option (Bool ⊕ Bool) ↪ Γ) (ι₂ : Bool ↪ Γ) (kk : ℕ)

abbrev KK := Option Γ × Option M.Q

noncomputable def ksL : List (KK M) := (Finset.univ : Finset (KK M)).toList

theorem ksL_nodup : (ksL M).Nodup := Finset.nodup_toList _
theorem mem_ksL (κ : KK M) : κ ∈ ksL M := Finset.mem_toList.2 (Finset.mem_univ _)

noncomputable def idx (κ : KK M) : ℕ := (ksL M).idxOf κ

theorem idx_lt (κ : KK M) : idx M κ < (ksL M).length := List.idxOf_lt_length_iff.2 (mem_ksL M κ)

theorem getD_idxK (κ : KK M) (d : KK M) : (ksL M).getD (idx M κ) d = κ := by
  rw [List.getD_eq_getElem _ _ (idx_lt M κ)]; exact List.getElem_idxOf _

def dK : KK M := (none, none)

noncomputable def kg (i : ℕ) : KK M := (ksL M).getD i (dK M)

def hq (h : Bool) : Option M.Q := if h then some M.q₀ else none

noncomputable def mkTP : TP where
  Kc := (ksL M).length
  kk := kk
  rt := (List.range ((ksL M).length * (ksL M).length * (ksL M).length)).map (fun i =>
    idx M (rule M (kg M (i / ((ksL M).length * (ksL M).length))) (kg M (i / (ksL M).length % (ksL M).length))
      (kg M (i % (ksL M).length))))
  hd := (ksL M).map (fun κ => κ.2.isSome)
  tr := (ksL M).map (fun κ => decide (κ.1 = some (ι₂ true)))
  kB := idx M (none, none)
  kS b h := idx M (some (ι₁ (some (Sum.inl b))), hq M h)
  kSep h := idx M (some (ι₁ none), hq M h)
  kX b h := idx M (some (ι₁ (some (Sum.inr b))), hq M h)

theorem mkTP_Kc_pos : 1 ≤ (mkTP M ι₁ ι₂ kk).Kc := by
  have := idx_lt M (none, none); simp only [mkTP]; omega

/-- `κ == idx v` decides whether entry `κ` is `v` -/
theorem beq_idx (κ : ℕ) (hκ : κ < (ksL M).length) (v : KK M) :
    (κ == idx M v) = decide ((ksL M).getD κ (dK M) = v) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  conv_rhs => rw [← getD_idxK M v (dK M)]
  rw [getD_inj (ksL_nodup M) (dK M) hκ (idx_lt M v)]

theorem beq_idx' (κ : ℕ) (hκ : κ < (ksL M).length) (v : KK M) :
    (κ == idx M v) = true ↔ (ksL M).getD κ (dK M) = v := by
  rw [beq_iff_eq]
  conv_rhs => rw [← getD_idxK M v (dK M)]
  rw [getD_inj (ksL_nodup M) (dK M) hκ (idx_lt M v)]

variable {M ι₁ ι₂ kk}

/-- the row hypotheses for the TM tableau -/
noncomputable def rowHyp (s x : List Bool) (hn : 1 ≤ x.length) : RowHyp (mkTP M ι₁ ι₂ kk) s x (KK M) where
  ks := ksL M
  dK := dK M
  nodup := ksL_nodup M
  len := rfl
  ρ := rule M
  kB_lt := idx_lt M _
  rt_lt := by
    intro i hi
    simp only [mkTP, N3] at hi ⊢
    rw [getD_map_range _ _ _ hi]
    exact idx_lt M _
  rt_eq := by
    intro i hi
    simp only [mkTP, N3] at hi ⊢
    rw [getD_map_range _ _ _ hi, getD_idxK]
    rfl
  cell t c := cellT M ((pe s x).map ι₁) t ((c : ℤ) - (TT (mkTP M ι₁ ι₂ kk) s.length x.length : ℕ))
  mem t c := mem_ksL M _
  step := by
    intro t ht c hc
    have hlen : ((pe s x).map ι₁).length = s.length + 1 + x.length := by
      simp only [List.length_map, pe_length]
    have hw : 1 ≤ ((pe s x).map ι₁).length := by omega
    set T := TT (mkTP M ι₁ ι₂ kk) s.length x.length
    rw [show ((c + 1 : ℕ) : ℤ) - T = ((c : ℤ) - T) + 1 by push_cast; ring] at *
    rw [show ((t + 1 : ℕ)) = t + 1 from rfl, cellT_succ]
    have hB : (ksL M).getD (mkTP M ι₁ ι₂ kk).kB (dK M) = ((none, none) : KK M) := getD_idxK M _ _
    congr 1
    · split_ifs with h0
      · rw [hB, cellT_blank M _ hw t _ (Or.inl (by subst h0; push_cast; omega))]
      · congr 1; push_cast [show 1 ≤ c by omega]; ring
    · split_ifs with h0
      · rw [hB, cellT_blank M _ hw t _ (Or.inr (by
          rw [hlen]; have : c + 1 = WW (mkTP M ι₁ ι₂ kk) s.length x.length := h0
          unfold WW at this; push_cast; omega))]
      · rfl
  row0 := by
    intro c hc κ hκ
    have hK : 1 ≤ (mkTP M ι₁ ι₂ kk).Kc := mkTP_Kc_pos M ι₁ ι₂ kk
    have hlen : ((pe s x).map ι₁).length = s.length + 1 + x.length := by
      simp only [List.length_map, pe_length]
    have hw : 1 ≤ ((pe s x).map ι₁).length := by omega
    have hκ' : κ < (ksL M).length := hκ
    set T := TT (mkTP M ι₁ ι₂ kk) s.length x.length
    unfold src0
    by_cases h1 : c < T
    · rw [if_pos h1, Vf_cst hK hn, cellT_zero_blank M _ hw _ (Or.inl (by omega))]
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_iff]; exact beq_idx' M κ hκ' _
    rw [if_neg h1]
    by_cases h2 : c < T + (s.length + 1 + x.length)
    swap
    · rw [if_neg h2, Vf_cst hK hn, cellT_zero_blank M _ hw _ (Or.inr (by rw [hlen]; omega))]
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_iff]; exact beq_idx' M κ hκ' _
    rw [if_pos h2]
    have hp : ((c : ℕ) : ℤ) - (T : ℤ) = ((c - T : ℕ) : ℤ) := by push_cast [show T ≤ c by omega]; ring
    rw [hp, cellT_zero M _ (c - T) (by rw [hlen]; omega), List.getElem_map]
    have hh : (if c - T = 0 then some M.q₀ else none) = hq M (c - T == 0) := by
      simp only [hq, beq_iff_eq]
    rw [hh]
    by_cases h3 : c - T < s.length
    · rw [if_pos h3, Vf_cst hK hn, kS'_eq, pe_get_s s x _ h3]
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_iff]; exact beq_idx' M κ hκ' _
    rw [if_neg h3]
    by_cases h4 : c - T = s.length
    · have h4' : (c - T == s.length) = true := by simp [h4]
      rw [if_pos h4', Vf_cst hK hn, kSep'_eq]
      simp only [h4, pe_get_sep]
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_iff]; exact beq_idx' M κ hκ' _
    have h4' : ¬ (c - T == s.length) = true := by simp [h4]
    rw [if_neg h4']
    obtain ⟨j, hj, hjc⟩ : ∃ j, j < x.length ∧ c - T = s.length + 1 + j := ⟨c - T - s.length - 1, by omega, by omega⟩
    have hget : (pe s x)[c - T]'(by rw [pe_length]; omega) = some (Sum.inr (x.getD j false)) := by
      simp only [hjc]; exact pe_get_t s x j hj
    rw [hget, show c - T - s.length - 1 = j by omega]
    set h := (c - T == 0)
    have hX : ∀ b, (mkTP M ι₁ ι₂ kk).kX b h = idx M (some (ι₁ (some (Sum.inr b))), hq M h) := fun b => rfl
    have hne : ∀ b b' : Bool, ((some (ι₁ (some (Sum.inr b))), hq M h) : KK M) =
        (some (ι₁ (some (Sum.inr b'))), hq M h) ↔ b = b' := by
      intro b b'; constructor
      · intro e; simp only [Prod.mk.injEq, Option.some.injEq, EmbeddingLike.apply_eq_iff_eq,
          Sum.inr.injEq, and_true] at e; exact e
      · rintro rfl; rfl
    by_cases h5 : (κ == kX' (mkTP M ι₁ ι₂ kk) true h) = true
    · rw [if_pos h5, Vf_input j hj]
      rw [kX'_eq, hX, beq_iff_eq] at h5
      rw [h5, getD_idxK]
      cases hb : x.getD j false <;> simp [hne]
    rw [if_neg h5]
    by_cases h6 : (κ == kX' (mkTP M ι₁ ι₂ kk) false h) = true
    · rw [if_pos h6, Vf_neg hK hn j hj]
      rw [kX'_eq, hX, beq_iff_eq] at h6
      rw [h6, getD_idxK]
      cases hb : x.getD j false <;> simp [hne]
    rw [if_neg h6, Vf_F hK hn]
    symm; rw [decide_eq_false_iff_not]
    intro e
    have := congrArg (idx M) e
    rw [← beq_iff_eq] at this
    rw [show idx M ((ksL M).getD κ (dK M)) = κ by
      rw [← getD_inj (ksL_nodup M) (dK M) (idx_lt M _) hκ', getD_idxK]] at this
    cases hb : x.getD j false
    · rw [hb, ← hX, ← kX'_eq] at this; exact h6 this
    · rw [hb, ← hX, ← kX'_eq] at this; exact h5 this

end

end ContiguousCake597.Approximate.MC


namespace ContiguousCake597.Approximate.MC
open ConstrSOSP CookPvsNP Classical

theorem tab_correct {Γ : Type} [Fintype Γ] (M : TM Γ) (ι₁ : Option (Bool ⊕ Bool) ↪ Γ) (ι₂ : Bool ↪ Γ) (kk : ℕ)
    (f : List (Option (Bool ⊕ Bool)) → List Bool)
    (hf : ∀ w, M.output (M.run (w.length ^ kk + kk) (M.init (w.map ι₁))) = (f w).map (some ∘ ι₂))
    (s x : List Bool) (hn : 1 ≤ x.length) (hlen : (f (pe s x)).length = x.length) :
    (toCirc (mkCT (mkTP M ι₁ ι₂ kk) s x.length)).eval x = f (pe s x) := by
  set P := mkTP M ι₁ ι₂ kk with hP
  have hK : 1 ≤ P.Kc := mkTP_Kc_pos M ι₁ ι₂ kk
  let H : RowHyp P s x (KK M) := rowHyp s x hn
  have hout := out_val H hK hn (fun κ => κ.2.isSome) (fun κ => decide (κ.1 = some (ι₂ true))) rfl rfl
  rw [eval_eq]
  apply List.ext_getElem
  · simp [toCirc, mkCT, mkCT', hlen]
  intro j hj1 hj2
  have hj : j < x.length := by simpa [toCirc, mkCT, mkCT'] using hj1
  simp only [toCirc, mkCT, mkCT', List.getElem_map, List.getElem_range]
  have hV := hout j hj
  simp only [Vf, toCirc, mkCT, mkCT'] at hV
  rw [hV]
  -- semantic part
  set wΓ := (pe s x).map ι₁ with hwΓ
  set T := TT P s.length x.length with hTe
  set W := WW P s.length x.length with hW
  have hlw : wΓ.length = s.length + 1 + x.length := by simp [wΓ, pe_length]
  have hw1 : 1 ≤ wΓ.length := by omega
  have hTw : T = (pe s x).length ^ kk + kk := by simp only [hTe, TT, pe_length]; rfl
  have hcell : ∀ c, H.cell T c = cellT M wΓ T ((c : ℤ) - (T : ℤ)) := fun c => rfl
  obtain ⟨hb1, hb2⟩ := hT_bound M wΓ hw1 T
  set h := hT M wΓ T with hh
  have hoT : M.output (cfgT M wΓ T) = (f (pe s x)).map (some ∘ ι₂) := by
    simp only [cfgT, hTw, wΓ]; exact hf (pe s x)
  have hjo : j < (M.output (cfgT M wΓ T)).length := by rw [hoT]; simp [hlen, hj]
  have key : (cellT M wΓ T (h + j)).1 = some (ι₂ ((f (pe s x))[j]'(by omega))) := by
    simp only [cellT, cellAt]
    rw [← hh, tapeAt_output M _ h j hjo]
    simp [hoT]
  have hsnd : ∀ p : ℤ, ((cellT M wΓ T p).2.isSome = true) ↔ p = h := by
    intro p; rw [cellT_snd, ← hh]; split_ifs with hp <;> simp [hp]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_iff, hcell]
  have hres : (f (pe s x))[j]'(by omega) = true ↔ decide ((cellT M wΓ T (h + j)).1 = some (ι₂ true)) = true := by
    rw [key, decide_eq_true_iff]
    simp
  constructor
  · rintro ⟨c, hc, h1, h2, h3⟩
    rw [hsnd] at h1
    have : ((c + j : ℕ) : ℤ) - (T : ℤ) = h + j := by push_cast; omega
    rw [this] at h3
    exact hres.2 (decide_eq_true h3)
  · intro hfj
    refine ⟨(h + T).toNat, ?_, ?_, ?_, ?_⟩
    · have : (h + T).toNat = h + T := Int.toNat_of_nonneg (by omega)
      simp only [hW, WW]; rw [← hTe]; omega
    · rw [hsnd]; omega
    · simp only [hW, WW]; rw [← hTe]; omega
    · have : (((h + T).toNat + j : ℕ) : ℤ) - (T : ℤ) = h + j := by push_cast; omega
      rw [this]; exact of_decide_eq_true (hres.1 hfj)

private def idTM : CookPvsNP.TM Bool where
  Q := Bool
  q₀ := true
  qaccept := true
  qreject := false
  accept_ne_reject := by decide
  δ := fun q s => (q, s, CookPvsNP.Move.right)

private theorem idTM_run (n : ℕ) (w : List Bool) : idTM.run n (idTM.init w) = idTM.init w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [CookPvsNP.TM.run, Function.iterate_succ_apply', ← CookPvsNP.TM.run, ih]
    unfold CookPvsNP.TM.step
    rw [if_pos (show idTM.IsHalting (idTM.init w) from Or.inl rfl)]

theorem id_poly : CookPvsNP.PolyTimeComputable (fun s : List Bool => s) := by
  refine ⟨Bool, inferInstance, Function.Embedding.refl _, Function.Embedding.refl _, idTM, 0, ?_⟩
  intro x
  refine ⟨?_, ?_⟩
  · unfold CookPvsNP.TM.HaltsWithin
    rw [idTM_run]
    exact Or.inl rfl
  · rw [idTM_run]
    have hdw : ∀ l : List Bool, (l.map some).dropWhile Option.isNone = l.map some := by
      intro l; cases l <;> simp
    cases x with
    | nil => rfl
    | cons b t =>
      have : (some b :: t.map some).reverse = (b :: t).reverse.map some := by simp
      simp only [CookPvsNP.TM.output, CookPvsNP.TM.init, List.map_cons, List.headD_cons,
        List.tail_cons, Function.Embedding.coe_refl, Function.comp_def, id]
      rw [List.map_id, this, hdw, ← List.map_reverse, List.reverse_reverse]
      simp

end ContiguousCake597.Approximate.MC

namespace ContiguousCake597.Approximate.MEM


open MC in
theorem eol_instance_tool (hS hP : List (Option (Bool ⊕ Bool)) → List Bool)
    (hSp : CookPvsNP.PolyTimeComputable hS) (hPp : CookPvsNP.PolyTimeComputable hP)
    (nb : List Bool → ℕ) (hnb : CookPvsNP.PolyTimeComputable (fun s => List.replicate (nb s) true))
    (hpos : ∀ s, 1 ≤ nb s)
    (hlenS : ∀ s x, x.length = nb s → (hS (pairEnc s x)).length = nb s)
    (hlenP : ∀ s x, x.length = nb s → (hP (pairEnc s x)).length = nb s) :
    ∃ F : List Bool → List Bool, CookPvsNP.PolyTimeComputable F ∧
      ∀ s, ∃ CS CP : ConstrSOSP.Circuit,
        F s = ConstrSOSP.encCircuit CS ++ ConstrSOSP.encCircuit CP ∧
        CS.WF ∧ CP.WF ∧ CS.n = nb s ∧ CP.n = nb s ∧
        ∀ x, x.length = nb s → CS.eval x = hS (pairEnc s x) ∧ CP.eval x = hP (pairEnc s x) := by
  obtain ⟨Γ1, hΓ1, ι₁, ι₂, M1, k1, hM1⟩ := hSp
  obtain ⟨Γ2, hΓ2, κ₁, κ₂, M2, k2, hM2⟩ := hPp
  let P1 := mkTP M1 ι₁ ι₂ k1
  let P2 := mkTP M2 κ₁ κ₂ k2
  let H : List Bool × List Bool → List Bool := fun q =>
    pCirc (mkCT P1 q.1 q.2.length) ++ pCirc (mkCT P2 q.1 q.2.length)
  obtain ⟨g, hg, hgeq⟩ := NadlerCLS.decoder_of_clib H (H_poly P1 P2)
  have hpre := CookPvsNP.polyTimeComputable_tagged_pair (fun s : List Bool => s)
    (fun s => List.replicate (nb s) true) id_poly hnb
  refine ⟨g ∘ (fun s : List Bool => s.map (some ∘ Sum.inl) ++ none ::
      (List.replicate (nb s) true).map (some ∘ Sum.inr)),
    CookPvsNP.polyTimeComputable_comp _ g hpre hg, ?_⟩
  intro s
  refine ⟨toCirc (mkCT P1 s (nb s)), toCirc (mkCT P2 s (nb s)), ?_, ?_, ?_, rfl, rfl, ?_⟩
  · simp only [Function.comp_apply]
    rw [hgeq]
    simp only [H, List.length_replicate, pCirc_eq]
  · exact mkCT_WF (mkTP_Kc_pos M1 ι₁ ι₂ k1) s (nb s) (hpos s)
  · exact mkCT_WF (mkTP_Kc_pos M2 κ₁ κ₂ k2) s (nb s) (hpos s)
  · intro x hx
    rw [← hx]
    have h1 : 1 ≤ x.length := hx ▸ hpos s
    exact ⟨tab_correct M1 ι₁ ι₂ k1 hS (fun w => (hM1 w).2) s x h1 (hlenS s x hx ▸ hx.symm ▸ rfl),
      tab_correct M2 κ₁ κ₂ k2 hP (fun w => (hM2 w).2) s x h1 (hlenP s x hx ▸ hx.symm ▸ rfl)⟩

end ContiguousCake597.Approximate.MEM

open ContiguousCake597.Approximate.MEM in
theorem solution (hS hP : List (Option (Bool ⊕ Bool)) → List Bool)
    (hSp : CookPvsNP.PolyTimeComputable hS) (hPp : CookPvsNP.PolyTimeComputable hP)
    (nb : List Bool → ℕ) (hnb : CookPvsNP.PolyTimeComputable (fun s => List.replicate (nb s) true))
    (hpos : ∀ s, 1 ≤ nb s)
    (hlenS : ∀ s x, x.length = nb s → (hS (pairEnc s x)).length = nb s)
    (hlenP : ∀ s x, x.length = nb s → (hP (pairEnc s x)).length = nb s) :
    ∃ F : List Bool → List Bool, CookPvsNP.PolyTimeComputable F ∧
      ∀ s, ∃ CS CP : ConstrSOSP.Circuit,
        F s = ConstrSOSP.encCircuit CS ++ ConstrSOSP.encCircuit CP ∧
        CS.WF ∧ CP.WF ∧ CS.n = nb s ∧ CP.n = nb s ∧
        ∀ x, x.length = nb s → CS.eval x = hS (pairEnc s x) ∧ CP.eval x = hP (pairEnc s x) :=
  eol_instance_tool hS hP hSp hPp nb hnb hpos hlenS hlenP
