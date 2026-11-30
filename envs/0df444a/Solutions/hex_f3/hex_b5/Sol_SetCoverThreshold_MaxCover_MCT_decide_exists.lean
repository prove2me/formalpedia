-- Prove2me | solution 1 for SetCoverThreshold.MaxCover.MCT.decide_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:59:20.317715+00:00
-- url     : https://prove2.me/submissions/4198f70b-0080-40df-89ee-31a9cb56beae

import Definitions.hex_9d.hex_14.Def_SetCoverThreshold_MaxCover_Explicit
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_a1.hex_1a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Bool
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary
import Definitions.hex_5f.hex_13.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Div
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_95.hex_82.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_EraseDupsBy
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_d9.hex_3e.Def_Complexitylib_0ebd467_Foundations_Data_List_EraseDupsBy


set_option autoImplicit false

open Turing.MultiTapeTM

namespace SetCoverThreshold.MaxCover.MCT.P_INST

abbrev encLit : Bool × ℕ ↪ List Bool := encPair encBool encUnary
abbrev encCl' : List (List (Bool × ℕ)) ↪ List Bool := encList (encList encLit)
abbrev encCP : ℕ × ℕ ↪ List Bool := encPair encUnary encUnary

section general
variable {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}

@[fun_prop] theorem listGetD_pt' {l : γ → List α} {i : γ → ℕ} (d : α)
    (hl : ComputableTidilyInPolyTime l encIn (encList encA))
    (hi : ComputableTidilyInPolyTime i encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => (l x).getD (i x) d) encIn encA := by
  have h := (ComputableTidilyInPolyTime.listGetD (encA := encA) (encL := encList encA) d).comp
    (hl.prod hi)
  exact h

@[fun_prop] theorem length_pt' {l : γ → List α}
    (hl : ComputableTidilyInPolyTime l encIn (encList encA)) :
    ComputableTidilyInPolyTime (fun x => (l x).length) encIn encUnary :=
  (ComputableTidilyInPolyTime.length_list encA).comp hl

end general

section basic
variable {δ : Type} {encD : δ ↪ List Bool}

theorem litAt_pt : ComputableTidilyInPolyTime
    (fun x : List (List (Bool × ℕ)) × ℕ × ℕ => litAt x.1 x.2.1 x.2.2)
    (encPair encCl' (encPair encUnary encUnary)) encLit := by
  unfold litAt; fun_prop

@[fun_prop] theorem litAt_pt' {cl : δ → List (List (Bool × ℕ))} {c q : δ → ℕ}
    (hcl : ComputableTidilyInPolyTime cl encD encCl')
    (hc : ComputableTidilyInPolyTime c encD encUnary)
    (hq : ComputableTidilyInPolyTime q encD encUnary) :
    ComputableTidilyInPolyTime (fun d => litAt (cl d) (c d) (q d)) encD encLit :=
  litAt_pt.comp (hcl.prod (hc.prod hq))

theorem codeOf_pt (tab : List (List Bool)) : ComputableTidilyInPolyTime
    (fun x : ℕ × ℕ => codeOf tab x.1 x.2) (encPair encUnary encUnary) encBool := by
  unfold codeOf
  have h1 : ComputableTidilyInPolyTime (fun x : ℕ × ℕ => tab.getD x.1 [])
      (encPair encUnary encUnary) (encList encBool) :=
    listGetD_pt' (encA := encList encBool) [] (ComputableTidilyInPolyTime.const _) (by fun_prop)
  exact listGetD_pt' (encA := encBool) false h1 (by fun_prop)

@[fun_prop] theorem codeOf_pt' (tab : List (List Bool)) {i j : δ → ℕ}
    (hi : ComputableTidilyInPolyTime i encD encUnary)
    (hj : ComputableTidilyInPolyTime j encD encUnary) :
    ComputableTidilyInPolyTime (fun d => codeOf tab (i d) (j d)) encD encBool :=
  (codeOf_pt tab).comp (hi.prod hj)

theorem cpPairs_pt : ComputableTidilyInPolyTime cpPairs encUnary (encList encCP) := by
  unfold cpPairs; fun_prop

end basic

/-! ### Random strings -/

theorem rsList_pt (ℓ : ℕ) : ComputableTidilyInPolyTime (fun M : ℕ => rsList M ℓ) encUnary
    (encList (encList encCP)) := by
  induction ℓ with
  | zero => exact ComputableTidilyInPolyTime.const _
  | succ ℓ ih =>
    simp only [rsList]
    have hc := cpPairs_pt
    fun_prop

end SetCoverThreshold.MaxCover.MCT.P_INST


set_option autoImplicit false

open Turing.MultiTapeTM

namespace SetCoverThreshold.MaxCover.MCT.P_INST

/-! ### Questions -/

theorem qOpts_pt (tab : List (List Bool)) (i j : ℕ) : ComputableTidilyInPolyTime
    (fun M : ℕ => qOpts M (3 * M / 5) (codeOf tab) i j) encUnary (encList encLit) := by
  unfold qOpts
  cases codeOf tab i j
  · simp only [Bool.false_eq_true, if_false]; fun_prop
  · simp only [if_true]; fun_prop

@[fun_prop] theorem qOpts_pt' {δ : Type} {encD : δ ↪ List Bool} (tab : List (List Bool)) (i j : ℕ)
    {f : δ → ℕ} (hf : ComputableTidilyInPolyTime f encD encUnary) : ComputableTidilyInPolyTime
    (fun d => qOpts (f d) (3 * f d / 5) (codeOf tab) i j) encD (encList encLit) :=
  (qOpts_pt tab i j).comp hf

theorem qList_pt (tab : List (List Bool)) (i ℓ : ℕ) : ComputableTidilyInPolyTime
    (fun M : ℕ => qList M (3 * M / 5) (codeOf tab) i ℓ) encUnary (encList (encList encLit)) := by
  induction ℓ with
  | zero => exact ComputableTidilyInPolyTime.const _
  | succ ℓ ih =>
    simp only [qList]
    have hm : ComputableTidilyInPolyTime
        (fun p : ℕ × List (Bool × ℕ) => (qOpts p.1 (3 * p.1 / 5) (codeOf tab) i ℓ).map fun x => p.2 ++ [x])
        (encPair encUnary (encList encLit)) (encList (encList encLit)) := by fun_prop
    exact ComputableTidilyInPolyTime.flatMapWithInput ih hm

/-! ### Answers -/

theorem aOpts_ite (cl : List (List (Bool × ℕ))) (y : Bool × ℕ) :
    aOpts cl y = if y.1 then bits3.filter (satRaw cl y.2)
      else [[false, false, false], [true, false, false]] := by
  obtain ⟨b, c⟩ := y
  cases b <;> rfl

theorem satRaw_pt : ComputableTidilyInPolyTime
    (fun w : List (List (Bool × ℕ)) × ℕ × List Bool => satRaw w.1 w.2.1 w.2.2)
    (encPair encCl' (encPair encUnary (encList encBool))) encBool := by
  unfold satRaw
  refine ComputableTidilyInPolyTime.anyWithInput (encA := encUnary)
    (ComputableTidilyInPolyTime.const _) ?_
  fun_prop

theorem aOpts_pt : ComputableTidilyInPolyTime
    (fun w : List (List (Bool × ℕ)) × (Bool × ℕ) => aOpts w.1 w.2)
    (encPair encCl' encLit) (encList (encList encBool)) := by
  have e : (fun w : List (List (Bool × ℕ)) × (Bool × ℕ) => aOpts w.1 w.2) =
      fun w => if w.2.1 then bits3.filter (fun b => satRaw w.1 w.2.2 b)
        else [[false, false, false], [true, false, false]] := funext fun w => aOpts_ite w.1 w.2
  rw [e]
  have hs : ComputableTidilyInPolyTime
      (fun p : (List (List (Bool × ℕ)) × (Bool × ℕ)) × List Bool => satRaw p.1.1 p.1.2.2 p.2)
      (encPair (encPair encCl' encLit) (encList encBool)) encBool :=
    have hg : ComputableTidilyInPolyTime
        (fun p : (List (List (Bool × ℕ)) × (Bool × ℕ)) × List Bool => (p.1.1, p.1.2.2, p.2))
        (encPair (encPair encCl' encLit) (encList encBool))
        (encPair encCl' (encPair encUnary (encList encBool))) := by fun_prop
    satRaw_pt.comp hg
  have hf : ComputableTidilyInPolyTime
      (fun w : List (List (Bool × ℕ)) × (Bool × ℕ) => bits3.filter (fun b => satRaw w.1 w.2.2 b))
      (encPair encCl' encLit) (encList (encList encBool)) :=
    ComputableTidilyInPolyTime.filterWithInput (ComputableTidilyInPolyTime.const _) hs
  have hc : ComputableTidilyInPolyTime (fun w : List (List (Bool × ℕ)) × (Bool × ℕ) => w.2.1)
      (encPair encCl' encLit) encBool := by fun_prop
  exact ComputableTidilyInPolyTime.cond hc hf (ComputableTidilyInPolyTime.const _)

/-- Depth-bounded enumeration of canonical answers. -/
def aListN (cl : List (List (Bool × ℕ))) : ℕ → List (Bool × ℕ) → List (List (List Bool))
  | 0, _ => [[]]
  | n + 1, q => (aOpts cl (q.headD (false, 0))).flatMap fun b => (aListN cl n q.tail).map fun a => b :: a

theorem aListN_eq (cl : List (List (Bool × ℕ))) (q : List (Bool × ℕ)) :
    aListN cl q.length q = aList cl q := by
  induction q with
  | nil => rfl
  | cons x q ih => simp only [List.length_cons, aListN, List.headD_cons, List.tail_cons, ih, aList]

abbrev encQ : List (Bool × ℕ) ↪ List Bool := encList encLit

theorem aListN_pt (n : ℕ) : ComputableTidilyInPolyTime
    (fun w : List (List (Bool × ℕ)) × List (Bool × ℕ) => aListN w.1 n w.2)
    (encPair encCl' encQ) (encList (encList (encList encBool))) := by
  induction n with
  | zero => exact ComputableTidilyInPolyTime.const _
  | succ n ih =>
    simp only [aListN]
    have ho : ComputableTidilyInPolyTime
        (fun w : List (List (Bool × ℕ)) × List (Bool × ℕ) => aOpts w.1 (w.2.headD (false, 0)))
        (encPair encCl' encQ) (encList (encList encBool)) := by
      have hg : ComputableTidilyInPolyTime
          (fun w : List (List (Bool × ℕ)) × List (Bool × ℕ) => (w.1, w.2.headD (false, 0)))
          (encPair encCl' encQ) (encPair encCl' encLit) := by fun_prop
      exact aOpts_pt.comp hg
    have ht : ComputableTidilyInPolyTime
        (fun w : List (List (Bool × ℕ)) × List (Bool × ℕ) => aListN w.1 n w.2.tail)
        (encPair encCl' encQ) (encList (encList (encList encBool))) := by
      have hg : ComputableTidilyInPolyTime
          (fun w : List (List (Bool × ℕ)) × List (Bool × ℕ) => (w.1, w.2.tail))
          (encPair encCl' encQ) (encPair encCl' encQ) := by fun_prop
      exact ih.comp hg
    fun_prop

end SetCoverThreshold.MaxCover.MCT.P_INST


set_option autoImplicit false

open Turing.MultiTapeTM

namespace SetCoverThreshold.MaxCover.MCT.P_INST

section pieces
variable {δ : Type} {encD : δ ↪ List Bool}

theorem qRaw_flat (cl : List (List (Bool × ℕ))) (code : ℕ → ℕ → Bool) (i : ℕ) (r : List (ℕ × ℕ)) :
    qRaw cl code i r = (List.range r.length).map fun j =>
      if code i j then (true, (r.getD j (0, 0)).1)
      else (false, (litAt cl (r.getD j (0, 0)).1 (r.getD j (0, 0)).2).2) := rfl

theorem qRaw_pt (tab : List (List Bool)) : ComputableTidilyInPolyTime
    (fun w : List (List (Bool × ℕ)) × ℕ × List (ℕ × ℕ) => qRaw w.1 (codeOf tab) w.2.1 w.2.2)
    (encPair encCl' (encPair encUnary (encList encCP))) (encList encLit) := by
  simp only [qRaw_flat]
  fun_prop

@[fun_prop] theorem qRaw_pt' (tab : List (List Bool)) {cl : δ → List (List (Bool × ℕ))}
    {i : δ → ℕ} {r : δ → List (ℕ × ℕ)}
    (hcl : ComputableTidilyInPolyTime cl encD encCl')
    (hi : ComputableTidilyInPolyTime i encD encUnary)
    (hr : ComputableTidilyInPolyTime r encD (encList encCP)) :
    ComputableTidilyInPolyTime (fun d => qRaw (cl d) (codeOf tab) (i d) (r d)) encD (encList encLit) :=
  (qRaw_pt tab).comp (hcl.prod (hi.prod hr))

theorem indRaw_flat (code : ℕ → ℕ → Bool) (i : ℕ) (r : List (ℕ × ℕ)) (a : List (List Bool)) :
    indRaw code i r a = (List.range r.length).map fun j =>
      if code i j then (a.getD j []).getD (r.getD j (0, 0)).2 false else (a.getD j []).getD 0 false :=
  rfl

theorem indRaw_pt (tab : List (List Bool)) : ComputableTidilyInPolyTime
    (fun w : ℕ × List (ℕ × ℕ) × List (List Bool) => indRaw (codeOf tab) w.1 w.2.1 w.2.2)
    (encPair encUnary (encPair (encList encCP) (encList (encList encBool)))) (encList encBool) := by
  simp only [indRaw_flat]
  fun_prop

@[fun_prop] theorem indRaw_pt' (tab : List (List Bool)) {i : δ → ℕ} {r : δ → List (ℕ × ℕ)}
    {a : δ → List (List Bool)}
    (hi : ComputableTidilyInPolyTime i encD encUnary)
    (hr : ComputableTidilyInPolyTime r encD (encList encCP))
    (ha : ComputableTidilyInPolyTime a encD (encList (encList encBool))) :
    ComputableTidilyInPolyTime (fun d => indRaw (codeOf tab) (i d) (r d) (a d)) encD (encList encBool) :=
  (indRaw_pt tab).comp (hi.prod (hr.prod ha))

/-- Depth-bounded little-endian value. -/
def labelN : ℕ → List Bool → ℕ
  | 0, _ => 0
  | n + 1, bs => (if bs.headD false then 1 else 0) + 2 * labelN n bs.tail

theorem labelN_eq (bs : List Bool) : labelN bs.length bs = labelRaw bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, labelN, List.headD_cons, List.tail_cons, ih, labelRaw]
    cases b <;> rfl

theorem labelN_pt (n : ℕ) : ComputableTidilyInPolyTime (labelN n) (encList encBool) encUnary := by
  induction n with
  | zero => exact ComputableTidilyInPolyTime.const _
  | succ n ih =>
    simp only [labelN]
    have h2 : ComputableTidilyInPolyTime (fun bs : List Bool => labelN n bs.tail)
        (encList encBool) encUnary := ih.comp (by fun_prop)
    fun_prop

@[fun_prop] theorem labelN_pt' (n : ℕ) {bs : δ → List Bool}
    (h : ComputableTidilyInPolyTime bs encD (encList encBool)) :
    ComputableTidilyInPolyTime (fun d => labelN n (bs d)) encD encUnary :=
  (labelN_pt n).comp h

end pieces

/-! ### The implementation -/

abbrev Pt := List (ℕ × ℕ) × ℕ
abbrev SI := ℕ × List (Bool × ℕ) × List (List Bool)
abbrev encPt' : Pt ↪ List Bool := encPair (encList encCP) encUnary
abbrev encSI : SI ↪ List Bool := encPair encUnary (encPair encQ (encList (encList encBool)))

section impl
variable (ℓ k : ℕ) (tab : List (List Bool))

def memImpl (cl : List (List (Bool × ℕ))) (pt : Pt) (s : SI) : Bool :=
  decide (qRaw cl (codeOf tab) s.1 pt.1 = s.2.1) &&
    decide (((cubeTable k ℓ).getD pt.2 []).getD (labelN ℓ (indRaw (codeOf tab) s.1 pt.1 s.2.2)) 0 = s.1)

def ptsImpl (cl : List (List (Bool × ℕ))) : List Pt :=
  (rsList cl.length ℓ).flatMap fun r => (List.range (k ^ 2 ^ ℓ)).map fun b => (r, b)

def setsImpl (cl : List (List (Bool × ℕ))) : List SI :=
  (List.range k).flatMap fun i =>
    (qList cl.length (3 * cl.length / 5) (codeOf tab) i ℓ).flatMap fun q =>
      (aListN cl ℓ q).map fun a => (i, q, a)

def budImpl (cl : List (List (Bool × ℕ))) : ℕ :=
  ((List.range k).map fun i =>
    (((rsList cl.length ℓ).map (qRaw cl (codeOf tab) i)).eraseDupsBy
      (fun a b => decide (a = b))).length).sum

def implG (cl : List (List (Bool × ℕ))) : List Bool :=
  (ptsImpl ℓ k cl).flatMap (fun _ => [true, true]) ++ false ::
    ((setsImpl ℓ k tab cl).flatMap (fun s =>
      (ptsImpl ℓ k cl).flatMap (fun pt => [true, memImpl ℓ k tab cl pt s]) ++ [false]) ++
      (List.range (budImpl ℓ k tab cl)).flatMap (fun _ => [true, true]))

end impl

end SetCoverThreshold.MaxCover.MCT.P_INST


set_option autoImplicit false

open Turing.MultiTapeTM

namespace SetCoverThreshold.MaxCover.MCT.P_INST

variable (ℓ k : ℕ) (tab : List (List Bool))

theorem memImpl_pt : ComputableTidilyInPolyTime
    (fun w : (List (List (Bool × ℕ)) × Pt) × SI => memImpl ℓ k tab w.1.1 w.1.2 w.2)
    (encPair (encPair encCl' encPt') encSI) encBool := by
  unfold memImpl
  have hT : ComputableTidilyInPolyTime
      (fun w : (List (List (Bool × ℕ)) × Pt) × SI => (cubeTable k ℓ).getD w.1.2.2 [])
      (encPair (encPair encCl' encPt') encSI) (encList encUnary) :=
    listGetD_pt' (encA := encList encUnary) [] (ComputableTidilyInPolyTime.const _) (by fun_prop)
  fun_prop

theorem ptsImpl_pt : ComputableTidilyInPolyTime (ptsImpl ℓ k) encCl' (encList encPt') := by
  unfold ptsImpl
  have h : ComputableTidilyInPolyTime (fun cl : List (List (Bool × ℕ)) => rsList cl.length ℓ)
      encCl' (encList (encList encCP)) := (rsList_pt ℓ).comp (by fun_prop)
  fun_prop

theorem setsImpl_pt : ComputableTidilyInPolyTime (setsImpl ℓ k tab) encCl' (encList encSI) := by
  unfold setsImpl
  apply ComputableTidilyInPolyTime.flatMapConst
  intro i _
  have hq : ComputableTidilyInPolyTime
      (fun cl : List (List (Bool × ℕ)) => qList cl.length (3 * cl.length / 5) (codeOf tab) i ℓ)
      encCl' (encList encQ) := (qList_pt tab i ℓ).comp (by fun_prop)
  have ha : ComputableTidilyInPolyTime
      (fun p : List (List (Bool × ℕ)) × List (Bool × ℕ) => aListN p.1 ℓ p.2)
      (encPair encCl' encQ) (encList (encList (encList encBool))) := aListN_pt ℓ
  have hm : ComputableTidilyInPolyTime
      (fun p : List (List (Bool × ℕ)) × List (Bool × ℕ) => (aListN p.1 ℓ p.2).map fun a => (i, p.2, a))
      (encPair encCl' encQ) (encList encSI) := by fun_prop
  exact ComputableTidilyInPolyTime.flatMapWithInput hq hm

theorem sumConst_pt {γ ι : Type} {encIn : γ ↪ List Bool} (l : List ι) {f : γ → ι → ℕ}
    (hf : ∀ i ∈ l, ComputableTidilyInPolyTime (fun x => f x i) encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => (l.map (f x)).sum) encIn encUnary := by
  induction l with
  | nil => exact ComputableTidilyInPolyTime.const _
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hf a (List.mem_cons_self ..)
    have h2 := ih (fun b hb => hf b (List.mem_cons_of_mem _ hb))
    exact ComputableTidilyInPolyTime.unary_add.comp (h1.prod h2)

theorem budImpl_pt : ComputableTidilyInPolyTime (budImpl ℓ k tab) encCl' encUnary := by
  unfold budImpl
  apply sumConst_pt
  intro i _
  have hl : ComputableTidilyInPolyTime
      (fun cl : List (List (Bool × ℕ)) => (rsList cl.length ℓ).map (qRaw cl (codeOf tab) i))
      encCl' (encList encQ) := by
    have h : ComputableTidilyInPolyTime (fun cl : List (List (Bool × ℕ)) => rsList cl.length ℓ)
        encCl' (encList (encList encCP)) := (rsList_pt ℓ).comp (by fun_prop)
    fun_prop
  have he : ComputableInPolyTime
      (fun cl : List (List (Bool × ℕ)) =>
        ((rsList cl.length ℓ).map (qRaw cl (codeOf tab) i)).eraseDupsBy (fun a b => decide (a = b)))
      encCl' (encList encQ) :=
    ComputableInPolyTime.eraseDupsByWithInput (r := fun _ a b => decide (a = b)) (.of_tidy hl)
      (.of_tidy (by fun_prop))
  exact (ComputableTidilyInPolyTime.length_list encQ).comp he.tidy

theorem implG_pt : ComputableTidilyInPolyTime (implG ℓ k tab) encCl' (encList encBool) := by
  have hp := ptsImpl_pt ℓ k
  have hs := setsImpl_pt ℓ k tab
  have hb := budImpl_pt ℓ k tab
  have hm := memImpl_pt ℓ k tab
  have hp' : ComputableTidilyInPolyTime (fun w : List (List (Bool × ℕ)) × SI => ptsImpl ℓ k w.1)
      (encPair encCl' encSI) (encList encPt') := hp.comp (ComputableTidilyInPolyTime.fst _ _)
  have hg : ComputableTidilyInPolyTime
      (fun p : (List (List (Bool × ℕ)) × SI) × Pt => ((p.1.1, p.2), p.1.2))
      (encPair (encPair encCl' encSI) encPt') (encPair (encPair encCl' encPt') encSI) := by
    fun_prop
  have hm' := hm.comp hg
  have hpair : ComputableTidilyInPolyTime
      (fun p : (List (List (Bool × ℕ)) × SI) × Pt => [true, memImpl ℓ k tab p.1.1 p.2 p.1.2])
      (encPair (encPair encCl' encSI) encPt') (encList encBool) :=
    ComputableTidilyInPolyTime.cons' (ComputableTidilyInPolyTime.const true)
      (ComputableTidilyInPolyTime.cons' hm' (ComputableTidilyInPolyTime.const []))
  have hfm := ComputableTidilyInPolyTime.flatMapWithInput
    (f := fun (w : List (List (Bool × ℕ)) × SI) pt => [true, memImpl ℓ k tab w.1 pt w.2]) hp' hpair
  have hin : ComputableTidilyInPolyTime
      (fun w : List (List (Bool × ℕ)) × SI =>
        (ptsImpl ℓ k w.1).flatMap (fun pt => [true, memImpl ℓ k tab w.1 pt w.2]) ++ [false])
      (encPair encCl' encSI) (encList encBool) :=
    ComputableTidilyInPolyTime.listAppend' hfm (ComputableTidilyInPolyTime.const [false])
  have h2 := ComputableTidilyInPolyTime.flatMapWithInput (f := fun cl (s : SI) =>
    (ptsImpl ℓ k cl).flatMap (fun pt => [true, memImpl ℓ k tab cl pt s]) ++ [false]) hs hin
  have h1 : ComputableTidilyInPolyTime
      (fun cl : List (List (Bool × ℕ)) => (ptsImpl ℓ k cl).flatMap (fun _ => [true, true]))
      encCl' (encList encBool) :=
    ComputableTidilyInPolyTime.flatMapWithInput (f := fun _ _ => [true, true]) hp
      (ComputableTidilyInPolyTime.const _)
  have hr : ComputableTidilyInPolyTime
      (fun cl : List (List (Bool × ℕ)) => List.range (budImpl ℓ k tab cl)) encCl' (encList encUnary) :=
    ComputableTidilyInPolyTime.range.comp hb
  have h3 : ComputableTidilyInPolyTime
      (fun cl : List (List (Bool × ℕ)) => (List.range (budImpl ℓ k tab cl)).flatMap (fun _ => [true, true]))
      encCl' (encList encBool) :=
    ComputableTidilyInPolyTime.flatMapWithInput (f := fun _ _ => [true, true]) hr
      (ComputableTidilyInPolyTime.const _)
  have h23 := ComputableTidilyInPolyTime.listAppend' h2 h3
  have hc := ComputableTidilyInPolyTime.cons' (ComputableTidilyInPolyTime.const (encIn := encCl') false) h23
  exact ComputableTidilyInPolyTime.listAppend' h1 hc

end SetCoverThreshold.MaxCover.MCT.P_INST


set_option autoImplicit false

open Turing.MultiTapeTM

namespace SetCoverThreshold.MaxCover.MCT.P_INST

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem ofFn_get_map {α β : Type} (l : List α) (g : α → β) :
    List.ofFn (fun i : Fin l.length => g (l.get i)) = l.map g := by
  apply List.ext_getElem <;> simp

theorem encOB_append (a b : List (Option Bool)) : encOB (a ++ b) = encOB a ++ encOB b := by
  simp [encOB, List.flatMap_append]

theorem encOB_cons_none (l : List (Option Bool)) : encOB (none :: l) = false :: encOB l := rfl

theorem encOB_flatMap {α : Type} (l : List α) (f : α → List (Option Bool)) :
    encOB (l.flatMap f) = l.flatMap (fun a => encOB (f a)) := by
  simp [encOB, List.flatMap_assoc]

theorem encOB_map_some {α : Type} (l : List α) (f : α → Bool) :
    encOB (l.map fun a => some (f a)) = l.flatMap (fun a => [true, f a]) := by
  simp [encOB, List.flatMap_map]

theorem encOB_replicate (n : ℕ) {α : Type} (l : List α) (h : l.length = n) :
    encOB (List.replicate n (some true)) = l.flatMap (fun _ => [true, true]) := by
  subst h
  rw [← List.map_const', encOB_map_some (f := fun _ => true)]

theorem encOB_encodeOB_mk {α σ : Type} (l : List α) (S : List σ) (m : α → σ → Bool) (B : ℕ) :
    encOB (encodeOB ⟨l.length, S.map fun s =>
      Finset.univ.filter fun i : Fin l.length => m (l.get i) s = true, B⟩) =
      l.flatMap (fun _ => [true, true]) ++ false ::
        (S.flatMap (fun s => l.flatMap (fun pt => [true, m pt s]) ++ [false]) ++
          (List.range B).flatMap (fun _ => [true, true])) := by
  unfold encodeOB
  simp only
  rw [encOB_append, encOB_append, encOB_cons_none, encOB_flatMap,
    encOB_replicate _ l rfl, encOB_replicate B (List.range B) (by simp)]
  simp only [List.append_assoc, List.cons_append]
  congr 2
  congr 1
  rw [List.flatMap_map]
  apply flatMap_congr'
  intro s _
  rw [encOB_append]
  have : (List.ofFn fun x : Fin l.length =>
      some (decide (x ∈ Finset.univ.filter fun i : Fin l.length => m (l.get i) s = true))) =
      l.map (fun pt => some (m pt s)) := by
    rw [← ofFn_get_map]
    congr 1
    funext x
    simp
  rw [this, encOB_map_some]
  rfl

/-! ### Spec equalities -/

theorem length_mem_qList (M nv : ℕ) (code : ℕ → ℕ → Bool) (i : ℕ) :
    ∀ (L : ℕ), ∀ q ∈ qList M nv code i L, q.length = L := by
  intro L
  induction L with
  | zero => intro q hq; simp [qList] at hq; simp [hq]
  | succ L ih =>
    intro q hq
    simp only [qList, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨r, hr, o, _, rfl⟩ := hq
    simp [ih r hr]

theorem length_mem_rsList (M : ℕ) : ∀ (L : ℕ), ∀ r ∈ rsList M L, r.length = L := by
  intro L
  induction L with
  | zero => intro q hq; simp [rsList] at hq; simp [hq]
  | succ L ih =>
    intro q hq
    simp only [rsList, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨r, hr, o, _, rfl⟩ := hq
    simp [ih r hr]

variable (ℓ k : ℕ) (tab : List (List Bool))

theorem setsImpl_eq (cl : List (List (Bool × ℕ))) :
    setsImpl ℓ k tab cl = setList cl ℓ k (codeOf tab) := by
  unfold setsImpl setList
  apply flatMap_congr'
  intro i _
  apply flatMap_congr'
  intro q hq
  rw [← length_mem_qList _ _ _ _ _ q hq, aListN_eq]

theorem memImpl_eq (cl : List (List (Bool × ℕ))) (pt : Pt) (s : SI)
    (hpt : pt ∈ rawPts cl ℓ (k ^ 2 ^ ℓ)) :
    memImpl ℓ k tab cl pt s = memRaw cl (codeOf tab) (cubeTable k ℓ) pt s := by
  have hlen : pt.1.length = ℓ := by
    simp only [rawPts, List.mem_flatMap, List.mem_map] at hpt
    obtain ⟨r, hr, b, _, rfl⟩ := hpt
    exact length_mem_rsList _ _ r hr
  have hind : (indRaw (codeOf tab) s.1 pt.1 s.2.2).length = ℓ := by
    simp [indRaw, hlen]
  unfold memImpl memRaw
  rw [← hind, labelN_eq]

theorem eraseDups_length {α : Type} [DecidableEq α] (l : List α) :
    (l.eraseDupsBy (fun a b => decide (a = b))).length = l.dedup.length := by
  have h1 := List.nodup_eraseDupsBy_eq l
  have h2 : (l.eraseDupsBy (fun a b => decide (a = b))).toFinset = l.dedup.toFinset := by
    ext a
    simp [List.mem_eraseDupsBy_eq]
  rw [← List.toFinset_card_of_nodup h1, ← List.toFinset_card_of_nodup (List.nodup_dedup l), h2]

theorem budImpl_eq (cl : List (List (Bool × ℕ))) :
    budImpl ℓ k tab cl = budgetRaw cl ℓ k (codeOf tab) := by
  unfold budImpl budgetRaw
  simp only [eraseDups_length]

theorem implG_eq (cl : List (List (Bool × ℕ))) :
    implG ℓ k tab cl = encOB (encodeOB (mcRaw cl ℓ k tab)) := by
  unfold mcRaw
  rw [encOB_encodeOB_mk]
  unfold implG
  rw [setsImpl_eq, budImpl_eq]
  congr 3
  apply flatMap_congr'
  intro s _
  congr 1
  apply flatMap_congr'
  intro pt hpt
  rw [memImpl_eq ℓ k tab cl pt s hpt]

end SetCoverThreshold.MaxCover.MCT.P_INST


set_option autoImplicit false

open Turing.MultiTapeTM CookPvsNP

theorem SetCoverThreshold.MaxCover.MCT.build_exists_pf (ℓ k : ℕ) (tab : List (List Bool)) :
    ∃ G : List (List (Bool × ℕ)) → List Bool,
      ComputableInPolyTime G (encList (encList (encPair encBool encUnary))) encBits ∧
      ∀ cl, G cl = encOB (encodeOB (mcRaw cl ℓ k tab)) := by
  refine ⟨SetCoverThreshold.MaxCover.MCT.P_INST.implG ℓ k tab, ?_,
    SetCoverThreshold.MaxCover.MCT.P_INST.implG_eq ℓ k tab⟩
  have h1 := ComputableInPolyTime.of_tidy (SetCoverThreshold.MaxCover.MCT.P_INST.implG_pt ℓ k tab)
  exact (bits_encList_polyTime encBool).2.comp h1

theorem SetCoverThreshold.MaxCover.MCT.decide_exists_pf (ℓ m P Q : ℕ) :
    ∃ h : List (List (Bool × ℕ)) × List Bool → List Bool,
      ComputableInPolyTime h (encPair (encList (encList (encPair encBool encUnary))) encBits) encBits ∧
      ∀ cl t, h (cl, t) = [decide (P * ((3 * cl.length) ^ ℓ * m) ≤ Q * t.length)] := by
  refine ⟨fun p => [decide (P * ((3 * p.1.length) ^ ℓ * m) ≤ Q * p.2.length)], ?_, fun _ _ => rfl⟩
  apply ComputableInPolyTime.of_tidy
  have hM : ComputableTidilyInPolyTime
      (fun p : List (List (Bool × ℕ)) × List Bool => P * ((3 * p.1.length) ^ ℓ * m))
      (encPair (encList (encList (encPair encBool encUnary))) encBits) encUnary := by
    have hl : ComputableTidilyInPolyTime (fun p : List (List (Bool × ℕ)) × List Bool => p.1.length)
        (encPair (encList (encList (encPair encBool encUnary))) encBits) encUnary := by fun_prop
    have h3 := ComputableTidilyInPolyTime.unary_mul.comp
      ((ComputableTidilyInPolyTime.const (encMid := encUnary) 3).prod hl)
    have hp := (ComputableTidilyInPolyTime.unary_pow ℓ).comp h3
    have hm := ComputableTidilyInPolyTime.unary_mul.comp
      (hp.prod (ComputableTidilyInPolyTime.const (encMid := encUnary) m))
    exact ComputableTidilyInPolyTime.unary_mul.comp
      ((ComputableTidilyInPolyTime.const (encMid := encUnary) P).prod hm)
  have hT : ComputableTidilyInPolyTime
      (fun p : List (List (Bool × ℕ)) × List Bool => Q * p.2.length)
      (encPair (encList (encList (encPair encBool encUnary))) encBits) encUnary := by
    have hl : ComputableTidilyInPolyTime (fun p : List (List (Bool × ℕ)) × List Bool => p.2.length)
        (encPair (encList (encList (encPair encBool encUnary))) encBits) encUnary :=
      (ComputableTidilyInPolyTime.length_bits).comp (ComputableTidilyInPolyTime.snd _ _)
    exact ComputableTidilyInPolyTime.unary_mul.comp
      ((ComputableTidilyInPolyTime.const (encMid := encUnary) Q).prod hl)
  exact ComputableTidilyInPolyTime.bitsCons (ComputableTidilyInPolyTime.unary_le' hM hT)
    (ComputableTidilyInPolyTime.const [])


open SetCoverThreshold.MaxCover.MCT Turing.MultiTapeTM CookPvsNP in
theorem solution (ℓ m P Q : ℕ) :
    ∃ h : List (List (Bool × ℕ)) × List Bool → List Bool,
      ComputableInPolyTime h (encPair (encList (encList (encPair encBool encUnary))) encBits) encBits ∧
      ∀ cl t, h (cl, t) = [decide (P * ((3 * cl.length) ^ ℓ * m) ≤ Q * t.length)] :=
  SetCoverThreshold.MaxCover.MCT.decide_exists_pf ℓ m P Q
