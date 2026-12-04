-- Prove2me | solution 1 for NearOptOWF.claim_4_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:08:34.04731+00:00
-- url     : https://prove2.me/submissions/ff02e5b9-4ceb-4298-8bf3-c953bd5a9158

import Mathlib
import Definitions.hex_21.hex_49.Def_LaconicBarrier_MCircuit
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Definitions.hex_6d.hex_11.Def_NearOptOWF_obfPad
import Definitions.hex_bf.hex_b2.Def_NearOptOWF_accepts
import Definitions.hex_99.hex_37.Def_LaconicBarrier_coinAvg
import Definitions.hex_e2.hex_04.Def_NearOptOWF_MIOScheme_IsSubexpIO
import Definitions.hex_84.hex_1a.Def_NearOptOWF_PPRF_IsSubexpPPRF
import Definitions.hex_92.hex_16.Def_NearOptOWF_comp
import Definitions.hex_1b.hex_05.Def_NearOptOWF_famH
import Definitions.hex_52.hex_f6.Def_NearOptOWF_famHprime

section
namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Formula

/-- The value of one gate on the wire values. -/
def gval (vals : List Bool) : Gate → Bool
  | .const b => b
  | .not i => !(vals.getD i false)
  | .and i j => vals.getD i false && vals.getD j false
  | .or i j => vals.getD i false || vals.getD j false

def runG (gs : List Gate) (vals : List Bool) : List Bool :=
  gs.foldl (fun vals g => vals ++ [gval vals g]) vals

lemma wires_eq {n : ℕ} (C : MCircuit n) (x : List Bool) : C.wires x = runG C.base.gates x := by
  unfold MCircuit.wires runG
  congr 1

lemma runG_append (gs hs : List Gate) (v : List Bool) : runG (gs ++ hs) v = runG hs (runG gs v) := by
  simp [runG, List.foldl_append]

lemma runG_length (gs : List Gate) (v : List Bool) : (runG gs v).length = v.length + gs.length := by
  induction gs generalizing v with
  | nil => simp [runG]
  | cons g gs ih =>
    have : runG (g :: gs) v = runG gs (v ++ [gval v g]) := rfl
    rw [this, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

lemma runG_prefix (gs : List Gate) (v : List Bool) : v <+: runG gs v := by
  induction gs generalizing v with
  | nil => simp [runG]
  | cons g gs ih =>
    have : runG (g :: gs) v = runG gs (v ++ [gval v g]) := rfl
    rw [this]
    exact (List.prefix_append _ _).trans (ih _)

lemma runG_getD_lt (gs : List Gate) (v : List Bool) (i : ℕ) (h : i < v.length) :
    (runG gs v).getD i false = v.getD i false := by
  obtain ⟨t, ht⟩ := runG_prefix gs v
  rw [← ht, List.getD_append _ _ _ _ h]

/-- Well-formedness relative to `n` inputs: gate `g` reads only wires `< n + g`. -/
def WF (n : ℕ) (gs : List Gate) : Prop :=
  ∀ (g : ℕ) (hg : g < gs.length), ∀ i ∈ (gs[g]).refs, i < n + g

lemma WF_nil (n : ℕ) : WF n [] := by
  intro g hg; simp at hg

lemma WF_snoc {n : ℕ} {gs : List Gate} (h : WF n gs) (g : Gate)
    (hg : ∀ i ∈ g.refs, i < n + gs.length) : WF n (gs ++ [g]) := by
  intro k hk i hi
  by_cases hk' : k < gs.length
  · rw [List.getElem_append_left hk'] at hi
    exact h k hk' i hi
  · have : k = gs.length := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hk; omega
    subst this
    simp at hi
    exact hg i hi

inductive Fm where
  | var (i : ℕ)
  | tru
  | neg (a : Fm)
  | conj (a b : Fm)
  | disj (a b : Fm)

def Fm.ev (x : List Bool) : Fm → Bool
  | .var i => x.getD i false
  | .tru => true
  | .neg a => !(a.ev x)
  | .conj a b => a.ev x && b.ev x
  | .disj a b => a.ev x || b.ev x

def Fm.sz : Fm → ℕ
  | .var _ => 1
  | .tru => 1
  | .neg a => a.sz + 1
  | .conj a b => a.sz + b.sz + 1
  | .disj a b => a.sz + b.sz + 1

def Fm.Below (n : ℕ) : Fm → Prop
  | .var i => i < n
  | .tru => True
  | .neg a => a.Below n
  | .conj a b => a.Below n ∧ b.Below n
  | .disj a b => a.Below n ∧ b.Below n

/-- Append to `gs` the gates computing the formula; return the new gate list and the output wire. -/
def Fm.comp (n : ℕ) : Fm → List Gate → List Gate × ℕ
  | .var i, gs => (gs ++ [.or i i], n + gs.length)
  | .tru, gs => (gs ++ [.const true], n + gs.length)
  | .neg a, gs =>
      let r := a.comp n gs
      (r.1 ++ [.not r.2], n + r.1.length)
  | .conj a b, gs =>
      let r := a.comp n gs
      let s := b.comp n r.1
      (s.1 ++ [.and r.2 s.2], n + s.1.length)
  | .disj a b, gs =>
      let r := a.comp n gs
      let s := b.comp n r.1
      (s.1 ++ [.or r.2 s.2], n + s.1.length)

lemma step_spec (gs1 : List Gate) (g : Gate) (x : List Bool) (n : ℕ) (hx : x.length = n) :
    (runG (gs1 ++ [g]) x).getD (n + gs1.length) false = gval (runG gs1 x) g := by
  rw [runG_append]
  have : runG [g] (runG gs1 x) = runG gs1 x ++ [gval (runG gs1 x) g] := rfl
  rw [this, List.getD_append_right _ _ _ _ (by rw [runG_length]; omega)]
  rw [runG_length, hx]
  simp

lemma comp_spec (n : ℕ) (x : List Bool) (hx : x.length = n) (f : Fm) :
    ∀ gs : List Gate, WF n gs → f.Below n →
      WF n (f.comp n gs).1 ∧ gs <+: (f.comp n gs).1 ∧
      (f.comp n gs).1.length = gs.length + f.sz ∧
      (f.comp n gs).2 < n + (f.comp n gs).1.length ∧
      (runG (f.comp n gs).1 x).getD (f.comp n gs).2 false = f.ev x := by
  induction f with
  | var i =>
    intro gs hgs hb
    simp only [Fm.Below] at hb
    refine ⟨WF_snoc hgs _ (by simp [Gate.refs]; omega), List.prefix_append _ _, by simp [Fm.comp, Fm.sz],
      by simp [Fm.comp], ?_⟩
    simp only [Fm.comp]
    rw [step_spec _ _ _ _ hx]
    simp only [gval, Bool.or_self, Fm.ev]
    exact runG_getD_lt _ _ _ (by omega)
  | tru =>
    intro gs hgs _
    refine ⟨WF_snoc hgs _ (by simp [Gate.refs]), List.prefix_append _ _, by simp [Fm.comp, Fm.sz],
      by simp [Fm.comp], ?_⟩
    simp only [Fm.comp]
    rw [step_spec _ _ _ _ hx]
    rfl
  | neg a iha =>
    intro gs hgs hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := iha gs hgs hb
    refine ⟨WF_snoc h1 _ (by simpa [Gate.refs] using h4), h2.trans (List.prefix_append _ _),
      by simp [Fm.comp, Fm.sz, h3, Nat.add_assoc], by simp [Fm.comp], ?_⟩
    simp only [Fm.comp]
    rw [step_spec _ _ _ _ hx]
    simp only [gval, h5, Fm.ev]
  | conj a b iha ihb =>
    intro gs hgs hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := iha gs hgs hb.1
    obtain ⟨k1, k2, k3, k4, k5⟩ := ihb _ h1 hb.2
    have hlt : (a.comp n gs).2 < n + (b.comp n (a.comp n gs).1).1.length := by
      have := k2.length_le; omega
    have hkeep : (runG (b.comp n (a.comp n gs).1).1 x).getD (a.comp n gs).2 false = a.ev x := by
      obtain ⟨t, ht⟩ := k2
      rw [← ht, runG_append, runG_getD_lt _ _ _ (by rw [runG_length]; omega)]
      exact h5
    refine ⟨WF_snoc k1 _ (by simp [Gate.refs]; exact ⟨hlt, k4⟩),
      (h2.trans k2).trans (List.prefix_append _ _),
      by simp [Fm.comp, Fm.sz, k3, h3]; omega, by simp [Fm.comp], ?_⟩
    simp only [Fm.comp]
    rw [step_spec _ _ _ _ hx]
    simp only [gval, hkeep, k5, Fm.ev]
  | disj a b iha ihb =>
    intro gs hgs hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := iha gs hgs hb.1
    obtain ⟨k1, k2, k3, k4, k5⟩ := ihb _ h1 hb.2
    have hlt : (a.comp n gs).2 < n + (b.comp n (a.comp n gs).1).1.length := by
      have := k2.length_le; omega
    have hkeep : (runG (b.comp n (a.comp n gs).1).1 x).getD (a.comp n gs).2 false = a.ev x := by
      obtain ⟨t, ht⟩ := k2
      rw [← ht, runG_append, runG_getD_lt _ _ _ (by rw [runG_length]; omega)]
      exact h5
    refine ⟨WF_snoc k1 _ (by simp [Gate.refs]; exact ⟨hlt, k4⟩),
      (h2.trans k2).trans (List.prefix_append _ _),
      by simp [Fm.comp, Fm.sz, k3, h3]; omega, by simp [Fm.comp], ?_⟩
    simp only [Fm.comp]
    rw [step_spec _ _ _ _ hx]
    simp only [gval, hkeep, k5, Fm.ev]

/-- Big conjunction. -/
def conjL : List Fm → Fm
  | [] => .tru
  | f :: fs => .conj f (conjL fs)

lemma conjL_ev (x : List Bool) (l : List Fm) : (conjL l).ev x = true ↔ ∀ f ∈ l, f.ev x = true := by
  induction l with
  | nil => simp [conjL, Fm.ev]
  | cons a l ih => simp [conjL, Fm.ev, ih]

lemma conjL_below (n : ℕ) (l : List Fm) (h : ∀ f ∈ l, f.Below n) : (conjL l).Below n := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    exact ⟨h a (by simp), ih (fun f hf => h f (by simp [hf]))⟩

lemma conjL_sz (l : List Fm) (B : ℕ) (h : ∀ f ∈ l, f.sz ≤ B) : (conjL l).sz ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp [conjL, Fm.sz]
  | cons a l ih =>
    simp only [conjL, Fm.sz, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun f hf => h f (by simp [hf]))
    rw [Nat.add_mul]
    omega

end Dev.Formula
end NearOptOWF
end

section
/-!
# A time-bounded oracle machine (empty oracle) is simulated by a polynomial-size circuit

The `P ⊆ P/poly` construction (Arora–Barak, Theorem 6.6): one layer of gates per time step over a
window of tape cells, for both tapes.
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Compiler
open Dev.Formula

/-! ## Formula helpers -/

def fls : Fm := .neg .tru

@[simp] lemma fls_ev (x : List Bool) : fls.ev x = false := rfl
@[simp] lemma fls_sz : fls.sz = 2 := rfl
lemma fls_below (n : ℕ) : fls.Below n := trivial

def lit (P : Prop) [Decidable P] : Fm := if P then .tru else fls

@[simp] lemma lit_ev (P : Prop) [Decidable P] (x : List Bool) : (lit P).ev x = decide P := by
  unfold lit; split <;> simp [Fm.ev, *]

lemma lit_sz (P : Prop) [Decidable P] : (lit P).sz ≤ 2 := by
  unfold lit; split <;> simp [Fm.sz]

lemma lit_below (n : ℕ) (P : Prop) [Decidable P] : (lit P).Below n := by
  unfold lit; split
  · trivial
  · exact fls_below n

def disjL : List Fm → Fm
  | [] => fls
  | f :: fs => .disj f (disjL fs)

lemma disjL_ev (x : List Bool) (l : List Fm) :
    (disjL l).ev x = true ↔ ∃ f ∈ l, f.ev x = true := by
  induction l with
  | nil => simp [disjL]
  | cons a l ih => simp [disjL, Fm.ev, ih]

lemma disjL_below (n : ℕ) (l : List Fm) (h : ∀ f ∈ l, f.Below n) : (disjL l).Below n := by
  induction l with
  | nil => exact fls_below n
  | cons a l ih => exact ⟨h a (by simp), ih (fun f hf => h f (by simp [hf]))⟩

lemma disjL_sz (l : List Fm) (B : ℕ) (h : ∀ f ∈ l, f.sz ≤ B) :
    (disjL l).sz ≤ l.length * (B + 1) + 2 := by
  induction l with
  | nil => simp [disjL]
  | cons a l ih =>
    simp only [disjL, Fm.sz, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun f hf => h f (by simp [hf]))
    rw [Nat.add_mul]
    omega

noncomputable def bigOr {α : Type} [Fintype α] (f : α → Fm) : Fm :=
  disjL (Finset.univ.toList.map f)

lemma bigOr_ev {α : Type} [Fintype α] (f : α → Fm) (x : List Bool) :
    (bigOr f).ev x = true ↔ ∃ a, (f a).ev x = true := by
  simp [bigOr, disjL_ev]

lemma bigOr_below {α : Type} [Fintype α] (n : ℕ) (f : α → Fm) (h : ∀ a, (f a).Below n) :
    (bigOr f).Below n := by
  apply disjL_below
  intro g hg
  simp only [List.mem_map] at hg
  obtain ⟨a, _, rfl⟩ := hg
  exact h a

lemma bigOr_sz {α : Type} [Fintype α] (f : α → Fm) (B : ℕ) (h : ∀ a, (f a).sz ≤ B) :
    (bigOr f).sz ≤ Fintype.card α * (B + 1) + 2 := by
  have := disjL_sz (Finset.univ.toList.map f) B (by
    intro g hg
    simp only [List.mem_map] at hg
    obtain ⟨a, _, rfl⟩ := hg
    exact h a)
  simpa [bigOr] using this

/-! ## Appending a layer of gates -/

lemma WF_append {n : ℕ} {gs hs : List Gate} (h1 : WF n gs) (h2 : WF (n + gs.length) hs) :
    WF n (gs ++ hs) := by
  intro g hg i hi
  by_cases h : g < gs.length
  · rw [List.getElem_append_left h] at hi
    exact h1 g h i hi
  · rw [List.getElem_append_right (by omega)] at hi
    have := h2 (g - gs.length) (by simp at hg; omega) i hi
    omega

lemma compile_list (m : ℕ) (fs : List Fm) (hfs : ∀ f ∈ fs, f.Below m) :
    ∀ gs : List Gate, WF m gs →
      ∃ hs : List Gate, ∃ os : List ℕ, WF m hs ∧ gs <+: hs ∧
        hs.length = gs.length + (fs.map Fm.sz).sum ∧ os.length = fs.length ∧
        (∀ o ∈ os, o < m + hs.length) ∧
        ∀ x : List Bool, x.length = m →
          os.map (fun o => (runG hs x).getD o false) = fs.map (fun f => f.ev x) := by
  induction fs with
  | nil =>
    intro gs hgs
    exact ⟨gs, [], hgs, List.prefix_refl _, by simp, rfl, by simp, by simp⟩
  | cons f fs ih =>
    intro gs hgs
    have hb : f.Below m := hfs f (by simp)
    have c0 := comp_spec m (List.replicate m false) (by simp) f gs hgs hb
    obtain ⟨hs, os, k1, k2, k3, k4, k5, k6⟩ :=
      ih (fun g hg => hfs g (by simp [hg])) (f.comp m gs).1 c0.1
    have hlt : (f.comp m gs).2 < m + hs.length := by
      have := k2.length_le
      have := c0.2.2.2.1
      omega
    refine ⟨hs, (f.comp m gs).2 :: os, k1, c0.2.1.trans k2, ?_, by simp [k4], ?_, ?_⟩
    · rw [k3, c0.2.2.1]; simp [Nat.add_assoc]
    · intro o ho
      rcases List.mem_cons.1 ho with rfl | ho
      · exact hlt
      · exact k5 o ho
    · intro x hx
      have c := comp_spec m x hx f gs hgs hb
      simp only [List.map_cons]
      rw [k6 x hx]
      congr 1
      obtain ⟨t, ht⟩ := k2
      rw [← ht, runG_append, runG_getD_lt _ _ _ (by rw [runG_length, hx]; exact c.2.2.2.1)]
      exact c.2.2.2.2

/-- Appending to `gs` a layer that computes the family `fs` of formulas in the wires of `gs`. -/
lemma layer {κ : Type} [Fintype κ] (n : ℕ) (gs : List Gate) (hgs : WF n gs) (fs : κ → Fm)
    (hfs : ∀ k, (fs k).Below (n + gs.length)) (B : ℕ) (hB : ∀ k, (fs k).sz ≤ B) :
    ∃ gs' : List Gate, ∃ w : κ → ℕ, WF n gs' ∧
      gs'.length ≤ gs.length + Fintype.card κ * B ∧
      (∀ k, w k < n + gs'.length) ∧
      ∀ x : List Bool, x.length = n → ∀ k, (runG gs' x).getD (w k) false = (fs k).ev (runG gs x) := by
  classical
  set e := Fintype.equivFin κ with he
  set l : List Fm := List.ofFn (fun i => fs (e.symm i)) with hl
  have hlb : ∀ f ∈ l, f.Below (n + gs.length) := by
    intro f hf
    rw [hl, List.mem_ofFn] at hf
    obtain ⟨i, rfl⟩ := hf
    exact hfs _
  obtain ⟨hs, os, k1, _, k3, k4, k5, k6⟩ := compile_list (n + gs.length) l hlb [] (WF_nil _)
  have hol : os.length = Fintype.card κ := by rw [k4, hl, List.length_ofFn]
  have hsum : (l.map Fm.sz).sum ≤ Fintype.card κ * B := by
    have := List.sum_le_card_nsmul (l.map Fm.sz) B (by
      intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨f, hf, rfl⟩ := ha
      rw [hl, List.mem_ofFn] at hf
      obtain ⟨i, rfl⟩ := hf
      exact hB _)
    simpa [hl] using this
  refine ⟨gs ++ hs, fun k => os[(e k).val]'(by rw [hol]; exact (e k).isLt),
    WF_append hgs k1, ?_, ?_, ?_⟩
  · simp only [List.length_append, k3, List.length_nil]; omega
  · intro k
    have := k5 _ (List.getElem_mem (l := os) (n := (e k).val) (by rw [hol]; exact (e k).isLt))
    simp only [List.length_append]; omega
  · intro x hx k
    have hx' : (runG gs x).length = n + gs.length := by rw [runG_length, hx]
    have h := k6 _ hx'
    rw [runG_append]
    have hi : (e k).val < os.length := by rw [hol]; exact (e k).isLt
    have h' := congrArg (fun L => L[(e k).val]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at h'
    have hk : l[(e k).val]? = some (fs k) := by
      rw [hl, List.getElem?_ofFn]
      simp [(e k).isLt]
    rw [hk] at h'
    simpa using h'

/-! ## The flat description of configurations -/

structure ACfg (M : OracleTM) where
  q : M.Q
  h : Bool → ℤ
  f : Bool → ℤ → Option M.Γ

def mv : CookPvsNP.Move → Fin 3
  | .left => 0
  | .right => 2

/-- New state and, for each tape (`false` work, `true` query), written symbol and move. -/
def trans (M : OracleTM) (q : M.Q) (a b : Option M.Γ) : M.Q × (Bool → Option M.Γ × Fin 3) :=
  if q = M.qaccept ∨ q = M.qreject then (q, fun τ => (cond τ b a, 1))
  else if q = M.qquery then (M.qno, fun τ => (cond τ b a, 1))
  else
    let r := M.δ q a b
    (r.1, fun τ => cond τ (r.2.2.1, mv r.2.2.2) (r.2.1.1, mv r.2.1.2))

def cur {M : OracleTM} (c : ACfg M) : M.Q × (Bool → Option M.Γ × Fin 3) :=
  trans M c.q (c.f false (c.h false)) (c.f true (c.h true))

def astep {M : OracleTM} (c : ACfg M) : ACfg M where
  q := (cur c).1
  h := fun τ => c.h τ + (((cur c).2 τ).2.val : ℤ) - 1
  f := fun τ => Function.update (c.f τ) (c.h τ) ((cur c).2 τ).1

structure Rep {Γ : Type} (t : Tape Γ) (h : ℤ) (f : ℤ → Option Γ) : Prop where
  hd : t.head = f h
  lf : ∀ k : ℕ, t.left.getD k none = f (h - 1 - k)
  rt : ∀ k : ℕ, t.right.getD k none = f (h + 1 + k)

lemma rep_stay {Γ : Type} {t : Tape Γ} {h : ℤ} {f : ℤ → Option Γ} (r : Rep t h f) (d : Fin 3)
    (hd : d = 1) : Rep t (h + (d.val : ℤ) - 1) (Function.update f h t.head) := by
  subst hd
  have e1 : h + ((1 : Fin 3).val : ℤ) - 1 = h := by simp
  have e2 : Function.update f h t.head = f := by rw [r.hd, Function.update_eq_self]
  rw [e1, e2]; exact r

lemma rep_move {Γ : Type} {t : Tape Γ} {h : ℤ} {f : ℤ → Option Γ} (r : Rep t h f)
    (s : Option Γ) (m : CookPvsNP.Move) :
    Rep (t.move s m) (h + ((mv m).val : ℤ) - 1) (Function.update f h s) := by
  cases m with
  | right =>
    have e : h + ((mv .right).val : ℤ) - 1 = h + 1 := by
      have : (mv .right).val = 2 := rfl
      rw [this]; push_cast; ring
    rw [e]
    refine ⟨?_, ?_, ?_⟩
    · show t.right.headD none = _
      rw [Function.update_of_ne (by omega)]
      have := r.rt 0
      simp only [Nat.cast_zero, add_zero] at this
      rw [← this]
      cases t.right <;> rfl
    · intro k
      show (s :: t.left).getD k none = _
      cases k with
      | zero => simp
      | succ k =>
        rw [List.getD_cons_succ, r.lf, Function.update_of_ne (by omega)]
        congr 1; push_cast; ring
    · intro k
      show t.right.tail.getD k none = _
      have : t.right.tail.getD k none = t.right.getD (k + 1) none := by
        cases t.right <;> simp
      rw [this, r.rt, Function.update_of_ne (by omega)]
      congr 1; push_cast; ring
  | left =>
    have e : h + ((mv .left).val : ℤ) - 1 = h - 1 := by
      have : (mv .left).val = 0 := rfl
      rw [this]; push_cast; ring
    rw [e]
    have key : (t.move s .left).head = t.left.getD 0 none ∧
        (∀ k, (t.move s .left).left.getD k none = t.left.getD (k + 1) none) ∧
        (t.move s .left).right = s :: t.right := by
      obtain ⟨l, a, rr⟩ := t
      cases l <;> simp [Tape.move]
    refine ⟨?_, ?_, ?_⟩
    · rw [key.1, r.lf, Function.update_of_ne (by omega)]
      simp
    · intro k
      rw [key.2.1, r.lf, Function.update_of_ne (by omega)]
      congr 1; push_cast; ring
    · intro k
      rw [key.2.2]
      cases k with
      | zero => simp
      | succ k =>
        rw [List.getD_cons_succ, r.rt, Function.update_of_ne (by omega)]
        congr 1; push_cast; ring

structure Sim {M : OracleTM} (c : M.Cfg) (a : ACfg M) : Prop where
  st : c.state = a.q
  wk : Rep c.work (a.h false) (a.f false)
  qu : Rep c.query (a.h true) (a.f true)

lemma sim_step (M : OracleTM) (c : M.Cfg) (a : ACfg M) (s : Sim c a) :
    Sim (M.step ∅ c) (astep a) := by
  have hw : c.work.head = a.f false (a.h false) := s.wk.hd
  have hq : c.query.head = a.f true (a.h true) := s.qu.hd
  have hcur : cur a = trans M c.state c.work.head c.query.head := by
    unfold cur; rw [s.st, hw, hq]
  have stay : ∀ q' : M.Q, cur a = (q', fun τ => (cond τ c.query.head c.work.head, 1)) →
      Sim { c with state := q' } (astep a) := by
    intro q' h
    refine ⟨?_, ?_, ?_⟩
    · simp [astep, h]
    · simpa only [astep, h, cond_false] using rep_stay s.wk 1 rfl
    · simpa only [astep, h, cond_true] using rep_stay s.qu 1 rfl
  unfold OracleTM.step
  split_ifs with h1 h2 h3
  · exact stay c.state (by rw [hcur]; unfold trans; rw [if_pos h1])
  · exact absurd h3 (Set.notMem_empty _)
  · exact stay M.qno (by rw [hcur]; unfold trans; rw [if_neg h1, if_pos h2])
  · have h : cur a = ((M.δ c.state c.work.head c.query.head).1, fun τ =>
        cond τ ((M.δ c.state c.work.head c.query.head).2.2.1,
            mv (M.δ c.state c.work.head c.query.head).2.2.2)
          ((M.δ c.state c.work.head c.query.head).2.1.1,
            mv (M.δ c.state c.work.head c.query.head).2.1.2)) := by
      rw [hcur]; unfold trans; rw [if_neg h1, if_neg h2]
    refine ⟨?_, ?_, ?_⟩
    · simp [astep, h]
    · simpa only [astep, h, cond_false] using rep_move s.wk _ _
    · simpa only [astep, h, cond_true] using rep_move s.qu _ _

lemma sim_iter (M : OracleTM) (c : M.Cfg) (a : ACfg M) (s : Sim c a) (t : ℕ) :
    Sim (M.run ∅ t c) (astep^[t] a) := by
  unfold OracleTM.run
  induction t with
  | zero => exact s
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact sim_step M _ _ ih

/-! ## Initial configuration -/

def initTape (M : OracleTM) (e : List (Option Bool)) (z : ℤ) : Option M.Γ :=
  if 0 ≤ z then (e.map (fun s => some (M.ι s))).getD z.toNat none else none

def ainit (M : OracleTM) (e : List (Option Bool)) : ACfg M where
  q := M.q₀
  h := fun _ => 0
  f := fun τ z => cond τ none (initTape M e z)

lemma sim_init (M : OracleTM) (e : List (Option Bool)) : Sim (M.init e) (ainit M e) := by
  refine ⟨rfl, ?_, ?_⟩
  · set l := e.map (fun s => some (M.ι s)) with hl
    refine ⟨?_, ?_, ?_⟩
    · show l.headD none = initTape M e 0
      unfold initTape
      rw [if_pos le_rfl, ← hl]
      cases l <;> rfl
    · intro k
      show ([] : List (Option M.Γ)).getD k none = initTape M e (0 - 1 - k)
      unfold initTape
      rw [if_neg (by omega)]
      simp
    · intro k
      show l.tail.getD k none = initTape M e (0 + 1 + k)
      unfold initTape
      have : (0 + 1 + (k : ℤ)).toNat = k + 1 := by omega
      rw [if_pos (by omega), this, ← hl]
      cases l <;> simp
  · exact ⟨rfl, fun k => by simp [OracleTM.init, ainit], fun k => by simp [OracleTM.init, ainit]⟩

structure Inv {M : OracleTM} (N t : ℕ) (a : ACfg M) : Prop where
  lo : ∀ τ, -(t : ℤ) ≤ a.h τ
  hi : ∀ τ, a.h τ ≤ t
  supp : ∀ τ z, a.f τ z ≠ none → -(t : ℤ) ≤ z ∧ z ≤ (N : ℤ) + t

lemma inv_init (M : OracleTM) (N : ℕ) (e : List (Option Bool)) (he : e.length ≤ N) :
    Inv N 0 (ainit M e) := by
  refine ⟨fun _ => by simp [ainit], fun _ => by simp [ainit], ?_⟩
  intro τ z hz
  cases τ
  · simp only [ainit, cond_false, initTape] at hz
    split_ifs at hz with h0
    · by_cases hlt : z.toNat < e.length
      · omega
      · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hlt)] at hz
        exact absurd rfl hz
    · exact absurd rfl hz
  · exact absurd rfl hz

lemma inv_step {M : OracleTM} {N t : ℕ} {a : ACfg M} (i : Inv N t a) : Inv N (t + 1) (astep a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro τ
    have := i.lo τ
    simp only [astep]
    push_cast
    omega
  · intro τ
    have := i.hi τ
    have := ((cur a).2 τ).2.isLt
    simp only [astep]
    push_cast
    omega
  · intro τ z hz
    simp only [astep] at hz
    by_cases h : z = a.h τ
    · have := i.lo τ
      have := i.hi τ
      push_cast
      omega
    · rw [Function.update_of_ne h] at hz
      have := i.supp τ z hz
      push_cast
      omega

lemma inv_iter (M : OracleTM) (N : ℕ) (e : List (Option Bool)) (he : e.length ≤ N) (t : ℕ) :
    Inv N t (astep^[t] (ainit M e)) := by
  induction t with
  | zero => exact inv_init M N e he
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact inv_step ih

/-! ## Wires of one time layer -/

section Layers
variable (M : OracleTM) (N T : ℕ)

/-- Width of the window of tape cells. -/
abbrev Wd : ℕ := N + 2 * T + 3

/-- The tape position of window cell `p`. -/
def pos (p : Fin (Wd N T)) : ℤ := (p.val : ℤ) - (T + 1)

lemma exists_pos (z : ℤ) (h1 : -((T : ℤ) + 1) ≤ z) (h2 : z ≤ (N : ℤ) + T + 1) :
    ∃ p : Fin (Wd N T), pos N T p = z := by
  refine ⟨⟨(z + (T + 1)).toNat, by unfold Wd; omega⟩, ?_⟩
  unfold pos
  simp only
  omega

/-- Names of the wires of a layer: the state, and per tape and cell the head flag (`none`) and the
symbol indicators (`some s`). -/
abbrev Key : Type := M.Q ⊕ (Bool × Fin (Wd N T) × Option (Option M.Γ))

def val (a : ACfg M) : Key M N T → Bool
  | .inl q => decide (a.q = q)
  | .inr (τ, p, none) => decide (a.h τ = pos N T p)
  | .inr (τ, p, some s) => decide (a.f τ (pos N T p) = s)

variable (w : Key M N T → ℕ)

noncomputable def Hd (τ : Bool) (z : ℤ) : Fm :=
  bigOr (fun p : Fin (Wd N T) => if pos N T p = z then .var (w (.inr (τ, p, none))) else fls)

noncomputable def scan (τ : Bool) (s : Option M.Γ) : Fm :=
  bigOr (fun p : Fin (Wd N T) =>
    .conj (.var (w (.inr (τ, p, none)))) (.var (w (.inr (τ, p, some s)))))

noncomputable def T3 (x : M.Q × Option M.Γ × Option M.Γ) : Fm :=
  .conj (.var (w (.inl x.1))) (.conj (scan M N T w false x.2.1) (scan M N T w true x.2.2))

noncomputable def sel (P : M.Q × (Bool → Option M.Γ × Fin 3) → Prop) [DecidablePred P] : Fm :=
  bigOr (fun x : M.Q × Option M.Γ × Option M.Γ =>
    if P (trans M x.1 x.2.1 x.2.2) then T3 M N T w x else fls)

noncomputable def nextF : Key M N T → Fm
  | .inl q => sel M N T w (fun r => r.1 = q)
  | .inr (τ, p, none) =>
      .disj (.conj (Hd M N T w τ (pos N T p - 1)) (sel M N T w (fun r => (r.2 τ).2 = 2)))
        (.disj (.conj (Hd M N T w τ (pos N T p)) (sel M N T w (fun r => (r.2 τ).2 = 1)))
          (.conj (Hd M N T w τ (pos N T p + 1)) (sel M N T w (fun r => (r.2 τ).2 = 0))))
  | .inr (τ, p, some s) =>
      .disj (.conj (Hd M N T w τ (pos N T p)) (sel M N T w (fun r => (r.2 τ).1 = s)))
        (.conj (.neg (Hd M N T w τ (pos N T p))) (.var (w (.inr (τ, p, some s)))))

variable (a : ACfg M) (x : List Bool)

lemma Hd_ev (hw : ∀ k, x.getD (w k) false = val M N T a k) (τ : Bool) (z : ℤ)
    (h1 : -((T : ℤ) + 1) ≤ a.h τ) (h2 : a.h τ ≤ (N : ℤ) + T + 1) :
    (Hd M N T w τ z).ev x = decide (a.h τ = z) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Hd, bigOr_ev]
  constructor
  · rintro ⟨p, hp⟩
    split_ifs at hp with h
    · simp only [Fm.ev, hw, val, decide_eq_true_iff] at hp
      exact hp.trans h
    · simp at hp
  · intro h
    obtain ⟨p, hp⟩ := exists_pos N T _ h1 h2
    refine ⟨p, ?_⟩
    rw [if_pos (hp.trans h)]
    simp only [Fm.ev, hw, val, hp, decide_true]

lemma scan_ev (hw : ∀ k, x.getD (w k) false = val M N T a k) (τ : Bool) (s : Option M.Γ)
    (h1 : -((T : ℤ) + 1) ≤ a.h τ) (h2 : a.h τ ≤ (N : ℤ) + T + 1) :
    (scan M N T w τ s).ev x = decide (a.f τ (a.h τ) = s) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, scan, bigOr_ev]
  simp only [Fm.ev, hw, val, Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨p, hp, hs⟩
    rw [hp]; exact hs
  · intro h
    obtain ⟨p, hp⟩ := exists_pos N T _ h1 h2
    exact ⟨p, hp.symm, by rw [hp]; exact h⟩

lemma sel_ev (hw : ∀ k, x.getD (w k) false = val M N T a k)
    (hh : ∀ τ, -((T : ℤ) + 1) ≤ a.h τ ∧ a.h τ ≤ (N : ℤ) + T + 1)
    (P : M.Q × (Bool → Option M.Γ × Fin 3) → Prop) [DecidablePred P] :
    (sel M N T w P).ev x = decide (P (cur a)) := by
  have key : ∀ y : M.Q × Option M.Γ × Option M.Γ, (T3 M N T w y).ev x = true ↔
      y = (a.q, a.f false (a.h false), a.f true (a.h true)) := by
    intro y
    obtain ⟨q, s, t⟩ := y
    simp only [T3, Fm.ev, scan_ev M N T w a x hw _ _ (hh _).1 (hh _).2, hw, val,
      Bool.and_eq_true, decide_eq_true_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, h2.symm, h3.symm⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, h2.symm, h3.symm⟩
  rw [Bool.eq_iff_iff, decide_eq_true_iff, sel, bigOr_ev]
  constructor
  · rintro ⟨y, hy⟩
    split_ifs at hy with h
    · rw [key] at hy
      subst hy
      exact h
    · simp at hy
  · intro h
    refine ⟨(a.q, a.f false (a.h false), a.f true (a.h true)), ?_⟩
    simp only
    rw [if_pos (by exact h), key]

lemma nextF_ev (hw : ∀ k, x.getD (w k) false = val M N T a k)
    (hh : ∀ τ, -((T : ℤ) + 1) ≤ a.h τ ∧ a.h τ ≤ (N : ℤ) + T + 1) (k : Key M N T) :
    (nextF M N T w k).ev x = val M N T (astep a) k := by
  have hH : ∀ τ z, (Hd M N T w τ z).ev x = decide (a.h τ = z) :=
    fun τ z => Hd_ev M N T w a x hw τ z (hh τ).1 (hh τ).2
  have hS := fun (P : M.Q × (Bool → Option M.Γ × Fin 3) → Prop) [DecidablePred P] =>
    sel_ev M N T w a x hw hh P
  rcases k with q | ⟨τ, p, _ | s⟩
  · show (sel M N T w (fun r => r.1 = q)).ev x = decide ((astep a).q = q)
    rw [hS]
    exact decide_eq_decide.2 Iff.rfl
  · show _ = decide ((astep a).h τ = pos N T p)
    simp only [nextF, Fm.ev, hH, hS]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]
    have key : ∀ d : Fin 3, (a.h τ + (d.val : ℤ) - 1 = pos N T p) ↔
        (a.h τ = pos N T p - 1 ∧ d = 2) ∨ (a.h τ = pos N T p ∧ d = 1) ∨
          (a.h τ = pos N T p + 1 ∧ d = 0) := by
      intro d
      have h3 : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases h3 with rfl | rfl | rfl <;> simp <;> omega
    exact (key ((cur a).2 τ).2).symm
  · show _ = decide ((astep a).f τ (pos N T p) = s)
    simp only [nextF, Fm.ev, hH, hS, hw, val]
    by_cases h : a.h τ = pos N T p
    · have e : (astep a).f τ (pos N T p) = ((cur a).2 τ).1 := by
        show Function.update (a.f τ) (a.h τ) ((cur a).2 τ).1 (pos N T p) = _
        rw [← h, Function.update_self]
      simp [e, h]
    · have e : (astep a).f τ (pos N T p) = a.f τ (pos N T p) :=
        Function.update_of_ne (Ne.symm h) _ _
      simp [e, h]

lemma Hd_below (n : ℕ) (hn : ∀ k, w k < n) (τ : Bool) (z : ℤ) : (Hd M N T w τ z).Below n := by
  apply bigOr_below
  intro p
  split_ifs
  · exact hn _
  · exact fls_below n

lemma scan_below (n : ℕ) (hn : ∀ k, w k < n) (τ : Bool) (s : Option M.Γ) :
    (scan M N T w τ s).Below n :=
  bigOr_below _ _ (fun _ => ⟨hn _, hn _⟩)

lemma sel_below (n : ℕ) (hn : ∀ k, w k < n)
    (P : M.Q × (Bool → Option M.Γ × Fin 3) → Prop) [DecidablePred P] :
    (sel M N T w P).Below n := by
  apply bigOr_below
  intro y
  split_ifs
  · exact ⟨hn _, scan_below M N T w n hn _ _, scan_below M N T w n hn _ _⟩
  · exact fls_below n

lemma nextF_below (n : ℕ) (hn : ∀ k, w k < n) (k : Key M N T) : (nextF M N T w k).Below n := by
  have hH := Hd_below M N T w n hn
  have hS := fun (P : M.Q × (Bool → Option M.Γ × Fin 3) → Prop) [DecidablePred P] =>
    sel_below M N T w n hn P
  rcases k with q | ⟨τ, p, _ | s⟩
  · exact sel_below M N T w n hn (fun r => r.1 = q)
  · exact ⟨⟨hH _ _, hS _⟩, ⟨hH _ _, hS _⟩, ⟨hH _ _, hS _⟩⟩
  · exact ⟨⟨hH _ _, hS _⟩, hH _ _, hn _⟩

lemma Hd_sz (τ : Bool) (z : ℤ) : (Hd M N T w τ z).sz ≤ 3 * Wd N T + 2 := by
  have := bigOr_sz (fun p : Fin (Wd N T) =>
    if pos N T p = z then Fm.var (w (.inr (τ, p, none))) else fls) 2 (by
      intro p; split_ifs <;> simp [Fm.sz])
  rw [Fintype.card_fin] at this
  unfold Hd
  omega

lemma scan_sz (τ : Bool) (s : Option M.Γ) : (scan M N T w τ s).sz ≤ 4 * Wd N T + 2 := by
  have := bigOr_sz (fun p : Fin (Wd N T) =>
    Fm.conj (.var (w (.inr (τ, p, none)))) (.var (w (.inr (τ, p, some s))))) 3 (by
      intro p; simp [Fm.sz])
  rw [Fintype.card_fin] at this
  unfold scan
  omega

/-- The number of (state, work symbol, query symbol) triples. -/
abbrev Kt : ℕ := Fintype.card (M.Q × Option M.Γ × Option M.Γ)

lemma sel_sz (P : M.Q × (Bool → Option M.Γ × Fin 3) → Prop) [DecidablePred P] :
    (sel M N T w P).sz ≤ Kt M * (8 * Wd N T + 8) + 2 := by
  have := bigOr_sz (fun x : M.Q × Option M.Γ × Option M.Γ =>
    if P (trans M x.1 x.2.1 x.2.2) then T3 M N T w x else fls) (8 * Wd N T + 7) (by
      intro y
      split_ifs
      · have h1 := scan_sz M N T w false y.2.1
        have h2 := scan_sz M N T w true y.2.2
        simp only [T3, Fm.sz]
        omega
      · simp)
  exact this

/-- Per-formula size bound of a time layer, divided by the width. -/
abbrev Aconst : ℕ := 100 * (Kt M + 1)

lemma nextF_sz (k : Key M N T) : (nextF M N T w k).sz ≤ Aconst M * Wd N T := by
  have hW : 3 ≤ Wd N T := by unfold Wd; omega
  have hH := Hd_sz M N T w
  have hS := fun (P : M.Q × (Bool → Option M.Γ × Fin 3) → Prop) [DecidablePred P] =>
    sel_sz M N T w P
  have hSb : Kt M * (8 * Wd N T + 8) + 2 ≤ 11 * (Kt M * Wd N T) + 2 := by
    have : Kt M * (8 * Wd N T + 8) ≤ Kt M * (11 * Wd N T) := Nat.mul_le_mul_left _ (by omega)
    rw [show 11 * (Kt M * Wd N T) = Kt M * (11 * Wd N T) by ring]
    omega
  have hA : Aconst M * Wd N T = 100 * (Kt M * Wd N T) + 100 * Wd N T := by
    unfold Aconst; ring
  rw [hA]
  rcases k with q | ⟨τ, p, _ | s⟩
  · have := hS (fun r => r.1 = q)
    simp only [nextF]
    omega
  · have h1 := hH τ (pos N T p - 1)
    have h2 := hH τ (pos N T p)
    have h3 := hH τ (pos N T p + 1)
    have s1 := hS (fun r => (r.2 τ).2 = 2)
    have s2 := hS (fun r => (r.2 τ).2 = 1)
    have s3 := hS (fun r => (r.2 τ).2 = 0)
    simp only [nextF, Fm.sz]
    omega
  · have h2 := hH τ (pos N T p)
    have s1 := hS (fun r => (r.2 τ).1 = s)
    simp only [nextF, Fm.sz]
    omega

/-! ## The initial layer -/

/-- Input bit `i`, read as `false` beyond the input. -/
def inp (i : ℕ) : Fm := if i < N then .var i else fls

lemma inp_ev (i : ℕ) (x : List Bool) (hx : x.length = N) : (inp N i).ev x = x.getD i false := by
  unfold inp
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by omega)]; rfl

lemma inp_below (i : ℕ) : (inp N i).Below N := by
  unfold inp
  split_ifs with h
  · exact h
  · exact fls_below N

lemma inp_sz (i : ℕ) : (inp N i).sz ≤ 2 := by
  unfold inp; split_ifs <;> simp [Fm.sz]

/-- Some input bit at position `≥ i` is set. -/
noncomputable def suff (i : ℕ) : Fm :=
  bigOr (fun k : Fin N => if i ≤ k.val then .var k.val else fls)

lemma suff_ev (i : ℕ) (x : List Bool) :
    (suff N i).ev x = true ↔ ∃ k, k < N ∧ i ≤ k ∧ x.getD k false = true := by
  rw [suff, bigOr_ev]
  constructor
  · rintro ⟨k, hk⟩
    split_ifs at hk with h
    · exact ⟨k.val, k.isLt, h, hk⟩
    · simp at hk
  · rintro ⟨k, h1, h2, h3⟩
    refine ⟨⟨k, h1⟩, ?_⟩
    simp only
    rw [if_pos h2]
    exact h3

lemma suff_below (i : ℕ) : (suff N i).Below N := by
  apply bigOr_below
  intro k
  split_ifs
  · exact k.isLt
  · exact fls_below N

lemma suff_sz (i : ℕ) : (suff N i).sz ≤ 3 * N + 2 := by
  have := bigOr_sz (fun k : Fin N => if i ≤ k.val then Fm.var k.val else fls) 2 (by
    intro k; split_ifs <;> simp [Fm.sz])
  rw [Fintype.card_fin] at this
  unfold suff
  omega

/-- Work-tape cell `j ≥ 0` holds the non-blank symbol `g` initially. -/
noncomputable def symF (j : ℕ) (g : M.Γ) : Fm :=
  .conj (suff N (2 * j + 3))
    (.disj (.conj (inp N (2 * j)) (.conj (inp N (2 * j + 1)) (lit (M.ι (some true) = g))))
      (.disj (.conj (inp N (2 * j)) (.conj (.neg (inp N (2 * j + 1))) (lit (M.ι (some false) = g))))
        (.conj (.neg (inp N (2 * j))) (lit (M.ι none = g)))))

noncomputable def cellF (j : ℕ) : Option M.Γ → Fm
  | none => .neg (suff N (2 * j + 3))
  | some g => symF M N j g

noncomputable def initF : Key M N T → Fm
  | .inl q => lit (M.q₀ = q)
  | .inr (_, p, none) => lit ((0 : ℤ) = pos N T p)
  | .inr (true, _, some s) => lit (none = s)
  | .inr (false, p, some s) =>
      if 0 ≤ pos N T p then cellF M N (pos N T p).toNat s else lit (none = s)

lemma cellF_below (j : ℕ) (s : Option M.Γ) : (cellF M N j s).Below N := by
  cases s with
  | none => exact suff_below N _
  | some g =>
    have hi := inp_below N
    exact ⟨suff_below N _, ⟨hi _, hi _, lit_below _ _⟩, ⟨hi _, hi _, lit_below _ _⟩,
      hi (2 * j), lit_below _ _⟩

lemma initF_below (k : Key M N T) : (initF M N T k).Below N := by
  rcases k with q | ⟨τ, p, _ | s⟩
  · exact lit_below _ _
  · exact lit_below _ _
  · cases τ
    · simp only [initF]
      split_ifs
      · exact cellF_below M N _ _
      · exact lit_below _ _
    · exact lit_below _ _

lemma initF_sz (k : Key M N T) : (initF M N T k).sz ≤ Aconst M * Wd N T := by
  have hW : 3 ≤ Wd N T := by unfold Wd; omega
  have hNW : N ≤ Wd N T := by unfold Wd; omega
  have hA : 100 * Wd N T ≤ Aconst M * Wd N T :=
    Nat.mul_le_mul_right _ (by unfold Aconst; omega)
  refine le_trans ?_ hA
  have hlit : ∀ (P : Prop) [Decidable P], (lit P).sz ≤ 100 * Wd N T :=
    fun P _ => le_trans (lit_sz P) (by omega)
  have hcell : ∀ j s, (cellF M N j s).sz ≤ 100 * Wd N T := by
    intro j s
    have hs := suff_sz N (2 * j + 3)
    cases s with
    | none => simp only [cellF, Fm.sz]; omega
    | some g =>
      have h1 := inp_sz N (2 * j)
      have h2 := inp_sz N (2 * j + 1)
      have l1 := lit_sz (M.ι (some true) = g)
      have l2 := lit_sz (M.ι (some false) = g)
      have l3 := lit_sz (M.ι none = g)
      simp only [cellF, symF, Fm.sz]
      omega
  rcases k with q | ⟨τ, p, _ | s⟩
  · exact hlit _
  · exact hlit _
  · cases τ
    · simp only [initF]
      split_ifs
      · exact hcell _ _
      · exact hlit _
    · exact hlit _

end Layers

/-! ## The input encoding -/

def blk : Option Bool → List Bool
  | none => [false, false]
  | some b => [true, b]

lemma tup_cons (u : List Bool) (l : List (List Bool)) :
    QAdvFew.PoQOracle.tup (u :: l) =
      (u.map some ++ [none]).flatMap blk ++ QAdvFew.PoQOracle.tup l := by
  have h : ∀ u : List Bool, (u.map some).flatMap blk = u.flatMap (fun b => [true, b]) := by
    intro u
    induction u with
    | nil => rfl
    | cons b u ih => simp [blk, ih]
  unfold QAdvFew.PoQOracle.tup
  rw [List.flatMap_cons, List.flatMap_append, h]
  simp [blk]

lemma tup_eq : ∀ w : List (List Bool), w ≠ [] →
    QAdvFew.PoQOracle.tup w = (tupleEnc w ++ [none]).flatMap blk
  | [], h => absurd rfl h
  | [u], _ => by
    rw [tup_cons]
    have : tupleEnc [u] = u.map some := by simp [tupleEnc, List.intercalate]
    rw [this]
    simp [QAdvFew.PoQOracle.tup]
  | u :: v :: l, _ => by
    rw [tup_cons, tup_eq (v :: l) (by simp), ← List.flatMap_append]
    have : tupleEnc (u :: v :: l) = u.map some ++ [none] ++ tupleEnc (v :: l) := by
      simp [tupleEnc, List.intercalate]
    rw [this]
    simp [List.append_assoc]

lemma blk_length (l : List (Option Bool)) : (l.flatMap blk).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : (blk a).length = 2 := by cases a <;> rfl
    simp [List.flatMap_cons, ih, this]
    omega

lemma blk_get (l : List (Option Bool)) :
    ∀ (j : ℕ) (hj : j < l.length), (l.flatMap blk).getD (2 * j) false = (l[j]).isSome ∧
      (l.flatMap blk).getD (2 * j + 1) false = (l[j]).getD false := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons a l ih =>
    intro j hj
    have ha : ∃ p q, blk a = [p, q] ∧ p = a.isSome ∧ q = a.getD false := by
      cases a <;> simp [blk]
    obtain ⟨p, q, h1, h2, h3⟩ := ha
    cases j with
    | zero => simp [List.flatMap_cons, h1, h2, h3]
    | succ j =>
      have := ih j (by simpa using hj)
      have e1 : 2 * (j + 1) = (2 * j) + 1 + 1 := by ring
      have e2 : 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 := by ring
      rw [e2, e1]
      simp only [List.flatMap_cons, h1, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getElem_cons_succ]
      exact this

lemma tup_length_ge (w : List (List Bool)) :
    (tupleEnc w).length ≤ (QAdvFew.PoQOracle.tup w).length := by
  by_cases h : w = []
  · subst h; simp [tupleEnc, List.intercalate, QAdvFew.PoQOracle.tup]
  · rw [tup_eq w h, blk_length]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

lemma padIn_eq (N : ℕ) (s : List Bool) (h : s.length < N) :
    padIn N s = s ++ true :: List.replicate (N - s.length - 1) false := by
  unfold padIn
  rw [List.take_append, List.take_of_length_le h.le]
  congr 1
  obtain ⟨m, hm⟩ : ∃ m, N - s.length = m + 1 := ⟨N - s.length - 1, by omega⟩
  rw [hm, List.take_succ_cons, List.take_replicate]
  congr 2
  omega

section Pad
variable (N : ℕ) (s : List Bool) (h : s.length < N)
include h

lemma padIn_length : (padIn N s).length = N := by
  rw [padIn_eq N s h]; simp; omega

lemma padIn_lt (k : ℕ) (hk : k < s.length) : (padIn N s).getD k false = s.getD k false := by
  rw [padIn_eq N s h, List.getD_append _ _ _ _ hk]

lemma padIn_mark : (padIn N s).getD s.length false = true := by
  rw [padIn_eq N s h, List.getD_append_right _ _ _ _ le_rfl]
  simp

lemma padIn_gt (k : ℕ) (hk : s.length < k) : (padIn N s).getD k false = false := by
  rw [padIn_eq N s h, List.getD_append_right _ _ _ _ hk.le]
  obtain ⟨m, hm⟩ : ∃ m, k - s.length = m + 1 := ⟨k - s.length - 1, by omega⟩
  rw [hm, List.getD_cons_succ]
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

lemma suff_pad (i : ℕ) : (suff N i).ev (padIn N s) = true ↔ i ≤ s.length := by
  rw [suff_ev]
  constructor
  · rintro ⟨k, _, h2, h3⟩
    by_contra hc
    rw [padIn_gt N s h k (by omega)] at h3
    exact Bool.false_ne_true h3
  · intro hi
    exact ⟨s.length, h, hi, padIn_mark N s h⟩

end Pad

section Init
variable (M : OracleTM) (N T : ℕ) (w : List (List Bool))
  (hlen : (QAdvFew.PoQOracle.tup w).length < N)
include hlen

lemma cellF_ev (j : ℕ) (s : Option M.Γ) :
    (cellF M N j s).ev (padIn N (QAdvFew.PoQOracle.tup w)) =
      decide (((tupleEnc w).map (fun c => some (M.ι c))).getD j none = s) := by
  set x := padIn N (QAdvFew.PoQOracle.tup w) with hx
  have hxl : x.length = N := padIn_length N _ hlen
  have hS : (suff N (2 * j + 3)).ev x = decide (j < (tupleEnc w).length) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hx, suff_pad N _ hlen]
    by_cases hw : w = []
    · subst hw; simp [tupleEnc, List.intercalate, QAdvFew.PoQOracle.tup]
    · rw [tup_eq w hw, blk_length]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  by_cases hj : j < (tupleEnc w).length
  · have hw : w ≠ [] := by
      rintro rfl
      simp [tupleEnc, List.intercalate] at hj
    have hget : ((tupleEnc w).map (fun c => some (M.ι c))).getD j none
        = some (M.ι (tupleEnc w)[j]) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
    have hj' : j < (tupleEnc w ++ [none]).length := by simp; omega
    have hb := blk_get (tupleEnc w ++ [none]) j hj'
    rw [← tup_eq w hw, List.getElem_append_left hj] at hb
    have hl : 2 * j + 1 < (QAdvFew.PoQOracle.tup w).length := by
      rw [tup_eq w hw, blk_length]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have h0 : (inp N (2 * j)).ev x = ((tupleEnc w)[j]).isSome := by
      rw [inp_ev N _ x hxl, hx, padIn_lt N _ hlen _ (by omega), hb.1]
    have h1 : (inp N (2 * j + 1)).ev x = ((tupleEnc w)[j]).getD false := by
      rw [inp_ev N _ x hxl, hx, padIn_lt N _ hlen _ hl, hb.2]
    rw [hget]
    cases s with
    | none => simp [cellF, Fm.ev, hS, hj]
    | some g =>
      simp only [cellF, symF, Fm.ev, hS, h0, h1, lit_ev, hj, decide_true, Bool.true_and,
        Option.some.injEq]
      rcases (tupleEnc w)[j] with _ | b
      · simp
      · cases b <;> simp
  · have hget : ((tupleEnc w).map (fun c => some (M.ι c))).getD j none = none := by
      rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hj)]
    rw [hget]
    cases s with
    | none => simp [cellF, Fm.ev, hS, hj]
    | some g => simp [cellF, symF, Fm.ev, hS, hj]

lemma initF_ev (k : Key M N T) :
    (initF M N T k).ev (padIn N (QAdvFew.PoQOracle.tup w)) = val M N T (ainit M (tupleEnc w)) k := by
  rcases k with q | ⟨τ, p, _ | s⟩
  · simp only [initF, val, ainit, lit_ev]
    exact decide_eq_decide.2 Iff.rfl
  · simp only [initF, val, ainit, lit_ev]
    exact decide_eq_decide.2 Iff.rfl
  · cases τ
    · simp only [initF, val, ainit, cond_false, initTape]
      split_ifs with h0
      · exact cellF_ev M N w hlen _ _
      · simp only [lit_ev]
    · simp only [initF, val, ainit, lit_ev, cond_true]
      exact decide_eq_decide.2 Iff.rfl

end Init

/-! ## All time layers -/

/-- Size of one layer. -/
abbrev layerSize (M : OracleTM) (N T : ℕ) : ℕ :=
  (Fintype.card M.Q + 2 * (Wd N T * (Fintype.card (Option M.Γ) + 1))) * (Aconst M * Wd N T)

lemma card_Key (M : OracleTM) (N T : ℕ) :
    Fintype.card (Key M N T)
      = Fintype.card M.Q + 2 * (Wd N T * (Fintype.card (Option M.Γ) + 1)) := by
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_option]

lemma time_layers (M : OracleTM) (N T : ℕ) (t : ℕ) (ht : t ≤ T) :
    ∃ gs : List Gate, ∃ wm : Key M N T → ℕ, WF N gs ∧
      gs.length ≤ (t + 1) * layerSize M N T ∧
      (∀ k, wm k < N + gs.length) ∧
      ∀ w : List (List Bool), (QAdvFew.PoQOracle.tup w).length < N → ∀ k,
        (runG gs (padIn N (QAdvFew.PoQOracle.tup w))).getD (wm k) false
          = val M N T (astep^[t] (ainit M (tupleEnc w))) k := by
  induction t with
  | zero =>
    obtain ⟨gs, wm, h1, h2, h3, h4⟩ := layer N [] (WF_nil N) (initF M N T)
      (fun k => by simpa using initF_below M N T k) _ (initF_sz M N T)
    refine ⟨gs, wm, h1, ?_, h3, ?_⟩
    · rw [card_Key] at h2
      simpa [layerSize] using h2
    · intro w hw k
      rw [h4 _ (padIn_length N _ hw)]
      exact initF_ev M N T w hw k
  | succ t ih =>
    obtain ⟨gs, wm, h1, h2, h3, h4⟩ := ih (by omega)
    obtain ⟨gs', wm', k1, k2, k3, k4⟩ := layer N gs h1 (nextF M N T wm)
      (fun k => nextF_below M N T wm _ h3 k) _ (nextF_sz M N T wm)
    refine ⟨gs', wm', k1, ?_, k3, ?_⟩
    · rw [card_Key] at k2
      rw [show (t + 1 + 1) * layerSize M N T = (t + 1) * layerSize M N T + layerSize M N T by ring]
      unfold layerSize at h2 ⊢
      omega
    · intro w hw k
      rw [k4 _ (padIn_length N _ hw), Function.iterate_succ_apply']
      have hlen : (tupleEnc w).length ≤ N := le_trans (tup_length_ge w) hw.le
      have inv := inv_iter M N (tupleEnc w) hlen t
      refine nextF_ev M N T wm _ _ (h4 w hw) (fun τ => ?_) k
      have := inv.lo τ
      have := inv.hi τ
      omega

/-! ## The output layer -/

section Out
variable (M : OracleTM) (N T : ℕ) (wm : Key M N T → ℕ)

/-- Cell at position `z` holds the symbol `ι b`. -/
noncomputable def has (z : ℤ) (P : Option M.Γ → Prop) [DecidablePred P] : Fm :=
  bigOr (fun y : Fin (Wd N T) × Option M.Γ =>
    if pos N T y.1 = z ∧ P y.2 then .var (wm (.inr (false, y.1, some y.2))) else fls)

def isBit (s : Option M.Γ) : Prop := s = some (M.ι (some true)) ∨ s = some (M.ι (some false))

instance : DecidablePred (isBit M) := fun s => by unfold isBit; infer_instance

/-- All cells `z, …, z + j` hold bits. -/
noncomputable def runF (z : ℤ) (j : ℕ) : Fm :=
  conjL ((List.range (j + 1)).map (fun i : ℕ => has M N T wm (z + i) (isBit M)))

noncomputable def longF (j : ℕ) : Fm :=
  bigOr (fun p : Fin (Wd N T) =>
    .conj (.var (wm (.inr (false, p, none)))) (runF M N T wm (pos N T p) j))

noncomputable def oneF (j : ℕ) : Fm :=
  bigOr (fun p : Fin (Wd N T) =>
    .conj (.var (wm (.inr (false, p, none))))
      (.conj (runF M N T wm (pos N T p) j)
        (has M N T wm (pos N T p + j) (fun s => s = some (M.ι (some true))))))

noncomputable def prevF : ℕ → Fm
  | 0 => .tru
  | j + 1 => longF M N T wm j

noncomputable def outF (j : ℕ) : Fm :=
  .disj (oneF M N T wm j) (.conj (prevF M N T wm j) (.neg (longF M N T wm j)))

lemma has_below (n : ℕ) (hn : ∀ k, wm k < n) (z : ℤ) (P : Option M.Γ → Prop) [DecidablePred P] :
    (has M N T wm z P).Below n := by
  apply bigOr_below
  intro y
  split_ifs
  · exact hn _
  · exact fls_below n

lemma runF_below (n : ℕ) (hn : ∀ k, wm k < n) (z : ℤ) (j : ℕ) : (runF M N T wm z j).Below n := by
  apply conjL_below
  intro f hf
  simp only [List.mem_map] at hf
  obtain ⟨i, _, rfl⟩ := hf
  exact has_below M N T wm n hn _ _

lemma outF_below (n : ℕ) (hn : ∀ k, wm k < n) (j : ℕ) : (outF M N T wm j).Below n := by
  have hl : ∀ j, (longF M N T wm j).Below n := fun j =>
    bigOr_below _ _ (fun p => ⟨hn _, runF_below M N T wm n hn _ _⟩)
  have ho : (oneF M N T wm j).Below n :=
    bigOr_below _ _ (fun p => ⟨hn _, runF_below M N T wm n hn _ _, has_below M N T wm n hn _ _⟩)
  have hp : (prevF M N T wm j).Below n := by
    cases j with
    | zero => trivial
    | succ j => exact hl j
  exact ⟨ho, hp, hl j⟩

/-- Number of symbols of the full tape alphabet. -/
abbrev Sc : ℕ := Fintype.card (Option M.Γ)

lemma has_sz (z : ℤ) (P : Option M.Γ → Prop) [DecidablePred P] :
    (has M N T wm z P).sz ≤ 3 * (Wd N T * Sc M) + 2 := by
  have := bigOr_sz (fun y : Fin (Wd N T) × Option M.Γ =>
    if pos N T y.1 = z ∧ P y.2 then Fm.var (wm (.inr (false, y.1, some y.2))) else fls) 2 (by
      intro y; split_ifs <;> simp [Fm.sz])
  rw [Fintype.card_prod, Fintype.card_fin] at this
  unfold has Sc
  omega

lemma Sc_pos : 1 ≤ Sc M := Fintype.card_pos

lemma runF_sz (z : ℤ) (j : ℕ) (hj : j < Wd N T) :
    (runF M N T wm z j).sz ≤ 7 * Sc M * Wd N T ^ 2 := by
  have hW : 3 ≤ Wd N T := by unfold Wd; omega
  have hS := Sc_pos M
  have := conjL_sz ((List.range (j + 1)).map (fun i : ℕ => has M N T wm (z + i) (isBit M)))
    (3 * (Wd N T * Sc M) + 2) (by
      intro f hf
      simp only [List.mem_map] at hf
      obtain ⟨i, _, rfl⟩ := hf
      exact has_sz M N T wm _ _)
  rw [List.length_map, List.length_range] at this
  unfold runF
  refine le_trans this ?_
  have h1 : (j + 1) * (3 * (Wd N T * Sc M) + 2 + 1) ≤ Wd N T * (6 * (Wd N T * Sc M)) := by
    apply Nat.mul_le_mul (by omega)
    have : 3 ≤ Wd N T * Sc M := le_trans hW (Nat.le_mul_of_pos_right _ hS)
    omega
  have h2 : 1 ≤ Sc M * Wd N T ^ 2 :=
    Nat.mul_pos hS (Nat.pow_pos (by omega))
  have e : Wd N T * (6 * (Wd N T * Sc M)) = 6 * (Sc M * Wd N T ^ 2) := by ring
  rw [show 7 * Sc M * Wd N T ^ 2 = 7 * (Sc M * Wd N T ^ 2) by ring]
  omega

lemma outF_sz (j : ℕ) (hj : j < Wd N T) :
    (outF M N T wm j).sz ≤ 100 * Sc M * Wd N T ^ 3 := by
  have hW : 3 ≤ Wd N T := by unfold Wd; omega
  have hS := Sc_pos M
  set X := Sc M * Wd N T ^ 2 with hX
  have hXW : Wd N T * Sc M ≤ X := by
    rw [hX, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
  have hX9 : 9 ≤ X := by
    have : 3 ^ 2 ≤ Wd N T ^ 2 := Nat.pow_le_pow_left hW 2
    have h2 : Wd N T ^ 2 ≤ X := Nat.le_mul_of_pos_left _ hS
    omega
  have hr : ∀ z j, j < Wd N T → (runF M N T wm z j).sz ≤ 7 * X := by
    intro z j hj
    have := runF_sz M N T wm z j hj
    rwa [show 7 * Sc M * Wd N T ^ 2 = 7 * X by rw [hX]; ring] at this
  have hl : ∀ j, j < Wd N T → (longF M N T wm j).sz ≤ Wd N T * (10 * X) + 2 := by
    intro j hj
    have := bigOr_sz (fun p : Fin (Wd N T) =>
      Fm.conj (.var (wm (.inr (false, p, none)))) (runF M N T wm (pos N T p) j)) (7 * X + 2) (by
        intro p
        have := hr (pos N T p) j hj
        simp only [Fm.sz]; omega)
    rw [Fintype.card_fin] at this
    unfold longF
    refine le_trans this (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
  have ho : (oneF M N T wm j).sz ≤ Wd N T * (14 * X) + 2 := by
    have := bigOr_sz (fun p : Fin (Wd N T) =>
      Fm.conj (.var (wm (.inr (false, p, none))))
        (.conj (runF M N T wm (pos N T p) j)
          (has M N T wm (pos N T p + j) (fun s => s = some (M.ι (some true))))))
      (10 * X + 5) (by
        intro p
        have h1 := hr (pos N T p) j hj
        have h2 := has_sz M N T wm (pos N T p + j) (fun s => s = some (M.ι (some true)))
        simp only [Fm.sz]; omega)
    rw [Fintype.card_fin] at this
    unfold oneF
    refine le_trans this (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
  have hp : (prevF M N T wm j).sz ≤ Wd N T * (10 * X) + 2 := by
    cases j with
    | zero => simp [prevF, Fm.sz]
    | succ j => exact hl j (by omega)
  have hlj := hl j hj
  have e : 100 * Sc M * Wd N T ^ 3 = 100 * (Wd N T * X) := by rw [hX]; ring
  have e10 : Wd N T * (10 * X) = 10 * (Wd N T * X) := by ring
  have e14 : Wd N T * (14 * X) = 14 * (Wd N T * X) := by ring
  have h27 : 27 ≤ Wd N T * X := Nat.mul_le_mul hW hX9
  simp only [outF, Fm.sz]
  omega

variable (a : ACfg M) (x : List Bool) (hw : ∀ k, x.getD (wm k) false = val M N T a k)
  (inv : Inv N T a)
include hw inv

lemma has_ev (z : ℤ) (P : Option M.Γ → Prop) [DecidablePred P] (hP : ¬ P none) :
    (has M N T wm z P).ev x = decide (P (a.f false z)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, has, bigOr_ev]
  constructor
  · rintro ⟨⟨p, s⟩, h⟩
    split_ifs at h with hc
    · simp only [Fm.ev, hw, val, decide_eq_true_iff] at h
      obtain ⟨h1, h2⟩ := hc
      simp only at h1 h2
      rw [← h1, h]; exact h2
    · simp at h
  · intro h
    have hne : a.f false z ≠ none := fun e => hP (e ▸ h)
    have hz := inv.supp false z hne
    obtain ⟨p, hp⟩ := exists_pos N T z (by omega) (by omega)
    refine ⟨(p, a.f false z), ?_⟩
    simp only
    rw [if_pos ⟨hp, h⟩]
    simp only [Fm.ev, hw, val, hp, decide_true]

lemma runF_ev (z : ℤ) (j : ℕ) :
    (runF M N T wm z j).ev x = true ↔ ∀ i ≤ j, isBit M (a.f false (z + i)) := by
  have hn : ¬ isBit M none := by simp [isBit]
  unfold runF
  rw [conjL_ev]
  constructor
  · intro h i hi
    have := h _ (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)
    rwa [has_ev M N T wm a x hw inv _ _ hn, decide_eq_true_iff] at this
  · intro h f hf
    simp only [List.mem_map, List.mem_range] at hf
    obtain ⟨i, hi, rfl⟩ := hf
    rw [has_ev M N T wm a x hw inv _ _ hn, decide_eq_true_iff]
    exact h i (by omega)

lemma head_ev (G : ℤ → Fm) :
    (bigOr (fun p : Fin (Wd N T) =>
      Fm.conj (.var (wm (.inr (false, p, none)))) (G (pos N T p)))).ev x = true
      ↔ (G (a.h false)).ev x = true := by
  rw [bigOr_ev]
  simp only [Fm.ev, hw, val, Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨p, h1, h2⟩
    rwa [h1]
  · intro h
    have := inv.lo false
    have := inv.hi false
    obtain ⟨p, hp⟩ := exists_pos N T (a.h false) (by omega) (by omega)
    exact ⟨p, hp.symm, by rwa [hp]⟩

end Out

lemma takeWhile_lt {α : Type} (P : α → Bool) (d : α) (hd : P d = false) (l : List α) :
    ∀ j, j < (l.takeWhile P).length ↔ ∀ i ≤ j, P (l.getD i d) = true := by
  induction l with
  | nil =>
    intro j
    simp only [List.takeWhile_nil, List.length_nil, Nat.not_lt_zero, false_iff]
    intro h
    have := h 0 (Nat.zero_le _)
    simp [hd] at this
  | cons a l ih =>
    intro j
    by_cases ha : P a = true
    · rw [List.takeWhile_cons_of_pos ha]
      cases j with
      | zero => simp [ha]
      | succ j =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right]
        rw [ih]
        constructor
        · intro h i hi
          cases i with
          | zero => simpa using ha
          | succ i => simpa using h i (by omega)
        · intro h i hi
          simpa using h (i + 1) (by omega)
    · rw [List.takeWhile_cons_of_neg ha]
      simp only [List.length_nil, Nat.not_lt_zero, false_iff]
      intro h
      have := h 0 (Nat.zero_le _)
      simp at this
      exact ha this

lemma takeWhile_getD {α : Type} (P : α → Bool) (d : α) (l : List α) (j : ℕ)
    (h : j < (l.takeWhile P).length) : (l.takeWhile P)[j] = l.getD j d := by
  have hp := List.takeWhile_prefix (l := l) P
  have hl : j < l.length := lt_of_lt_of_le h hp.length_le
  rw [List.getD_eq_getElem _ _ hl]
  exact hp.getElem h

section Bits
variable (M : OracleTM) (t : Tape M.Γ) (h : ℤ) (f : ℤ → Option M.Γ) (r : Rep t h f)
include r

lemma rep_getD (i : ℕ) : (t.head :: t.right).getD i none = f (h + i) := by
  cases i with
  | zero => simp [r.hd]
  | succ i =>
    rw [List.getD_cons_succ, r.rt]
    congr 1; push_cast; ring

lemma bits_lt (j : ℕ) : j < (t.bits M.ι).length ↔ ∀ i ≤ j, isBit M (f (h + i)) := by
  unfold Tape.bits
  rw [List.length_map, takeWhile_lt _ none (by simp)]
  simp only [rep_getD M t h f r, decide_eq_true_iff, isBit]

lemma bits_getD (j : ℕ) (hj : j < (t.bits M.ι).length) :
    (t.bits M.ι).getD j false = decide (f (h + j) = some (M.ι (some true))) := by
  rw [List.getD_eq_getElem _ _ hj]
  unfold Tape.bits at hj ⊢
  rw [List.getElem_map, takeWhile_getD _ none _ _ (by simpa using hj), rep_getD M t h f r]

end Bits

lemma unpad_spec (out : List Bool) (k : ℕ) :
    unpadOut (out ++ true :: List.replicate k false) = out := by
  have h : ∀ (k : ℕ) (l : List Bool),
      (List.replicate k false ++ true :: l).dropWhile (fun b => !b) = true :: l := by
    intro k l
    induction k with
    | zero => simp
    | succ k ih => simpa [List.replicate_succ] using ih
  unfold unpadOut
  rw [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc,
    List.singleton_append, h]
  simp

/-! ## The theorem -/

/-- Constant factor of the size bound; it depends on the machine only. -/
def sizeConst (M : OracleTM) : ℕ :=
  8 * ((Fintype.card M.Q + 2 * (Sc M + 1)) * Aconst M) + 1616 * Sc M + 2

lemma size_arith (M : OracleTM) (N T g : ℕ)
    (hg : g ≤ (T + 1) * layerSize M N T + Wd N T * (100 * Sc M * Wd N T ^ 3)) :
    g + Wd N T ≤ sizeConst M * (N + T + 2) ^ 4 := by
  set m := N + T + 2 with hm
  have hm1 : 1 ≤ m := by omega
  have hW : Wd N T ≤ 2 * m := by unfold Wd; omega
  have hW1 : 1 ≤ Wd N T := by unfold Wd; omega
  set B := Fintype.card M.Q + 2 * (Sc M + 1) with hB
  have hL : layerSize M N T ≤ (B * Aconst M) * (4 * m ^ 2) := by
    have h1 : Fintype.card M.Q + 2 * (Wd N T * (Sc M + 1)) ≤ B * Wd N T := by
      have : Fintype.card M.Q ≤ Fintype.card M.Q * Wd N T := Nat.le_mul_of_pos_right _ hW1
      have e : 2 * (Wd N T * (Sc M + 1)) = 2 * (Sc M + 1) * Wd N T := by ring
      rw [e, hB, Nat.add_mul (Fintype.card M.Q)]
      exact Nat.add_le_add_right this _
    have h2 : layerSize M N T ≤ (B * Wd N T) * (Aconst M * Wd N T) :=
      Nat.mul_le_mul_right _ h1
    refine le_trans h2 ?_
    have e : (B * Wd N T) * (Aconst M * Wd N T) = (B * Aconst M) * Wd N T ^ 2 := by ring
    rw [e]
    apply Nat.mul_le_mul_left
    have := Nat.pow_le_pow_left hW 2
    rw [mul_pow] at this
    simpa using this
  have h1 : (T + 1) * layerSize M N T ≤ (4 * (B * Aconst M)) * m ^ 4 := by
    have h2 : (T + 1) * layerSize M N T ≤ m * ((B * Aconst M) * (4 * m ^ 2)) :=
      Nat.mul_le_mul (by omega) hL
    refine le_trans h2 ?_
    have e : m * ((B * Aconst M) * (4 * m ^ 2)) = (4 * (B * Aconst M)) * m ^ 3 := by ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm1 (by omega))
  have h3 : Wd N T * (100 * Sc M * Wd N T ^ 3) ≤ (1600 * Sc M) * m ^ 4 := by
    have e : Wd N T * (100 * Sc M * Wd N T ^ 3) = (100 * Sc M) * Wd N T ^ 4 := by ring
    have e' : (1600 * Sc M) * m ^ 4 = (100 * Sc M) * (2 * m) ^ 4 := by ring
    rw [e, e']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW 4)
  have h4 : Wd N T ≤ 2 * m ^ 4 :=
    le_trans hW (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _))
  have e : sizeConst M * m ^ 4 = (4 * (B * Aconst M)) * m ^ 4 + (4 * (B * Aconst M)) * m ^ 4
      + (1600 * Sc M) * m ^ 4 + (16 * Sc M) * m ^ 4 + 2 * m ^ 4 := by
    unfold sizeConst
    rw [← hB]
    ring
  omega

/-- A circuit of size `O((N + T + 2)^4)` simulating `T` steps of `M`. -/
lemma exists_circuit_explicit (M : OracleTM) (N T : ℕ) :
    ∃ C : MCircuit N, C.size ≤ sizeConst M * (N + T + 2) ^ 4 ∧
      ∀ (w : List (List Bool)) (out : List Bool),
        (QAdvFew.PoQOracle.tup w).length < N → RunsWithin M w out T →
          unpadOut (C.eval (padIn N (QAdvFew.PoQOracle.tup w))) = out := by
  obtain ⟨gs, wm, h1, h2, h3, h4⟩ := time_layers M N T T le_rfl
  obtain ⟨gs', om, k1, k2, k3, k4⟩ := layer N gs h1 (fun j : Fin (Wd N T) => outF M N T wm j.val)
    (fun j => outF_below M N T wm _ h3 _) _ (fun j => outF_sz M N T wm j.val j.isLt)
  rw [Fintype.card_fin] at k2
  refine ⟨{ base := ⟨gs', k1⟩, outs := List.ofFn om, outs_wf := ?_ }, ?_, ?_⟩
  · intro i hi
    rw [List.mem_ofFn] at hi
    obtain ⟨j, rfl⟩ := hi
    exact k3 j
  · simp only [MCircuit.size, List.length_ofFn]
    exact size_arith M N T _ (le_trans k2 (Nat.add_le_add_right h2 _))
  · intro w out hw hrun
    set x := padIn N (QAdvFew.PoQOracle.tup w) with hx
    have hxl : x.length = N := padIn_length N _ hw
    set a := astep^[T] (ainit M (tupleEnc w)) with ha
    have hlen : (tupleEnc w).length ≤ N := le_trans (tup_length_ge w) hw.le
    have inv : Inv N T a := inv_iter M N (tupleEnc w) hlen T
    have sim : Sim (M.run ∅ T (M.init (tupleEnc w))) a :=
      sim_iter M _ _ (sim_init M _) T
    have rep := sim.wk
    have hout : (M.run ∅ T (M.init (tupleEnc w))).work.bits M.ι = out := hrun.2
    set y := runG gs x with hy
    have hwm : ∀ k, y.getD (wm k) false = val M N T a k := h4 w hw
    have hlong : ∀ j, (longF M N T wm j).ev y = decide (j < out.length) := by
      intro j
      rw [Bool.eq_iff_iff, decide_eq_true_iff, ← hout, bits_lt M _ _ _ rep]
      unfold longF
      rw [head_ev M N T wm a y hwm inv (fun z => runF M N T wm z j),
        runF_ev M N T wm a y hwm inv]
    have hone : ∀ j, (oneF M N T wm j).ev y
        = (decide (j < out.length) && out.getD j false) := by
      intro j
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff]
      unfold oneF
      rw [head_ev M N T wm a y hwm inv (fun z => Fm.conj (runF M N T wm z j)
        (has M N T wm (z + j) (fun s => s = some (M.ι (some true)))))]
      simp only [Fm.ev, Bool.and_eq_true]
      rw [runF_ev M N T wm a y hwm inv, ← bits_lt M _ _ _ rep, hout,
        has_ev M N T wm a y hwm inv _ _ (by simp), decide_eq_true_iff]
      refine and_congr_right (fun hj => ?_)
      rw [← hout] at hj ⊢
      rw [bits_getD M _ _ _ rep j hj, decide_eq_true_iff]
    have hbound : out.length < Wd N T := by
      by_contra hc
      have hj : N + 2 * T + 1 < out.length := by unfold Wd at hc; omega
      rw [← hout, bits_lt M _ _ _ rep] at hj
      have hb := hj _ le_rfl
      have hne : a.f false (a.h false + ((N + 2 * T + 1 : ℕ) : ℤ)) ≠ none := by
        intro e
        rw [e] at hb
        simp [isBit] at hb
      have := inv.supp false _ hne
      have := inv.lo false
      push_cast at this
      omega
    have heval : MCircuit.eval
        ({ base := ⟨gs', k1⟩, outs := List.ofFn om, outs_wf := by
            intro i hi
            rw [List.mem_ofFn] at hi
            obtain ⟨j, rfl⟩ := hi
            exact k3 j } : MCircuit N) x
        = out ++ true :: List.replicate (Wd N T - out.length - 1) false := by
      unfold MCircuit.eval
      simp only [wires_eq, List.map_ofFn]
      apply List.ext_getElem
      · simp only [List.length_ofFn, List.length_append, List.length_cons, List.length_replicate]
        omega
      · intro j hj1 hj2
        rw [List.length_ofFn] at hj1
        simp only [List.getElem_ofFn, Function.comp]
        rw [k4 x hxl ⟨j, hj1⟩, ← hy]
        have hprev : (prevF M N T wm j).ev y = decide (j ≤ out.length) := by
          cases j with
          | zero => simp [prevF, Fm.ev]
          | succ j =>
            simp only [prevF, hlong]
            exact decide_eq_decide.2 (by omega)
        simp only [outF, Fm.ev, hone, hprev, hlong]
        rcases lt_trichotomy j out.length with h | h | h
        · rw [List.getElem_append_left h]
          simp [h, h.le, List.getD_eq_getElem?_getD]
        · subst h
          rw [List.getElem_append_right le_rfl]
          simp
        · rw [List.getElem_append_right h.le]
          obtain ⟨d, hd⟩ : ∃ d, j - out.length = d + 1 := ⟨j - out.length - 1, by omega⟩
          simp only [hd, List.getElem_cons_succ, List.getElem_replicate]
          simp [Nat.not_lt.2 h.le, Nat.not_le.2 h]
    rw [heval, unpad_spec]

/-- **`P ⊆ P/poly` for the published machine model** (Arora–Barak, Theorem 6.6). -/
theorem exists_circuit_of_oracleTM (M : OracleTM) :
    ∃ d : ℕ, ∀ N T : ℕ, ∃ C : MCircuit N, C.size ≤ (N + T + 2) ^ d ∧
      ∀ (w : List (List Bool)) (out : List Bool),
        (QAdvFew.PoQOracle.tup w).length < N → RunsWithin M w out T →
          unpadOut (C.eval (padIn N (QAdvFew.PoQOracle.tup w))) = out := by
  refine ⟨sizeConst M + 4, fun N T => ?_⟩
  obtain ⟨C, h1, h2⟩ := exists_circuit_explicit M N T
  refine ⟨C, le_trans h1 ?_, h2⟩
  rw [pow_add]
  apply Nat.mul_le_mul_right
  exact le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left (by omega) _)

end Dev.Compiler
end NearOptOWF
end

section
/-!
# Straight-line programs: composition, pairing, wiring
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Hybrid
open Dev.Formula Dev.Compiler

/-- `f` is computed on vectors of length `L` by at most `B` gates. -/
def Prog (L : ℕ) (f : List Bool → List Bool) (B : ℕ) : Prop :=
  ∃ P : List Gate, ∃ os : List ℕ, WF L P ∧ P.length ≤ B ∧ (∀ o ∈ os, o < L + P.length) ∧
    ∀ v : List Bool, v.length = L → os.map (fun o => (runG P v).getD o false) = f v

lemma Prog.mono {L f B B'} (h : Prog L f B) (hB : B ≤ B') : Prog L f B' := by
  obtain ⟨P, os, h1, h2, h3, h4⟩ := h
  exact ⟨P, os, h1, h2.trans hB, h3, h4⟩

lemma Prog.congr {L f g B} (h : Prog L f B) (hfg : ∀ v : List Bool, v.length = L → f v = g v) :
    Prog L g B := by
  obtain ⟨P, os, h1, h2, h3, h4⟩ := h
  exact ⟨P, os, h1, h2, h3, fun v hv => (h4 v hv).trans (hfg v hv)⟩

lemma map_getD_range (v : List Bool) (L : ℕ) (h : v.length = L) :
    (List.range L).map (fun i => v.getD i false) = v := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h2]

lemma Prog.select (L : ℕ) (idx : List ℕ) (h : ∀ i ∈ idx, i < L) :
    Prog L (fun v => idx.map (fun i => v.getD i false)) 0 :=
  ⟨[], idx, WF_nil L, le_rfl, by simpa using h, fun v _ => by simp [runG]⟩

lemma Prog.proj (L a k : ℕ) (h : a + k ≤ L) :
    Prog L (fun v => (List.range k).map (fun i => v.getD (a + i) false)) 0 := by
  have := Prog.select L ((List.range k).map (a + ·)) (by
    intro i hi
    simp only [List.mem_map, List.mem_range] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    omega)
  simpa [List.map_map, Function.comp_def] using this

lemma Prog.id (L : ℕ) : Prog L (fun v => v) 0 :=
  (Prog.proj L 0 L (by omega)).congr (fun v hv => by
    simp only [Nat.zero_add]; exact map_getD_range v L hv)

lemma Prog.formulas (L : ℕ) (fs : List Fm) (s : ℕ) (hb : ∀ f ∈ fs, f.Below L)
    (hs : ∀ f ∈ fs, f.sz ≤ s) :
    Prog L (fun v => fs.map (fun f => f.ev v)) (fs.length * s) := by
  obtain ⟨P, os, k1, _, k3, _, k5, k6⟩ := compile_list L fs hb [] (WF_nil _)
  refine ⟨P, os, k1, ?_, k5, k6⟩
  have := List.sum_le_card_nsmul (fs.map Fm.sz) s (by
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨f, hf, rfl⟩ := ha
    exact hs f hf)
  simp only [List.length_nil, Nat.zero_add] at k3
  rw [k3]
  simpa using this

lemma Prog.forms (L k s : ℕ) (F : ℕ → Fm) (hb : ∀ j < k, (F j).Below L)
    (hs : ∀ j < k, (F j).sz ≤ s) :
    Prog L (fun v => (List.range k).map (fun j => (F j).ev v)) (k * s) := by
  have := Prog.formulas L ((List.range k).map F) s (by
    intro f hf
    simp only [List.mem_map, List.mem_range] at hf
    obtain ⟨j, hj, rfl⟩ := hf
    exact hb j hj) (by
    intro f hf
    simp only [List.mem_map, List.mem_range] at hf
    obtain ⟨j, hj, rfl⟩ := hf
    exact hs j hj)
  simpa [List.map_map, Function.comp_def] using this

def gmap (r : ℕ → ℕ) : Gate → Gate
  | .const b => .const b
  | .not i => .not (r i)
  | .and i j => .and (r i) (r j)
  | .or i j => .or (r i) (r j)

lemma gmap_refs (r : ℕ → ℕ) (g : Gate) : (gmap r g).refs = g.refs.map r := by
  cases g <;> rfl

lemma gval_gmap (r : ℕ → ℕ) (g : Gate) (u v : List Bool)
    (h : ∀ i ∈ g.refs, u.getD (r i) false = v.getD i false) :
    gval u (gmap r g) = gval v g := by
  cases g with
  | const b => rfl
  | not i => simp only [gmap, gval, h i (by simp [Gate.refs])]
  | and i j =>
    simp only [gmap, gval, h i (by simp [Gate.refs]), h j (by simp [Gate.refs])]
  | or i j =>
    simp only [gmap, gval, h i (by simp [Gate.refs]), h j (by simp [Gate.refs])]

lemma runG_snoc (gs : List Gate) (g : Gate) (v : List Bool) :
    runG (gs ++ [g]) v = runG gs v ++ [gval (runG gs v) g] := by
  rw [runG_append]; rfl

lemma relabel (L M K : ℕ) (os : List ℕ) (hos : os.length = K) (hlt : ∀ o ∈ os, o < L + M)
    (v u : List Bool) (hv : v.length = L + M)
    (hu : os.map (fun o => v.getD o false) = u) (P : List Gate) (hP : WF K P) :
    let r := fun i => if i < K then os.getD i 0 else L + M + (i - K)
    (∀ i < K + P.length, r i < L + M + P.length) ∧ WF (L + M) (P.map (gmap r)) ∧
      ∀ i < K + P.length, (runG (P.map (gmap r)) v).getD (r i) false = (runG P u).getD i false := by
  intro r
  have hul : u.length = K := by rw [← hu]; simpa using hos
  have hr : ∀ (n i : ℕ), i < K + n → r i < L + M + n := by
    intro n i hi
    simp only [r]
    split
    · rename_i h
      have : os.getD i 0 ∈ os := by
        rw [List.getD_eq_getElem os 0 (by omega)]; exact List.getElem_mem _
      have := hlt _ this
      omega
    · omega
  refine ⟨fun i hi => hr _ i hi, ?_, ?_⟩
  · intro g hg i hi
    rw [List.length_map] at hg
    rw [List.getElem_map, gmap_refs, List.mem_map] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    exact hr g j (hP g hg j hj)
  · induction P using List.reverseRecOn with
    | nil =>
      intro i hi
      simp only [List.length_nil, Nat.add_zero] at hi
      simp only [List.map_nil, runG, List.foldl_nil]
      have : r i = os.getD i 0 := if_pos hi
      rw [this, ← hu]
      have hi' : i < os.length := by omega
      simp [List.getD_eq_getElem?_getD, hi']
    | append_singleton P g ih =>
      have hP' : WF K P := by
        intro k hk i hi
        have := hP k (by simp; omega) i
        rw [List.getElem_append_left hk] at this
        exact this hi
      have hg : ∀ i ∈ g.refs, i < K + P.length := by
        intro i hi
        have := hP P.length (by simp) i
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at this
        exact this hi
      intro i hi
      simp only [List.length_append, List.length_cons, List.length_nil] at hi
      rw [List.map_append, List.map_cons, List.map_nil, runG_snoc, runG_snoc]
      have hl1 : (runG (P.map (gmap r)) v).length = L + M + P.length := by
        rw [runG_length, List.length_map, hv]
      have hl2 : (runG P u).length = K + P.length := by rw [runG_length, hul]
      by_cases h : i < K + P.length
      · rw [List.getD_append _ _ _ _ (by rw [hl1]; exact hr _ i h),
          List.getD_append _ _ _ _ (by rw [hl2]; exact h)]
        exact ih hP' i h
      · have hi' : i = K + P.length := by omega
        have hri : r i = L + M + P.length := by
          simp only [r]; rw [if_neg (by omega)]; omega
        rw [List.getD_append_right _ _ _ _ (by rw [hl1, hri]),
          List.getD_append_right _ _ _ _ (by rw [hl2, hi'])]
        rw [hl1, hl2, hri, hi', Nat.sub_self, Nat.sub_self]
        simp only [List.getD_cons_zero]
        apply gval_gmap
        intro j hj
        exact ih hP' j (hg j hj)

lemma Prog.comp {L K f g B1 B2} (h1 : Prog L f B1) (h2 : Prog K g B2)
    (hK : ∀ v : List Bool, v.length = L → (f v).length = K) :
    Prog L (fun v => g (f v)) (B1 + B2) := by
  obtain ⟨P1, os1, a1, a2, a3, a4⟩ := h1
  obtain ⟨P2, os2, b1, b2, b3, b4⟩ := h2
  have hos : os1.length = K := by
    have h := hK (List.replicate L false) (by simp)
    rw [← a4 _ (by simp), List.length_map] at h
    exact h
  set r := fun i => if i < K then os1.getD i 0 else L + P1.length + (i - K) with hr
  have key : ∀ v : List Bool, v.length = L → _ := fun v hv =>
    relabel L P1.length K os1 hos a3 (runG P1 v) (f v) (by rw [runG_length, hv]) (a4 v hv) P2 b1
  have k0 := key (List.replicate L false) (by simp)
  refine ⟨P1 ++ P2.map (gmap r), os2.map r, WF_append a1 k0.2.1, by simp; omega, ?_, ?_⟩
  · intro o ho
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
    have := k0.1 i (b3 i hi)
    simp only [List.length_append, List.length_map]
    rw [← Nat.add_assoc]
    exact this
  · intro v hv
    dsimp only
    rw [← b4 (f v) (hK v hv), List.map_map, runG_append]
    apply List.map_congr_left
    intro i hi
    exact (key v hv).2.2 i (b3 i hi)

lemma Prog.append {L f g B1 B2} (h1 : Prog L f B1) (h2 : Prog L g B2) :
    Prog L (fun v => f v ++ g v) (B1 + B2) := by
  obtain ⟨P1, os1, a1, a2, a3, a4⟩ := h1
  obtain ⟨P2, os2, b1, b2, b3, b4⟩ := h2
  set r := fun i => if i < L then (List.range L).getD i 0 else L + P1.length + (i - L) with hr
  have key : ∀ v : List Bool, v.length = L → _ := fun v hv =>
    relabel L P1.length L (List.range L) (by simp)
      (fun o ho => by rw [List.mem_range] at ho; omega) (runG P1 v) v (by rw [runG_length, hv])
      (by
        refine Eq.trans ?_ (map_getD_range v L hv)
        apply List.map_congr_left
        intro i hi
        rw [List.mem_range] at hi
        exact runG_getD_lt _ _ _ (by omega)) P2 b1
  have k0 := key (List.replicate L false) (by simp)
  refine ⟨P1 ++ P2.map (gmap r), os1 ++ os2.map r, WF_append a1 k0.2.1, by simp; omega, ?_, ?_⟩
  · intro o ho
    simp only [List.length_append, List.length_map]
    rcases List.mem_append.1 ho with ho | ho
    · have := a3 o ho; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
      have := k0.1 i (b3 i hi)
      rw [← Nat.add_assoc]
      exact this
  · intro v hv
    dsimp only
    rw [List.map_append, ← a4 v hv, ← b4 v hv, List.map_map, runG_append]
    congr 1
    · apply List.map_congr_left
      intro i hi
      exact runG_getD_lt _ _ _ (by rw [runG_length, hv]; exact a3 i hi)
    · apply List.map_congr_left
      intro i hi
      exact (key v hv).2.2 i (b3 i hi)

lemma Prog.circuit {n : ℕ} (C : MCircuit n) : Prog n C.eval C.base.gates.length :=
  ⟨C.base.gates, C.outs, C.base.wf, le_rfl, C.outs_wf, fun v _ => by
    unfold MCircuit.eval
    rw [wires_eq]⟩

lemma Prog.toCircuit {L f B} (h : Prog L f B) (m : ℕ)
    (hm : ∀ v : List Bool, v.length = L → (f v).length = m) :
    ∃ C : MCircuit L, C.base.gates.length ≤ B ∧ C.outs.length = m ∧
      ∀ v : List Bool, v.length = L → C.eval v = f v := by
  obtain ⟨P, os, a1, a2, a3, a4⟩ := h
  refine ⟨{ base := ⟨P, a1⟩, outs := os, outs_wf := a3 }, a2, ?_, ?_⟩
  · have := hm (List.replicate L false) (by simp)
    rw [← a4 _ (by simp), List.length_map] at this
    exact this
  · intro v hv
    unfold MCircuit.eval
    rw [wires_eq]
    exact a4 v hv

/-! ## Wirings: every output bit is a constant or an input bit -/

def wire (c : List Bool) : Bool ⊕ ℕ → Bool := Sum.elim (fun b => b) (fun i => c.getD i false)

def Wiring (K : ℕ) (f : List Bool → List Bool) : Prop :=
  ∃ spec : List (Bool ⊕ ℕ), (∀ i, Sum.inr i ∈ spec → i < K) ∧
    ∀ c : List Bool, c.length = K → f c = spec.map (wire c)

lemma Wiring.const (K : ℕ) (s : List Bool) : Wiring K (fun _ => s) :=
  ⟨s.map Sum.inl, by simp, fun c _ => by simp [wire, Function.comp_def]⟩

lemma Wiring.bit (K i : ℕ) (h : i < K) : Wiring K (fun c => [c.getD i false]) :=
  ⟨[Sum.inr i], by simpa using h, fun c _ => rfl⟩

lemma Wiring.append {K f g} (h1 : Wiring K f) (h2 : Wiring K g) :
    Wiring K (fun c => f c ++ g c) := by
  obtain ⟨s1, a1, a2⟩ := h1
  obtain ⟨s2, b1, b2⟩ := h2
  refine ⟨s1 ++ s2, fun i hi => ?_, fun c hc => by simp [a2 c hc, b2 c hc]⟩
  rcases List.mem_append.1 hi with h | h
  exacts [a1 i h, b1 i h]

lemma Wiring.flatMap {α : Type} {K} (l : List α) (f : α → List Bool → List Bool)
    (h : ∀ a ∈ l, Wiring K (f a)) : Wiring K (fun c => l.flatMap (fun a => f a c)) := by
  induction l with
  | nil => simpa using Wiring.const K []
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact (h a (by simp)).append (ih (fun b hb => h b (by simp [hb])))

lemma Wiring.congr {K f g} (h : Wiring K f) (hfg : ∀ c : List Bool, c.length = K → f c = g c) :
    Wiring K g := by
  obtain ⟨s, a1, a2⟩ := h
  exact ⟨s, a1, fun c hc => (hfg c hc).symm.trans (a2 c hc)⟩

lemma Wiring.take {K f} (N : ℕ) (h : Wiring K f) : Wiring K (fun c => (f c).take N) := by
  obtain ⟨s, a1, a2⟩ := h
  exact ⟨s.take N, fun i hi => a1 i (List.mem_of_mem_take hi), fun c hc => by
    simp [a2 c hc, List.map_take]⟩

lemma Wiring.double {K f} (h : Wiring K f) :
    Wiring K (fun c => (f c).flatMap (fun b => [true, b])) := by
  obtain ⟨s, a1, a2⟩ := h
  refine ⟨s.flatMap (fun e => [Sum.inl true, e]), fun i hi => ?_, fun c hc => ?_⟩
  · simp only [List.mem_flatMap, List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false,
      false_or] at hi
    obtain ⟨e, he, rfl⟩ := hi
    exact a1 i he
  · simp only [a2 c hc, List.flatMap_map, List.map_flatMap]
    congr 1

lemma Wiring.tup_nil (K : ℕ) : Wiring K (fun _ => QAdvFew.PoQOracle.tup []) := Wiring.const K _

lemma Wiring.tup_cons {K u} {l : List Bool → List (List Bool)} (h1 : Wiring K u)
    (h2 : Wiring K (fun c => QAdvFew.PoQOracle.tup (l c))) :
    Wiring K (fun c => QAdvFew.PoQOracle.tup (u c :: l c)) := by
  have := (h1.double.append (Wiring.const K [false, false])).append h2
  exact this.congr (fun c _ => by simp [QAdvFew.PoQOracle.tup, List.flatMap_cons])

lemma Wiring.padIn {K f} (N : ℕ) (h : Wiring K f) : Wiring K (fun c => LaconicBarrier.padIn N (f c)) :=
  (h.append (Wiring.const K (true :: List.replicate N false))).take N

lemma Wiring.prog {K f} (h : Wiring K f) : Prog K f 4 := by
  obtain ⟨s, a1, a2⟩ := h
  have h1 : Prog K (fun v => v ++ [true, false]) 4 := by
    have := (Prog.id K).append (Prog.formulas K [Fm.tru, fls] 2
      (by simp [Fm.Below, fls]) (by simp [Fm.sz, fls]))
    exact (this.mono (by simp)).congr (fun v _ => by simp [Fm.ev])
  let idx : Bool ⊕ ℕ → ℕ := Sum.elim (fun b => cond b K (K + 1)) (fun i => i)
  have h2 := Prog.select (K + 2) (s.map idx) (by
    intro i hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hi
    rcases e with b | j
    · cases b <;> simp [idx]
    · have := a1 j he
      simp only [idx, Sum.elim_inr]; omega)
  refine ((h1.comp h2 (fun v hv => by simp [hv])).mono (by omega)).congr (fun v hv => ?_)
  rw [a2 v hv, List.map_map]
  apply List.map_congr_left
  intro e he
  rcases e with b | j
  · cases b
    · simp [idx, wire, List.getD_eq_getElem?_getD, hv]
    · simp [idx, wire, List.getD_eq_getElem?_getD, hv]
  · have := a1 j he
    simp only [Function.comp, idx, Sum.elim_inr, wire]
    rw [List.getD_append _ _ _ _ (by omega)]

end Dev.Hybrid
end NearOptOWF
end

section
/-!
# A universal circuit for padded circuit codes
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Hybrid
open Dev.Formula Dev.Compiler

/-! ## Reading the code -/

def enc (u : List Bool) : List Bool := u.flatMap (fun b => [true, b])

lemma enc_length (u : List Bool) : (enc u).length = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp only [enc, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at *
    omega

lemma enc_get (u : List Bool) : ∀ j < u.length,
    (enc u).getD (2 * j) false = true ∧ (enc u).getD (2 * j + 1) false = u.getD j false := by
  induction u with
  | nil => intro j hj; simp at hj
  | cons a u ih =>
    intro j hj
    have e : enc (a :: u) = true :: a :: enc u := by simp [enc]
    cases j with
    | zero => simp [e]
    | succ j =>
      have h := ih j (by simpa using hj)
      have e1 : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
      rw [e, e1]
      simpa only [List.getD_cons_succ] using h

lemma getD_app_r (a b : List Bool) (p q : ℕ) (h : p = a.length + q) :
    (a ++ b).getD p false = b.getD q false := by
  rw [List.getD_append_right _ _ _ _ (by omega)]
  congr 1; omega

lemma getD_app_l (a b : List Bool) (p : ℕ) (h : p < a.length) :
    (a ++ b).getD p false = a.getD p false := List.getD_append _ _ _ _ h

lemma flatMap_block {α : Type} (l : List α) (f : α → List Bool) (L : ℕ)
    (h : ∀ a ∈ l, (f a).length = L) :
    (l.flatMap f).length = l.length * L ∧
    ∀ (j : ℕ) (hj : j < l.length) (r : ℕ), r < L →
      (l.flatMap f).getD (j * L + r) false = (f l[j]).getD r false := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    obtain ⟨h1, h2⟩ := ih (fun b hb => h b (by simp [hb]))
    refine ⟨?_, ?_⟩
    · simp [List.flatMap_cons, ha, h1, Nat.add_mul, Nat.add_comm]
    · intro j hj r hr
      rw [List.flatMap_cons]
      cases j with
      | zero => rw [getD_app_l _ _ _ (by omega)]; simp
      | succ j =>
        rw [getD_app_r _ _ _ (j * L + r) (by rw [ha, Nat.succ_mul]; omega)]
        simpa using h2 j (by simpa using hj) r hr

lemma gateCode_length (β : ℕ) (g : Gate) : (gateCode β g).length = 3 + 2 * β := by
  cases g <;> simp [gateCode, binW] <;> omega

lemma binW_length (β v : ℕ) : (binW β v).length = β := by simp [binW]

lemma binW_getD (β v t : ℕ) (h : t < β) : (binW β v).getD t false = v.testBit (β - 1 - t) := by
  simp [binW, List.getD_eq_getElem?_getD, h]

/-! ## The code of a circuit -/

section Code
variable {n : ℕ} (P : MCircuit n)

abbrev gc : ℕ := P.base.gates.length

abbrev bw : ℕ := Nat.size (n + gc P)

abbrev cc : List Bool := circuitCode n (gc P) P.base

lemma cc_eq : cc P = P.base.gates.flatMap (gateCode (bw P)) := by
  simp [cc, circuitCode, List.flatten_eq_flatMap, List.flatMap_map, gc, bw]

lemma cc_length : (cc P).length = gc P * (3 + 2 * bw P) := by
  rw [cc_eq]
  exact (flatMap_block _ _ _ (fun g _ => gateCode_length _ g)).1

lemma cc_get (g : ℕ) (hg : g < gc P) (r : ℕ) (hr : r < 3 + 2 * bw P) :
    (cc P).getD (g * (3 + 2 * bw P) + r) false = (gateCode (bw P) (P.base.gates[g])).getD r false := by
  rw [cc_eq]
  exact (flatMap_block _ _ _ (fun g _ => gateCode_length _ g)).2 g hg r hr

def outBlk (β o : ℕ) : List Bool := enc (binW β o) ++ [false, false]

lemma outBlk_length (β o : ℕ) : (outBlk β o).length = 2 * β + 2 := by
  simp [outBlk, enc_length, binW_length]

lemma code_eq : P.code =
    enc (unary n) ++ ([false, false] ++ (enc (unary (gc P)) ++ ([false, false] ++
      (enc (cc P) ++ ([false, false] ++ P.outs.flatMap (outBlk (bw P))))))) := by
  have : ∀ l : List ℕ, (l.map (binW (bw P))).flatMap
      (fun u => u.flatMap (fun b => [true, b]) ++ [false, false]) = l.flatMap (outBlk (bw P)) := by
    intro l
    rw [List.flatMap_map]
    rfl
  unfold MCircuit.code QAdvFew.PoQOracle.tup
  rw [List.flatMap_append, this]
  simp [enc, List.flatMap_cons, gc, cc, bw]

def c0 (n s : ℕ) : ℕ := 2 * n + 2 * s + 4

variable (rest : List Bool)

lemma code_unary (j : ℕ) (hj : j < gc P) :
    (P.code ++ rest).getD (2 * n + 2 + 2 * j) false = true := by
  rw [code_eq]
  simp only [List.append_assoc]
  rw [getD_app_r _ _ _ (2 + 2 * j) (by simp [enc_length, unary]; omega),
    getD_app_r _ _ _ (2 * j) (by simp),
    getD_app_l _ _ _ (by simp [enc_length, unary]; omega)]
  exact (enc_get _ j (by simpa [unary] using hj)).1

lemma code_unary_end :
    (P.code ++ rest).getD (2 * n + 2 + 2 * gc P) false = false := by
  rw [code_eq]
  simp only [List.append_assoc]
  rw [getD_app_r _ _ _ (2 + 2 * gc P) (by simp [enc_length, unary]; omega),
    getD_app_r _ _ _ (2 * gc P) (by simp),
    getD_app_r _ _ _ 0 (by simp [enc_length, unary])]
  simp

lemma code_cc (i : ℕ) (hi : i < (cc P).length) :
    (P.code ++ rest).getD (c0 n (gc P) + 2 * i + 1) false = (cc P).getD i false := by
  rw [code_eq]
  simp only [List.append_assoc]
  unfold c0
  rw [getD_app_r _ _ _ (2 * gc P + 4 + 2 * i + 1) (by simp [enc_length, unary]; omega),
    getD_app_r _ _ _ (2 * gc P + 2 + 2 * i + 1) (by simp; omega),
    getD_app_r _ _ _ (2 + 2 * i + 1) (by simp [enc_length, unary]; omega),
    getD_app_r _ _ _ (2 * i + 1) (by simp; omega),
    getD_app_l _ _ _ (by rw [enc_length]; omega)]
  exact (enc_get _ i hi).2

lemma code_out (j : ℕ) (hj : j < P.outs.length) (t : ℕ) (ht : t < bw P) :
    (P.code ++ rest).getD
      (c0 n (gc P) + 2 * (gc P * (3 + 2 * bw P)) + 2 + j * (2 * bw P + 2) + 2 * t + 1) false
      = (binW (bw P) (P.outs[j])).getD t false := by
  obtain ⟨hl, hg⟩ := flatMap_block P.outs (outBlk (bw P)) _ (fun o _ => outBlk_length _ o)
  have hlt : j * (2 * bw P + 2) + (2 * t + 1) < P.outs.length * (2 * bw P + 2) := by
    have : (j + 1) * (2 * bw P + 2) ≤ P.outs.length * (2 * bw P + 2) :=
      Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul] at this
    omega
  rw [code_eq]
  simp only [List.append_assoc]
  unfold c0
  set q := j * (2 * bw P + 2) + (2 * t + 1) with hq
  have hcc := cc_length P
  rw [getD_app_r _ _ _ (2 * gc P + 4 + 2 * (cc P).length + 2 + q)
      (by simp [enc_length, unary, hcc]; omega),
    getD_app_r _ _ _ (2 * gc P + 2 + 2 * (cc P).length + 2 + q) (by simp; omega),
    getD_app_r _ _ _ (2 + 2 * (cc P).length + 2 + q) (by simp [enc_length, unary]; omega),
    getD_app_r _ _ _ (2 * (cc P).length + 2 + q) (by simp; omega),
    getD_app_r _ _ _ (2 + q) (by simp [enc_length]; omega),
    getD_app_r _ _ _ q (by simp),
    getD_app_l _ _ _ (by rw [hl]; exact hlt), hq, hg j hj (2 * t + 1) (by omega)]
  unfold outBlk
  rw [getD_app_l _ _ _ (by rw [enc_length, binW_length]; omega)]
  exact (enc_get _ t (by rw [binW_length]; exact ht)).2

lemma gc_le_code : gc P ≤ P.code.length := by
  rw [code_eq]
  simp [enc_length, unary]
  omega

end Code

/-! ## The evaluator formulas -/

section Eval
variable (n m W : ℕ)

def Af (i : ℕ) : Fm := if i < W then .var i else fls

lemma Af_below (k i : ℕ) (h : W ≤ k) : (Af W i).Below k := by
  unfold Af; split
  · simp only [Fm.Below]; omega
  · exact fls_below _

lemma Af_sz (i : ℕ) : (Af W i).sz ≤ 2 := by
  unfold Af; split <;> simp [Fm.sz]

lemma Af_ev (a t : List Bool) (ha : a.length = W) (i : ℕ) :
    (Af W i).ev (a ++ t) = a.getD i false := by
  unfold Af; split
  · rename_i h
    simp only [Fm.ev]
    rw [getD_app_l _ _ _ (by omega)]
  · rw [fls_ev, List.getD_eq_default _ _ (by omega)]

def isS (s : ℕ) : Fm :=
  .conj (conjL ((List.range s).map (fun j => Af W (2 * n + 2 + 2 * j))))
    (.neg (Af W (2 * n + 2 + 2 * s)))

def feq (β : ℕ) (pos : ℕ → Fm) (w : ℕ) : Fm :=
  conjL ((List.range β).map (fun t => if w.testBit (β - 1 - t) then pos t else .neg (pos t)))

def refF (β N : ℕ) (pos : ℕ → Fm) : Fm :=
  disjL ((List.range N).map (fun w => .conj (feq β pos w) (.var (W + w))))

def gateF (s g : ℕ) : Fm :=
  let β := Nat.size (n + s)
  let cb := fun i => Af W (c0 n s + 2 * i + 1)
  let base := g * (3 + 2 * β)
  let ty1 := cb (base + 1)
  let ty2 := cb (base + 2)
  let cv := cb (base + 3 + (β - 1))
  let r1 := refF W β (n + g) (fun t => cb (base + 3 + t))
  let r2 := refF W β (n + g) (fun t => cb (base + 3 + β + t))
  .disj (.disj (.conj (.conj (.neg ty1) (.neg ty2)) cv)
      (.conj (.conj (.neg ty1) ty2) (.neg r1)))
    (.disj (.conj (.conj ty1 (.neg ty2)) (.conj r1 r2))
      (.conj (.conj ty1 ty2) (.disj r1 r2)))

def outF' (s j : ℕ) : Fm :=
  let β := Nat.size (n + s)
  refF W β (n + s)
    (fun t => Af W (c0 n s + 2 * (s * (3 + 2 * β)) + 2 + j * (2 * β + 2) + 2 * t + 1))

lemma feq_below (k β : ℕ) (pos : ℕ → Fm) (w : ℕ) (h : ∀ t, (pos t).Below k) :
    (feq β pos w).Below k := by
  apply conjL_below
  intro f hf
  simp only [List.mem_map, List.mem_range] at hf
  obtain ⟨t, _, rfl⟩ := hf
  split
  · exact h t
  · exact h t

lemma feq_sz (β : ℕ) (pos : ℕ → Fm) (w : ℕ) (h : ∀ t, (pos t).sz ≤ 2) :
    (feq β pos w).sz ≤ β * 4 + 1 := by
  have := conjL_sz ((List.range β).map
    (fun t => if w.testBit (β - 1 - t) then pos t else .neg (pos t))) 3 (by
    intro f hf
    simp only [List.mem_map, List.mem_range] at hf
    obtain ⟨t, _, rfl⟩ := hf
    have := h t
    split
    · omega
    · simp only [Fm.sz]; omega)
  simpa [feq] using this

lemma refF_below (k β N : ℕ) (pos : ℕ → Fm) (h : ∀ t, (pos t).Below k) (hk : W + N ≤ k) :
    (refF W β N pos).Below k := by
  apply disjL_below
  intro f hf
  simp only [List.mem_map, List.mem_range] at hf
  obtain ⟨w, hw, rfl⟩ := hf
  refine ⟨feq_below _ _ _ _ h, ?_⟩
  simp only [Fm.Below]; omega

lemma refF_sz (β N : ℕ) (pos : ℕ → Fm) (h : ∀ t, (pos t).sz ≤ 2) :
    (refF W β N pos).sz ≤ N * (β * 4 + 5) + 2 := by
  have := disjL_sz ((List.range N).map (fun w => .conj (feq β pos w) (.var (W + w))))
    (β * 4 + 3) (by
    intro f hf
    simp only [List.mem_map, List.mem_range] at hf
    obtain ⟨w, _, rfl⟩ := hf
    have := feq_sz β pos w h
    simp only [Fm.sz]; omega)
  simp only [List.length_map, List.length_range] at this
  refine le_trans this (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)

lemma isS_below (k s : ℕ) (h : W ≤ k) : (isS n W s).Below k := by
  refine ⟨?_, Af_below W k _ h⟩
  apply conjL_below
  intro f hf
  simp only [List.mem_map, List.mem_range] at hf
  obtain ⟨t, _, rfl⟩ := hf
  exact Af_below W k _ h

lemma isS_sz (s : ℕ) : (isS n W s).sz ≤ s * 3 + 5 := by
  have := conjL_sz ((List.range s).map (fun j => Af W (2 * n + 2 + 2 * j))) 2 (by
    intro f hf
    simp only [List.mem_map, List.mem_range] at hf
    obtain ⟨t, _, rfl⟩ := hf
    exact Af_sz W _)
  simp only [List.length_map, List.length_range] at this
  have h2 := Af_sz W (2 * n + 2 + 2 * s)
  simp only [isS, Fm.sz]
  omega

lemma gateF_below (s g : ℕ) : (gateF n W s g).Below (W + n + g) := by
  have h : ∀ i, (Af W i).Below (W + n + g) := fun i => Af_below W _ i (by omega)
  have hr : ∀ β (pos : ℕ → Fm), (∀ t, (pos t).Below (W + n + g)) →
      (refF W β (n + g) pos).Below (W + n + g) :=
    fun β pos hp => refF_below W _ _ _ _ hp (by omega)
  simp only [gateF, Fm.Below]
  refine ⟨⟨⟨⟨h _, h _⟩, h _⟩, ⟨⟨h _, h _⟩, hr _ _ (fun _ => h _)⟩⟩,
    ⟨⟨⟨h _, h _⟩, hr _ _ (fun _ => h _), hr _ _ (fun _ => h _)⟩,
      ⟨⟨h _, h _⟩, hr _ _ (fun _ => h _), hr _ _ (fun _ => h _)⟩⟩⟩

lemma gateF_sz (s g : ℕ) :
    (gateF n W s g).sz ≤ 6 * ((n + g) * (Nat.size (n + s) * 4 + 5) + 2) + 60 := by
  have h := fun i => Af_sz W i
  have hr := fun (pos : ℕ → Fm) (hp : ∀ t, (pos t).sz ≤ 2) =>
    refF_sz W (Nat.size (n + s)) (n + g) pos hp
  simp only [gateF, Fm.sz]
  set β := Nat.size (n + s)
  set base := g * (3 + 2 * β)
  have h1 := hr (fun t => Af W (c0 n s + 2 * (base + 3 + t) + 1)) (fun _ => h _)
  have h2 := hr (fun t => Af W (c0 n s + 2 * (base + 3 + β + t) + 1)) (fun _ => h _)
  have h3 := h (c0 n s + 2 * (base + 1) + 1)
  have h4 := h (c0 n s + 2 * (base + 2) + 1)
  have h5 := h (c0 n s + 2 * (base + 3 + (β - 1)) + 1)
  omega

lemma outF'_below (s j : ℕ) : (outF' n W s j).Below (W + n + s) := by
  exact refF_below W _ _ _ _ (fun _ => Af_below W _ _ (by omega)) (by omega)

lemma outF'_sz (s j : ℕ) : (outF' n W s j).sz ≤ (n + s) * (Nat.size (n + s) * 4 + 5) + 2 :=
  refF_sz W _ _ _ (fun _ => Af_sz W _)

end Eval

/-! ## Semantics of the formulas on the code of a circuit -/

section Sem
variable {n : ℕ} (W : ℕ) (P : MCircuit n) (rest : List Bool)
  (ha : (P.code ++ rest).length = W)
include ha

lemma isS_ev (s : ℕ) (t : List Bool) :
    (isS n W s).ev (P.code ++ rest ++ t) = decide (s = gc P) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [isS, Fm.ev, Bool.and_eq_true, Bool.not_eq_true', conjL_ev]
  constructor
  · rintro ⟨h1, h2⟩
    rw [Af_ev W _ _ ha] at h2
    rcases lt_trichotomy s (gc P) with h | h | h
    · rw [code_unary P rest s h] at h2; exact absurd h2 (by simp)
    · exact h
    · have := h1 (Af W (2 * n + 2 + 2 * gc P)) (by
        simp only [List.mem_map, List.mem_range]; exact ⟨_, h, rfl⟩)
      rw [Af_ev W _ _ ha, code_unary_end P rest] at this
      exact absurd this (by simp)
  · rintro rfl
    refine ⟨fun f hf => ?_, ?_⟩
    · simp only [List.mem_map, List.mem_range] at hf
      obtain ⟨j, hj, rfl⟩ := hf
      rw [Af_ev W _ _ ha]
      exact code_unary P rest j hj
    · rw [Af_ev W _ _ ha]
      exact code_unary_end P rest

omit ha in
lemma refF_ev (β N w0 : ℕ) (pos : ℕ → Fm) (y vals : List Bool)
    (hpos : ∀ t < β, (pos t).ev y = (binW β w0).getD t false)
    (hw0 : w0 < N) (hN : N ≤ 2 ^ β)
    (hy : ∀ w < N, y.getD (W + w) false = vals.getD w false) :
    (refF W β N pos).ev y = vals.getD w0 false := by
  have hfeq : ∀ w < N, ((feq β pos w).ev y = true ↔ w = w0) := by
    intro w hw
    unfold feq
    rw [conjL_ev]
    simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    have key : ∀ t < β, ((if w.testBit (β - 1 - t) = true then pos t else (pos t).neg).ev y = true
        ↔ w.testBit (β - 1 - t) = w0.testBit (β - 1 - t)) := by
      intro t ht
      have h := hpos t ht
      rw [binW_getD _ _ _ ht] at h
      split
      · rename_i hb; rw [h, hb]; exact eq_comm
      · rename_i hb
        have hb' : w.testBit (β - 1 - t) = false := by simpa using hb
        simp only [Fm.ev, h, Bool.not_eq_true', hb']
        exact eq_comm
    constructor
    · intro hall
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < β
      · have e : β - 1 - (β - 1 - i) = i := by omega
        have := (key (β - 1 - i) (by omega)).1 (hall _ (by omega))
        rwa [e] at this
      · have hp : 2 ^ β ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
    · rintro rfl t ht
      exact (key t ht).2 rfl
  rw [Bool.eq_iff_iff]
  unfold refF
  rw [disjL_ev]
  constructor
  · rintro ⟨f, hf, he⟩
    simp only [List.mem_map, List.mem_range] at hf
    obtain ⟨w, hw, rfl⟩ := hf
    simp only [Fm.ev, Bool.and_eq_true] at he
    obtain ⟨h1, h2⟩ := he
    rw [hfeq w hw] at h1
    subst h1
    rwa [hy w hw] at h2
  · intro h
    refine ⟨_, List.mem_map.2 ⟨w0, List.mem_range.2 hw0, rfl⟩, ?_⟩
    simp only [Fm.ev, Bool.and_eq_true]
    exact ⟨(hfeq w0 hw0).2 rfl, by rw [hy w0 hw0]; exact h⟩

lemma gateF_ev (g : ℕ) (hg : g < gc P) (vals : List Bool) :
    (gateF n W (gc P) g).ev (P.code ++ rest ++ vals) = gval vals (P.base.gates[g]) := by
  set a := P.code ++ rest with haa
  set β := bw P with hβ
  have hβ' : Nat.size (n + gc P) = β := rfl
  have hβ1 : 1 ≤ β := Nat.size_pos.2 (by omega)
  have hpow : n + gc P < 2 ^ β := Nat.lt_size_self _
  have hcb : ∀ r < 3 + 2 * β,
      (Af W (c0 n (gc P) + 2 * (g * (3 + 2 * β) + r) + 1)).ev (a ++ vals)
        = (gateCode β (P.base.gates[g])).getD r false := by
    intro r hr
    have hlen : g * (3 + 2 * β) + r < (cc P).length := by
      have e : bw P = β := rfl
      rw [cc_length, e]
      have : (g + 1) * (3 + 2 * β) ≤ gc P * (3 + 2 * β) := Nat.mul_le_mul_right _ hg
      rw [Nat.add_mul] at this
      omega
    rw [Af_ev W _ _ ha, haa, code_cc P rest _ hlen]
    exact cc_get P g hg r hr
  have hy : ∀ w < n + g, (a ++ vals).getD (W + w) false = vals.getD w false :=
    fun w _ => getD_app_r _ _ _ _ (by rw [ha])
  have hwf : ∀ i ∈ (P.base.gates[g]).refs, i < n + g := P.base.wf g hg
  have e1 : (Af W (c0 n (gc P) + 2 * (g * (3 + 2 * β) + 1) + 1)).ev (a ++ vals) = _ :=
    hcb 1 (by omega)
  have e2 : (Af W (c0 n (gc P) + 2 * (g * (3 + 2 * β) + 2) + 1)).ev (a ++ vals) = _ :=
    hcb 2 (by omega)
  have ec : (Af W (c0 n (gc P) + 2 * (g * (3 + 2 * β) + 3 + (β - 1)) + 1)).ev (a ++ vals)
      = (gateCode β (P.base.gates[g])).getD (3 + (β - 1)) false := by
    rw [Nat.add_assoc (g * (3 + 2 * β)) 3]
    exact hcb _ (by omega)
  have r1 : ∀ w0 w1 : ℕ, ∀ pre : List Bool, pre.length = 3 →
      gateCode β (P.base.gates[g]) = pre ++ binW β w0 ++ binW β w1 →
      (w0 < n + g →
        (refF W β (n + g) (fun t => Af W (c0 n (gc P) + 2 * (g * (3 + 2 * β) + 3 + t) + 1))).ev
          (a ++ vals) = vals.getD w0 false) ∧
      (w1 < n + g →
        (refF W β (n + g) (fun t => Af W (c0 n (gc P) + 2 * (g * (3 + 2 * β) + 3 + β + t) + 1))).ev
          (a ++ vals) = vals.getD w1 false) := by
    intro w0 w1 pre hpre hc
    constructor
    · intro hw
      refine refF_ev W β (n + g) w0 _ _ vals (fun t ht => ?_) hw (by omega) hy
      rw [Nat.add_assoc (g * (3 + 2 * β)) 3, hcb _ (by omega), hc,
        getD_app_l _ _ _ (by simp [binW_length, hpre, ht]), getD_app_r _ _ _ t (by rw [hpre])]
    · intro hw
      refine refF_ev W β (n + g) w1 _ _ vals (fun t ht => ?_) hw (by omega) hy
      have e : g * (3 + 2 * β) + 3 + β + t = g * (3 + 2 * β) + (3 + β + t) := by omega
      rw [e, hcb _ (by omega), hc, getD_app_r _ _ _ t (by simp [binW_length, hpre])]
  simp only [gateF, Fm.ev, hβ', e1, e2, ec]
  cases hgate : P.base.gates[g] with
  | const c =>
    have : (binW β (if c then 1 else 0)).getD (β - 1) false = c := by
      rw [binW_getD _ _ _ (by omega), Nat.sub_self]
      cases c <;> simp
    have e : (gateCode β (Gate.const c)).getD (3 + (β - 1)) false = c := by
      unfold gateCode
      dsimp only
      rw [getD_app_l _ _ _ (by simp [binW_length]; omega), getD_app_r _ _ _ (β - 1) (by simp)]
      exact this
    rw [e]
    simp [gateCode, gval]
  | not i =>
    have hi : i < n + g := hwf i (by rw [hgate]; simp [Gate.refs])
    have h := (r1 i 0 [true, false, true] rfl (by rw [hgate]; rfl)).1 hi
    rw [h]
    simp [gateCode, gval]
  | and i j =>
    have hi : i < n + g := hwf i (by rw [hgate]; simp [Gate.refs])
    have hj : j < n + g := hwf j (by rw [hgate]; simp [Gate.refs])
    have h := r1 i j [true, true, false] rfl (by rw [hgate]; rfl)
    rw [h.1 hi, h.2 hj]
    simp [gateCode, gval]
  | or i j =>
    have hi : i < n + g := hwf i (by rw [hgate]; simp [Gate.refs])
    have hj : j < n + g := hwf j (by rw [hgate]; simp [Gate.refs])
    have h := r1 i j [true, true, true] rfl (by rw [hgate]; rfl)
    rw [h.1 hi, h.2 hj]
    simp [gateCode, gval]

lemma outF'_ev (j : ℕ) (hj : j < P.outs.length) (vals : List Bool) :
    (outF' n W (gc P) j).ev (P.code ++ rest ++ vals) = vals.getD (P.outs[j]) false := by
  have hpow : n + gc P < 2 ^ bw P := Nat.lt_size_self _
  refine refF_ev W (bw P) (n + gc P) (P.outs[j]) _ _ vals (fun t ht => ?_)
    (P.outs_wf _ (List.getElem_mem hj)) (by omega)
    (fun w _ => getD_app_r _ _ _ _ (by rw [ha]))
  rw [Af_ev W _ _ ha]
  exact code_out P rest j hj t ht

end Sem

/-! ## The evaluator as a program -/

def runS (n W s : ℕ) : ℕ → List Bool → List Bool
  | 0, v => v
  | g + 1, v => runS n W s g v ++ [(gateF n W s g).ev (runS n W s g v)]

lemma runS_length (n W s g : ℕ) (v : List Bool) : (runS n W s g v).length = v.length + g := by
  induction g with
  | zero => rfl
  | succ g ih => simp [runS, ih, Nat.add_assoc]

lemma runS_prog (n W s B : ℕ) : ∀ g, (∀ i < g, (gateF n W s i).sz ≤ B) →
    Prog (W + n) (runS n W s g) (g * B) := by
  intro g
  induction g with
  | zero => intro _; exact (Prog.id (W + n)).mono (by omega)
  | succ g ih =>
    intro hB
    have h1 := ih (fun i hi => hB i (by omega))
    have h2 : Prog (W + n + g) (fun u => u ++ [(gateF n W s g).ev u]) (0 + B) := by
      refine (Prog.id _).append ?_
      have := Prog.formulas (W + n + g) [gateF n W s g] B
        (by simpa using gateF_below n W s g) (by simpa using hB g (by omega))
      exact (this.mono (by simp)).congr (fun _ _ => rfl)
    exact (h1.comp h2 (fun v hv => by rw [runS_length, hv])).mono (by rw [Nat.succ_mul]; omega)

/-- The output of the evaluator under the guess `s` for the number of gates. -/
def evS (n m W s : ℕ) (v : List Bool) : List Bool :=
  (List.range m).map (fun j => (Fm.conj (isS n W s) (outF' n W s j)).ev (runS n W s s v))

lemma evS_prog (n m W s B : ℕ) (hB : ∀ i < s, (gateF n W s i).sz ≤ B)
    (hB' : ∀ j, (Fm.conj (isS n W s) (outF' n W s j)).sz ≤ B) :
    Prog (W + n) (evS n m W s) (s * B + m * B) := by
  have h1 := runS_prog n W s B s hB
  have h2 := Prog.forms (W + n + s) m B (fun j => Fm.conj (isS n W s) (outF' n W s j))
    (fun j _ => ⟨isS_below n W _ s (by omega), outF'_below n W s j⟩) (fun j _ => hB' j)
  exact h1.comp h2 (fun v hv => by rw [runS_length, hv])

lemma prog_or {L f g B1 B2} (m : ℕ) (h1 : Prog L f B1) (h2 : Prog L g B2)
    (hf : ∀ v : List Bool, v.length = L → (f v).length = m)
    (hg : ∀ v : List Bool, v.length = L → (g v).length = m) :
    Prog L (fun v => (List.range m).map (fun j => (f v).getD j false || (g v).getD j false))
      (B1 + B2 + m * 3) := by
  have h3 := Prog.forms (m + m) m 3 (fun j => Fm.disj (.var j) (.var (m + j)))
    (fun j hj => by simp only [Fm.Below]; omega) (fun j _ => by simp [Fm.sz])
  refine ((h1.append h2).comp h3 (fun v hv => by rw [List.length_append, hf v hv, hg v hv])).congr
    (fun v hv => List.map_congr_left (fun j hj => ?_))
  rw [List.mem_range] at hj
  simp only [Fm.ev]
  rw [getD_app_l _ _ _ (by rw [hf v hv]; exact hj),
    getD_app_r _ _ (m + j) j (by rw [hf v hv])]

def anyS (n m W k : ℕ) (v : List Bool) : List Bool :=
  (List.range m).map (fun j => (List.range k).any (fun s => (evS n m W s v).getD j false))

lemma anyS_prog (n m W B : ℕ) : ∀ k, (∀ s < k, ∀ i < s, (gateF n W s i).sz ≤ B) →
    (∀ s < k, ∀ j, (Fm.conj (isS n W s) (outF' n W s j)).sz ≤ B) →
    Prog (W + n) (anyS n m W k) (m * 2 + k * (k * B + m * B + m * 3)) := by
  intro k
  induction k with
  | zero =>
    intro _ _
    have := Prog.forms (W + n) m 2 (fun _ => fls) (fun _ _ => fls_below _) (fun _ _ => le_rfl)
    exact (this.mono (by omega)).congr (fun v _ => by simp [anyS])
  | succ k ih =>
    intro h1 h2
    have p1 := ih (fun s hs => h1 s (by omega)) (fun s hs => h2 s (by omega))
    have p2 := evS_prog n m W k B (h1 k (by omega)) (h2 k (by omega))
    have p := prog_or m p1 p2 (fun v _ => by simp [anyS]) (fun v _ => by simp [evS])
    refine (p.mono ?_).congr (fun v _ => ?_)
    · rw [Nat.succ_mul]
      have : k * (k * B + m * B + m * 3) ≤ k * ((k + 1) * B + m * B + m * 3) :=
        Nat.mul_le_mul_left _ (by rw [Nat.succ_mul]; omega)
      have : k * B ≤ (k + 1) * B := Nat.mul_le_mul_right _ (by omega)
      omega
    · unfold anyS
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      rw [List.range_succ, List.any_append]
      simp [List.getD_eq_getElem?_getD, hj]

/-- The universal circuit: input `a ++ x` with `a` a padded code of length `W`. -/
def univ (n m W : ℕ) (v : List Bool) : List Bool := anyS n m W (W + 1) v

lemma univ_length (n m W : ℕ) (v : List Bool) : (univ n m W v).length = m := by
  simp [univ, anyS]

def uBound (M : ℕ) : ℕ := 1000 * M ^ 5

lemma univ_prog (n m W : ℕ) : Prog (W + n) (univ n m W) (uBound (n + m + W + 2)) := by
  set M := n + m + W + 2 with hM
  have hM2 : 2 ≤ M := by omega
  have hsize : ∀ s ≤ W, Nat.size (n + s) * 4 + 5 ≤ 7 * M := by
    intro s hs
    have : Nat.size (n + s) ≤ n + s := Nat.size_le.2 (Nat.lt_two_pow_self)
    omega
  have hMM : M ≤ M * M := Nat.le_mul_self M
  have h4 : 4 ≤ M * M := Nat.mul_le_mul hM2 hM2
  have hprod : ∀ g s, g ≤ s → s ≤ W → (n + g) * (Nat.size (n + s) * 4 + 5) ≤ 7 * (M * M) := by
    intro g s h1 h2
    have := Nat.mul_le_mul (show n + g ≤ M by omega) (hsize s h2)
    have e : M * (7 * M) = 7 * (M * M) := by ring
    omega
  have p := anyS_prog n m W (100 * (M * M)) (W + 1) (by
    intro s hs i hi
    have := gateF_sz n W s i
    have := hprod i s (by omega) (by omega)
    omega) (by
    intro s hs j
    have h1 := isS_sz n W s
    have h2 := outF'_sz n W s j
    have h3 := hprod s s le_rfl (by omega)
    simp only [Fm.sz]
    omega)
  refine p.mono ?_
  set B := 100 * (M * M) with hB
  have hk : W + 1 ≤ M := by omega
  have hm : m ≤ M := by omega
  have e1 : (W + 1) * B ≤ M * B := Nat.mul_le_mul_right _ hk
  have e2 : m * B ≤ M * B := Nat.mul_le_mul_right _ hm
  have e3 : m * 3 ≤ M * B := Nat.mul_le_mul hm (by omega)
  have e4 : (W + 1) * ((W + 1) * B + m * B + m * 3) ≤ M * (3 * (M * B)) :=
    Nat.mul_le_mul hk (by omega)
  have e5 : M * (3 * (M * B)) = 300 * M ^ 4 := by rw [hB]; ring
  have e6 : M ^ 4 ≤ M ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have e7 : M ≤ M ^ 5 := Nat.le_self_pow (by omega) _
  unfold uBound
  omega

lemma runS_code {n : ℕ} (W : ℕ) (P : MCircuit n) (rest : List Bool)
    (ha : (P.code ++ rest).length = W) (x : List Bool) (hx : x.length = n) :
    ∀ g ≤ gc P, runS n W (gc P) g (P.code ++ rest ++ x)
      = P.code ++ rest ++ runG (P.base.gates.take g) x := by
  intro g
  induction g with
  | zero => intro _; simp [runS, runG]
  | succ g ih =>
    intro hg
    have hg' : g < gc P := by omega
    rw [runS, ih (by omega), gateF_ev W P rest ha g hg', List.append_assoc]
    congr 1
    rw [List.take_succ_eq_append_getElem hg', runG_snoc]

lemma univ_spec {n m : ℕ} (W : ℕ) (P : MCircuit n) (rest : List Bool)
    (ha : (P.code ++ rest).length = W) (hm : P.outs.length = m)
    (x : List Bool) (hx : x.length = n) :
    univ n m W (P.code ++ rest ++ x) = P.eval x := by
  have hs : gc P < W + 1 := by
    have := gc_le_code P
    rw [List.length_append] at ha
    omega
  have hev : ∀ s, ∀ j < m, (evS n m W s (P.code ++ rest ++ x)).getD j false
      = (decide (s = gc P) && (outF' n W s j).ev (runS n W s s (P.code ++ rest ++ x))) := by
    intro s j hj
    have : ∃ t, runS n W s s (P.code ++ rest ++ x) = P.code ++ rest ++ t := by
      have h : ∀ g, ∃ t, runS n W s g (P.code ++ rest ++ x) = P.code ++ rest ++ t := by
        intro g
        induction g with
        | zero => exact ⟨x, rfl⟩
        | succ g ih =>
          obtain ⟨t, ht⟩ := ih
          rw [runS, ht, List.append_assoc]
          exact ⟨_, rfl⟩
      exact h s
    obtain ⟨t, ht⟩ := this
    unfold evS
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    simp only [Option.map_some, Option.getD_some, Fm.ev]
    rw [ht, isS_ev W P rest ha]
  unfold univ anyS MCircuit.eval
  apply List.ext_getElem
  · simp [hm]
  · intro j h1 h2
    have hj : j < m := by simpa using h1
    have hj' : j < P.outs.length := by omega
    simp only [List.getElem_map, List.getElem_range]
    rw [Bool.eq_iff_iff, List.any_eq_true]
    have key : (evS n m W (gc P) (P.code ++ rest ++ x)).getD j false
        = (P.wires x).getD (P.outs[j]) false := by
      rw [hev _ j hj, runS_code W P rest ha x hx _ le_rfl, outF'_ev W P rest ha j hj']
      simp only [decide_true, Bool.true_and]
      rw [wires_eq, List.take_of_length_le le_rfl]
    constructor
    · rintro ⟨s, _, h⟩
      rw [hev s j hj, Bool.and_eq_true, decide_eq_true_iff] at h
      obtain ⟨rfl, h⟩ := h
      rw [← key, hev _ j hj]
      simpa using h
    · intro h
      exact ⟨gc P, List.mem_range.2 hs, by rw [key]; exact h⟩

end Dev.Hybrid
end NearOptOWF
end

section
/-!
# The hybrid template and the distinguisher circuits
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Hybrid
open Dev.Formula Dev.Compiler

/-! ## Comparisons -/

def ltb : List Bool → List Bool → Bool
  | a :: as, b :: bs => (!a && b) || ((a == b) && ltb as bs)
  | _, _ => false

def iffF (a b : Fm) : Fm := .disj (.conj a b) (.conj (.neg a) (.neg b))

lemma iffF_ev (a b : Fm) (y : List Bool) : (iffF a b).ev y = (a.ev y == b.ev y) := by
  simp only [iffF, Fm.ev]
  cases a.ev y <;> cases b.ev y <;> rfl

def ltF : ℕ → ℕ → ℕ → Fm
  | _, _, 0 => fls
  | i, j, k + 1 => .disj (.conj (.neg (.var i)) (.var j))
      (.conj (iffF (.var i) (.var j)) (ltF (i + 1) (j + 1) k))

lemma ltF_sz (k : ℕ) : ∀ i j, (ltF i j k).sz ≤ 15 * k + 2 := by
  induction k with
  | zero => intro i j; simp [ltF]
  | succ k ih =>
    intro i j
    have := ih (i + 1) (j + 1)
    simp only [ltF, iffF, Fm.sz]
    omega

lemma ltF_below (N k : ℕ) : ∀ i j, i + k ≤ N → j + k ≤ N → (ltF i j k).Below N := by
  induction k with
  | zero => intro i j _ _; exact fls_below _
  | succ k ih =>
    intro i j hi hj
    have h1 : i < N := by omega
    have h2 : j < N := by omega
    exact ⟨⟨h1, h2⟩, ⟨⟨h1, h2⟩, ⟨h1, h2⟩⟩, ih _ _ (by omega) (by omega)⟩

lemma ltF_ev (y : List Bool) : ∀ (a b : List Bool) (i j : ℕ), a.length = b.length →
    (∀ t < a.length, y.getD (i + t) false = a.getD t false) →
    (∀ t < b.length, y.getD (j + t) false = b.getD t false) →
    (ltF i j a.length).ev y = ltb a b := by
  intro a
  induction a with
  | nil => intro b i j h _ _; simp [ltF, ltb]
  | cons x a ih =>
    intro b i j h hi hj
    cases b with
    | nil => simp at h
    | cons z b =>
      have h0 := hi 0 (by simp)
      have h1 := hj 0 (by simp)
      simp only [Nat.add_zero, List.getD_cons_zero] at h0 h1
      have := ih b (i + 1) (j + 1) (by simpa using h) (fun t ht => by
        have := hi (t + 1) (by simpa using ht)
        rwa [List.getD_cons_succ, show i + (t + 1) = i + 1 + t by omega] at this) (fun t ht => by
        have := hj (t + 1) (by simpa using ht)
        rwa [List.getD_cons_succ, show j + (t + 1) = j + 1 + t by omega] at this)
      simp only [List.length_cons, ltF, Fm.ev, iffF_ev, h0, h1, this, ltb]

def eqF (i j k : ℕ) : Fm :=
  conjL ((List.range k).map (fun t => iffF (.var (i + t)) (.var (j + t))))

lemma eqF_sz (i j k : ℕ) : (eqF i j k).sz ≤ k * 10 + 1 := by
  have := conjL_sz ((List.range k).map (fun t => iffF (.var (i + t)) (.var (j + t)))) 9 (by
    intro f hf
    simp only [List.mem_map, List.mem_range] at hf
    obtain ⟨t, _, rfl⟩ := hf
    simp [iffF, Fm.sz])
  simpa [eqF] using this

lemma eqF_below (N i j k : ℕ) (hi : i + k ≤ N) (hj : j + k ≤ N) : (eqF i j k).Below N := by
  apply conjL_below
  intro f hf
  simp only [List.mem_map, List.mem_range] at hf
  obtain ⟨t, ht, rfl⟩ := hf
  have h1 : i + t < N := by omega
  have h2 : j + t < N := by omega
  exact ⟨⟨h1, h2⟩, ⟨h1, h2⟩⟩

lemma eqF_ev (y a b : List Bool) (i j : ℕ) (h : a.length = b.length)
    (hi : ∀ t < a.length, y.getD (i + t) false = a.getD t false)
    (hj : ∀ t < b.length, y.getD (j + t) false = b.getD t false) :
    (eqF i j a.length).ev y = decide (a = b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold eqF
  rw [conjL_ev]
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, iffF_ev, Fm.ev, beq_iff_eq]
  constructor
  · intro hh
    apply List.ext_getElem h
    intro t h1 h2
    have := hh t h1
    rw [hi t h1, hj t h2] at this
    simpa [List.getD_eq_getElem?_getD, h1, h2] using this
  · rintro rfl t ht
    rw [hi t ht, hj t ht]

/-! ## The template program -/

section Template
variable (n m Wa Wb : ℕ)

abbrev Kc : ℕ := Wa + Wb + m + n

def tBound (M : ℕ) : ℕ := uBound M + uBound M + 100 * M ^ 2

lemma map_range_getD (y : List Bool) (p : ℕ) (a : List Bool) (k : ℕ) (hk : a.length = k)
    (h : ∀ t < k, y.getD (p + t) false = a.getD t false) :
    (List.range k).map (fun t => y.getD (p + t) false) = a := by
  rw [← map_getD_range a k hk]
  exact List.map_congr_left (fun t ht => h t (List.mem_range.1 ht))

end Template

/-! ## The template circuit -/

lemma runG_consts (l : List Bool) : ∀ v : List Bool, runG (l.map Gate.const) v = v ++ l := by
  induction l with
  | nil => simp [runG]
  | cons b l ih =>
    intro v
    have : runG ((b :: l).map Gate.const) v = runG (l.map Gate.const) (v ++ [b]) := rfl
    rw [this, ih]
    simp

def constGates (K : ℕ) (c : List Bool) : List Gate :=
  (List.range K).map (fun i => Gate.const (c.getD i false))

lemma constGates_eq (K : ℕ) (c : List Bool) (h : c.length = K) :
    constGates K c = c.map Gate.const := by
  conv_rhs => rw [← map_getD_range c K h]
  simp [constGates, List.map_map, Function.comp_def]

def mkT (n K : ℕ) (P : List Gate) (os : List ℕ) (hP : WF (n + K) P)
    (ho : ∀ o ∈ os, o < n + K + P.length) (c : List Bool) : MCircuit n where
  base :=
    { gates := constGates K c ++ P
      wf := by
        have : WF n (constGates K c ++ P) := by
          refine WF_append (fun g hg i hi => ?_) (by simpa [constGates] using hP)
          simp [constGates, Gate.refs] at hi
        exact this }
  outs := os
  outs_wf := fun i hi => by
    have := ho i hi
    simp only [List.length_append, constGates, List.length_map, List.length_range]
    omega

section MkT
variable {n K : ℕ} {P : List Gate} {os : List ℕ} {hP : WF (n + K) P}
  {ho : ∀ o ∈ os, o < n + K + P.length}

lemma mkT_size (c : List Bool) : (mkT n K P os hP ho c).size = K + P.length + os.length := by
  simp [mkT, MCircuit.size, constGates]

lemma mkT_eval (c x : List Bool) (hc : c.length = K) :
    (mkT n K P os hP ho c).eval x = os.map (fun o => (runG P (x ++ c)).getD o false) := by
  unfold MCircuit.eval
  rw [wires_eq]
  simp only [mkT]
  rw [runG_append, constGates_eq K c hc, runG_consts]

end MkT

/-! ## Codes -/

lemma tup_append (l l' : List (List Bool)) :
    QAdvFew.PoQOracle.tup (l ++ l') = QAdvFew.PoQOracle.tup l ++ QAdvFew.PoQOracle.tup l' := by
  simp [QAdvFew.PoQOracle.tup, List.flatMap_append]

lemma tup_length (l : List (List Bool)) :
    (QAdvFew.PoQOracle.tup l).length = (l.map (fun u => 2 * u.length + 2)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : QAdvFew.PoQOracle.tup (a :: l) =
        enc a ++ [false, false] ++ QAdvFew.PoQOracle.tup l := by
      simp [QAdvFew.PoQOracle.tup, enc]
    rw [e]
    simp [ih, enc_length]
    omega

lemma code_length {n : ℕ} (C : MCircuit n) : C.code.length =
    2 * n + 2 * C.base.gates.length + 6 +
      2 * (C.base.gates.length * (3 + 2 * Nat.size (n + C.base.gates.length))) +
      C.outs.length * (2 * Nat.size (n + C.base.gates.length) + 2) := by
  have h := cc_length C
  unfold cc gc bw at h
  have : (C.outs.map (binW (Nat.size (n + C.base.gates.length)))).map (fun u => 2 * u.length + 2)
      = List.replicate C.outs.length (2 * Nat.size (n + C.base.gates.length) + 2) := by
    rw [List.map_map, ← List.map_const']
    exact List.map_congr_left (fun a _ => by simp [binW_length])
  unfold MCircuit.code
  rw [tup_length, List.map_append, List.sum_append, this, List.sum_replicate]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary,
    List.length_replicate, h, smul_eq_mul, gc, bw]
  ring

lemma size_le_code {n : ℕ} (C : MCircuit n) : C.size ≤ C.code.length := by
  rw [code_length, MCircuit.size]
  have : C.outs.length * 1 ≤ C.outs.length * (2 * Nat.size (n + C.base.gates.length) + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

lemma two_le_code {n : ℕ} (C : MCircuit n) : 2 ≤ C.code.length := by
  rw [code_length]; omega

lemma code_le {n : ℕ} (C : MCircuit n) : C.code.length ≤ 20 * (n + C.size + 2) ^ 2 := by
  rw [code_length]
  set g := C.base.gates.length with hg
  set o := C.outs.length with ho
  have hs : C.size = g + o := rfl
  set T := n + C.size + 2 with hT
  have hβ : Nat.size (n + g) ≤ T := le_trans (Nat.size_le.2 Nat.lt_two_pow_self) (by omega)
  have h1 : g * (3 + 2 * Nat.size (n + g)) ≤ T * (5 * T) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : o * (2 * Nat.size (n + g) + 2) ≤ T * (4 * T) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : T ≤ T * T := Nat.le_mul_self T
  have e1 : T * (5 * T) = 5 * (T * T) := by ring
  have e2 : T * (4 * T) = 4 * (T * T) := by ring
  rw [sq]
  omega

lemma code_wiring {n : ℕ} (K : ℕ) (C : List Bool → MCircuit n) (rest : List Gate) (os : List ℕ)
    (hg : ∀ c, (C c).base.gates = constGates K c ++ rest) (ho : ∀ c, (C c).outs = os) :
    Wiring K (fun c => (C c).code) := by
  set G := K + rest.length with hG
  set β := Nat.size (n + G) with hβ
  have hlen : ∀ c, (C c).base.gates.length = G := fun c => by
    rw [hg c]; simp [constGates, hG]
  have hcc : ∀ c, circuitCode n G (C c).base =
      (List.range K).flatMap (fun i => gateCode β (.const (c.getD i false)))
        ++ rest.flatMap (gateCode β) := by
    intro c
    unfold circuitCode
    rw [hlen c, Nat.sub_self, Nat.zero_mul, List.replicate_zero, List.append_nil, hg c, ← hβ]
    simp [constGates, List.map_map, List.flatten_eq_flatMap, List.flatMap_map, Function.comp_def]
  have hcode : ∀ c, (C c).code = QAdvFew.PoQOracle.tup ([unary n, unary G]) ++
      QAdvFew.PoQOracle.tup [(List.range K).flatMap (fun i => gateCode β (.const (c.getD i false)))
        ++ rest.flatMap (gateCode β)] ++
      QAdvFew.PoQOracle.tup (os.map (binW β)) := by
    intro c
    unfold MCircuit.code
    rw [hlen c, ho c, ← hβ, hcc c, ← tup_append, ← tup_append]
    rfl
  refine Wiring.congr ?_ (fun c _ => (hcode c).symm)
  refine ((Wiring.const K _).append ?_).append (Wiring.const K _)
  refine Wiring.tup_cons (l := fun _ => []) ?_ (Wiring.tup_nil K)
  refine Wiring.append ?_ (Wiring.const K _)
  refine Wiring.flatMap _ _ (fun i hi => ?_)
  rw [List.mem_range] at hi
  have hbin : Wiring K (fun c => binW β (if c.getD i false = true then 1 else 0)) := by
    have : Wiring K (fun c => (List.finRange β).flatMap
        (fun j : Fin β => if β - 1 - (j : ℕ) = 0 then [c.getD i false] else [false])) := by
      refine Wiring.flatMap _ _ (fun j _ => ?_)
      split
      · exact Wiring.bit K i hi
      · exact Wiring.const K _
    refine this.congr (fun c _ => ?_)
    have e : binW β (if c.getD i false = true then 1 else 0) = (List.finRange β).map
        (fun j : Fin β => (if c.getD i false = true then 1 else 0 : ℕ).testBit (β - 1 - j)) := by
      rw [binW, List.ofFn_eq_map]
    rw [e, List.map_eq_flatMap]
    congr 1
    funext j
    split
    · rename_i h
      rw [h]
      cases c.getD i false <;> rfl
    · rename_i h
      cases c.getD i false
      · simp
      · simp only [if_true, List.cons.injEq, and_true]
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h
        rw [hd, Nat.testBit_succ]
        simp
  exact (((Wiring.const K [true, false, false]).append hbin).append
    (Wiring.const K (binW β 0))).congr (fun c _ => rfl)

/-! ## Reading padded outputs -/

lemma of_unpadOut (o : List Bool) (h : unpadOut o ≠ []) :
    ∃ j, o = unpadOut o ++ true :: List.replicate j false := by
  unfold unpadOut at h ⊢
  have hsplit := List.takeWhile_append_dropWhile (p := fun b => !b) (l := o.reverse)
  have htake : o.reverse.takeWhile (fun b => !b) =
      List.replicate (o.reverse.takeWhile (fun b => !b)).length false := by
    rw [List.eq_replicate_iff]
    refine ⟨rfl, fun b hb => ?_⟩
    have := List.mem_takeWhile_imp hb
    simpa using this
  cases hd : o.reverse.dropWhile (fun b => !b) with
  | nil => rw [hd] at h; simp at h
  | cons a r =>
    have ha : a = true := by
      have := List.head_dropWhile_not (fun b => !b) (l := o.reverse) (by rw [hd]; simp)
      simpa [hd] using this
    refine ⟨(o.reverse.takeWhile (fun b => !b)).length, ?_⟩
    rw [hd, htake, ha] at hsplit
    have := congrArg List.reverse hsplit
    simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.reverse_reverse, List.append_assoc, List.singleton_append] at this
    simpa using this.symm

lemma padIn_unpad (k : ℕ) (o : List Bool) (h : unpadOut o ≠ []) :
    padIn k (unpadOut o) =
      (List.range k).map (fun i => (o ++ [false]).getD (min i o.length) false) := by
  obtain ⟨j, hj⟩ := of_unpadOut o h
  set s := unpadOut o with hs
  have hpl : (padIn k s).length = k := by
    simp [padIn]
    omega
  apply List.ext_getElem
  · simp [hpl]
  intro i h1 h2
  have hik : i < k := by omega
  have e1 : (padIn k s)[i] = (s ++ true :: List.replicate k false).getD i false := by
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp [padIn]
  have e2 : (o ++ [false]).getD (min i o.length) false = o.getD i false := by
    by_cases hi : i < o.length
    · rw [Nat.min_eq_left hi.le, getD_app_l _ _ _ hi]
    · rw [Nat.min_eq_right (by omega), getD_app_r _ _ _ 0 (by omega),
        List.getD_eq_default o false (by omega : o.length ≤ i)]
      rfl
  simp only [List.getElem_map, List.getElem_range]
  rw [e1, e2, hj]
  have rep : ∀ a b : ℕ, (true :: List.replicate a false).getD b false
      = (true :: List.replicate 0 false).getD b false := by
    intro a b
    cases b with
    | zero => rfl
    | succ b =>
      have : ∀ c : ℕ, (List.replicate c false).getD b false = false := by
        intro c
        by_cases hb : b < c
        · simp [List.getD_eq_getElem?_getD, hb]
        · rw [List.getD_eq_default _ _ (by simpa using hb)]
      simp only [List.getD_cons_succ, this]
  by_cases hi : i < s.length
  · rw [getD_app_l _ _ _ hi, getD_app_l _ _ _ hi]
  · rw [getD_app_r _ _ _ (i - s.length) (by omega), getD_app_r _ _ _ (i - s.length) (by omega),
      rep k, rep j]

end Dev.Hybrid
end NearOptOWF
end

section
/-!
# The distinguisher circuit of the security reductions
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Hybrid
open Dev.Formula Dev.Compiler

lemma prog_const (L : ℕ) (s : List Bool) : Prog L (fun _ => s) (s.length * 2) := by
  have := Prog.formulas L (s.map (fun b => lit (b = true))) 2 (by
    intro f hf
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hf
    exact lit_below _ _) (by
    intro f hf
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hf
    exact lit_sz _)
  refine (this.mono (by simp)).congr (fun v _ => ?_)
  rw [List.map_map]
  conv_rhs => rw [← List.map_id s]
  exact List.map_congr_left (fun b _ => by cases b <;> simp)

/-! ## Front end: from `tup [kp, w]` to the input of the punctured-circuit machine -/

def alive (N j : ℕ) : Fm := conjL ((List.range j).map (fun t => inp N (2 * t)))

lemma alive_below (N j : ℕ) : (alive N j).Below N := by
  apply conjL_below
  intro f hf
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hf
  exact inp_below _ _

lemma alive_sz (N j : ℕ) : (alive N j).sz ≤ j * 3 + 1 := by
  have := conjL_sz ((List.range j).map (fun t => inp N (2 * t))) 2 (by
    intro f hf
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hf
    exact inp_sz _ _)
  simpa [alive] using this

def uF (N : ℕ) (P : List Bool) (r : ℕ) : Fm :=
  if r < P.length then lit (P.getD r false = true)
  else
    let t := r - P.length
    .disj (.conj (alive N (t / 2)) (inp N t))
      (.conj (lit (t % 2 = 0 ∧ 2 ≤ t)) (.conj (alive N (t / 2 - 1)) (.neg (alive N (t / 2)))))

def vF (N Lk j : ℕ) : Fm :=
  disjL ((List.range (Lk + 1)).map (fun L =>
    .conj (.conj (alive N L) (.neg (inp N (2 * L)))) (inp N (2 * L + 2 + 2 * j + 1))))

lemma uF_below (N : ℕ) (P : List Bool) (r : ℕ) : (uF N P r).Below N := by
  unfold uF
  split
  · exact lit_below _ _
  · exact ⟨⟨alive_below _ _, inp_below _ _⟩, lit_below _ _,
      alive_below _ _, alive_below _ _⟩

lemma uF_sz (N : ℕ) (P : List Bool) (r : ℕ) : (uF N P r).sz ≤ 9 * r + 20 := by
  unfold uF
  split
  · have := lit_sz (P.getD r false = true); omega
  · simp only [Fm.sz]
    have ht : r - P.length ≤ r := Nat.sub_le _ _
    set t := r - P.length
    have := alive_sz N (t / 2)
    have := alive_sz N (t / 2 - 1)
    have := inp_sz N t
    have := lit_sz (t % 2 = 0 ∧ 2 ≤ t)
    omega

lemma vF_below (N Lk j : ℕ) : (vF N Lk j).Below N := by
  apply disjL_below
  intro f hf
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hf
  exact ⟨⟨alive_below _ _, inp_below _ _⟩, inp_below _ _⟩

lemma vF_sz (N Lk j : ℕ) : (vF N Lk j).sz ≤ (Lk + 1) * (3 * Lk + 20) + 2 := by
  have := disjL_sz ((List.range (Lk + 1)).map (fun L =>
      Fm.conj (.conj (alive N L) (.neg (inp N (2 * L)))) (inp N (2 * L + 2 + 2 * j + 1))))
    (3 * Lk + 19) (by
    intro f hf
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hf
    rw [List.mem_range] at hL
    have := alive_sz N L
    have := inp_sz N (2 * L)
    have := inp_sz N (2 * L + 2 + 2 * j + 1)
    simp only [Fm.sz]
    omega)
  simpa [vF] using this

section Front
variable (N Lk m : ℕ) (kp w : List Bool) (hkp : kp.length ≤ Lk) (hw : w.length = m)
  (hN : N = 2 * Lk + 2 * m + 5)
include hkp hw hN

lemma front_len : (QAdvFew.PoQOracle.tup [kp, w]).length < N := by
  rw [tup_length]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

omit hkp hw hN in
lemma tup_two : QAdvFew.PoQOracle.tup [kp, w] =
    QAdvFew.PoQOracle.tup [kp] ++ QAdvFew.PoQOracle.tup [w] := by
  rw [← tup_append]; rfl

omit hkp hw hN in
lemma tup_one (u : List Bool) : QAdvFew.PoQOracle.tup [u] = enc u ++ [false, false] := by
  simp [QAdvFew.PoQOracle.tup, enc]

lemma inp_y (i : ℕ) : (inp N i).ev (padIn N (QAdvFew.PoQOracle.tup [kp, w]))
    = (padIn N (QAdvFew.PoQOracle.tup [kp, w])).getD i false :=
  inp_ev _ _ _ (padIn_length _ _ (front_len N Lk m kp w hkp hw hN))

lemma y_low (i : ℕ) (hi : i < 2 * kp.length + 2) :
    (padIn N (QAdvFew.PoQOracle.tup [kp, w])).getD i false
      = (QAdvFew.PoQOracle.tup [kp]).getD i false := by
  have hl : (QAdvFew.PoQOracle.tup [kp]).length = 2 * kp.length + 2 := by
    rw [tup_one]; simp [enc_length]
  rw [padIn_lt _ _ (front_len N Lk m kp w hkp hw hN) i (by
      rw [tup_two, List.length_append]; omega),
    tup_two, getD_app_l _ _ _ (by omega)]

lemma y_even (j : ℕ) (hj : j ≤ kp.length) :
    (padIn N (QAdvFew.PoQOracle.tup [kp, w])).getD (2 * j) false = decide (j < kp.length) := by
  rw [y_low N Lk m kp w hkp hw hN _ (by omega), tup_one]
  rcases lt_or_eq_of_le hj with h | h
  · rw [getD_app_l _ _ _ (by rw [enc_length]; omega), (enc_get kp j h).1]
    simp [h]
  · rw [getD_app_r _ _ _ 0 (by rw [enc_length]; omega)]
    simp [h]

lemma alive_y (j : ℕ) :
    (alive N j).ev (padIn N (QAdvFew.PoQOracle.tup [kp, w])) = decide (j ≤ kp.length) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold alive
  rw [conjL_ev]
  constructor
  · intro h
    by_contra hc
    have := h (inp N (2 * kp.length))
      (List.mem_map.2 ⟨kp.length, List.mem_range.2 (by omega), rfl⟩)
    rw [inp_y N Lk m kp w hkp hw hN, y_even N Lk m kp w hkp hw hN _ le_rfl] at this
    simp at this
  · intro hj f hf
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hf
    rw [List.mem_range] at ht
    rw [inp_y N Lk m kp w hkp hw hN, y_even N Lk m kp w hkp hw hN _ (by omega)]
    simp; omega

lemma vF_y (j : ℕ) (hj : j < m) :
    (vF N Lk j).ev (padIn N (QAdvFew.PoQOracle.tup [kp, w])) = w.getD j false := by
  have hval : (padIn N (QAdvFew.PoQOracle.tup [kp, w])).getD (2 * kp.length + 2 + 2 * j + 1) false
      = w.getD j false := by
    have hl : (QAdvFew.PoQOracle.tup [kp]).length = 2 * kp.length + 2 := by
      rw [tup_one]; simp [enc_length]
    have hl' : (QAdvFew.PoQOracle.tup [w]).length = 2 * w.length + 2 := by
      rw [tup_one]; simp [enc_length]
    rw [padIn_lt _ _ (front_len N Lk m kp w hkp hw hN) _ (by
        rw [tup_two, List.length_append]; omega),
      tup_two, getD_app_r _ _ _ (2 * j + 1) (by omega), tup_one,
      getD_app_l _ _ _ (by rw [enc_length]; omega)]
    exact (enc_get w j (by omega)).2
  have key : ∀ L, (Fm.conj (.conj (alive N L) (.neg (inp N (2 * L)))) (inp N (2 * L + 2 + 2 * j + 1))).ev
      (padIn N (QAdvFew.PoQOracle.tup [kp, w])) = true ↔
      L = kp.length ∧ w.getD j false = true := by
    intro L
    simp only [Fm.ev, Bool.and_eq_true, Bool.not_eq_true', alive_y N Lk m kp w hkp hw hN,
      inp_y N Lk m kp w hkp hw hN, decide_eq_true_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [y_even N Lk m kp w hkp hw hN L h1, decide_eq_false_iff_not] at h2
      have : L = kp.length := by omega
      subst this
      rw [hval] at h3
      exact ⟨rfl, h3⟩
    · rintro ⟨rfl, h⟩
      refine ⟨⟨le_rfl, ?_⟩, by rw [hval]; exact h⟩
      rw [y_even N Lk m kp w hkp hw hN _ le_rfl]
      simp
  rw [Bool.eq_iff_iff]
  unfold vF
  rw [disjL_ev]
  constructor
  · rintro ⟨f, hf, he⟩
    obtain ⟨L, _, rfl⟩ := List.mem_map.1 hf
    exact ((key L).1 he).2
  · intro h
    exact ⟨_, List.mem_map.2 ⟨kp.length, List.mem_range.2 (by omega), rfl⟩, (key _).2 ⟨rfl, h⟩⟩

lemma uF_y (P : List Bool) (r : ℕ) :
    (uF N P r).ev (padIn N (QAdvFew.PoQOracle.tup [kp, w]))
      = (P ++ QAdvFew.PoQOracle.tup [kp] ++ [true]).getD r false := by
  have hl : (QAdvFew.PoQOracle.tup [kp]).length = 2 * kp.length + 2 := by
    rw [tup_one]; simp [enc_length]
  unfold uF
  split
  · rename_i h
    rw [lit_ev, List.append_assoc, getD_app_l _ _ _ h]
    simp
  · rename_i h
    obtain ⟨t, rfl⟩ : ∃ t, r = P.length + t := ⟨r - P.length, by omega⟩
    simp only [Nat.add_sub_cancel_left, Fm.ev, lit_ev, alive_y N Lk m kp w hkp hw hN,
      inp_y N Lk m kp w hkp hw hN]
    rw [List.append_assoc, getD_app_r _ _ _ t rfl]
    rcases lt_trichotomy t (2 * kp.length + 2) with ht | ht | ht
    · have h1 : t / 2 ≤ kp.length := by omega
      have h2 : t / 2 - 1 ≤ kp.length := by omega
      rw [y_low N Lk m kp w hkp hw hN t ht, getD_app_l _ _ _ (by omega)]
      simp [h1]
    · have h1 : ¬ t / 2 ≤ kp.length := by omega
      have h2 : t / 2 - 1 ≤ kp.length := by omega
      have h3 : t % 2 = 0 ∧ 2 ≤ t := by omega
      rw [getD_app_r _ _ _ 0 (by omega)]
      simp [h1, h2, h3]
    · have h1 : ¬ t / 2 ≤ kp.length := by omega
      have h3 : ¬ ((t % 2 = 0 ∧ 2 ≤ t) ∧ t / 2 - 1 ≤ kp.length) := by omega
      rw [List.getD_eq_default (QAdvFew.PoQOracle.tup [kp] ++ [true]) false
        (by simp [hl]; omega : _ ≤ t)]
      simp only [h1, decide_false, Bool.false_and, Bool.false_or, Bool.not_false,
        Bool.and_true]
      rw [← Bool.decide_and, decide_eq_false h3]

end Front

lemma padIn_prefix (Np : ℕ) (s : List Bool) (h : s.length < Np) (r : ℕ) (hr : r < Np) :
    (padIn Np s).getD r false = (s ++ [true]).getD r false := by
  rcases lt_trichotomy r s.length with h' | h' | h'
  · rw [padIn_lt _ _ h r h', getD_app_l _ _ _ h']
  · subst h'
    rw [padIn_mark _ _ h, getD_app_r _ _ _ 0 (by omega)]
    rfl
  · rw [padIn_gt _ _ h r h', List.getD_eq_default _ _ (by simp; omega)]

/-- The front end as a program. -/
lemma front_prog (Lk m Np : ℕ) (P : List Bool) (hNp : P.length + 2 * Lk + 2 < Np) :
    ∃ f : List Bool → List Bool,
      Prog (2 * Lk + 2 * m + 5) f
        (Np * (9 * Np + 20) + m * ((Lk + 1) * (3 * Lk + 20) + 2)) ∧
      (∀ y, (f y).length = Np + m) ∧
      ∀ kp w : List Bool, kp.length ≤ Lk → w.length = m →
        f (padIn (2 * Lk + 2 * m + 5) (QAdvFew.PoQOracle.tup [kp, w]))
          = padIn Np (P ++ QAdvFew.PoQOracle.tup [kp]) ++ w := by
  set N := 2 * Lk + 2 * m + 5 with hN
  have h1 := Prog.forms N Np (9 * Np + 20) (uF N P) (fun j _ => uF_below _ _ _)
    (fun j hj => le_trans (uF_sz N P j) (by omega))
  have h2 := Prog.forms N m ((Lk + 1) * (3 * Lk + 20) + 2) (vF N Lk) (fun j _ => vF_below _ _ _)
    (fun j _ => vF_sz _ _ _)
  refine ⟨_, h1.append h2, fun y => by simp, fun kp w hkp hw => ?_⟩
  have hl : (QAdvFew.PoQOracle.tup [kp]).length = 2 * kp.length + 2 := by
    rw [tup_one]; simp [enc_length]
  have hs : (P ++ QAdvFew.PoQOracle.tup [kp]).length < Np := by
    rw [List.length_append]; omega
  congr 1
  · refine Eq.trans ?_ (map_getD_range _ Np (padIn_length _ _ hs))
    apply List.map_congr_left
    intro r hr
    rw [List.mem_range] at hr
    rw [uF_y N Lk m kp w hkp hw hN, padIn_prefix _ _ hs r hr]
  · refine Eq.trans ?_ (map_getD_range _ m hw)
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    exact vF_y N Lk m kp w hkp hw hN j hj

/-- Front end, punctured-circuit machine and the constants of the other key. -/
lemma consts_prog (Lk m Np : ℕ) (P : List Bool) (hNp : P.length + 2 * Lk + 2 < Np)
    (CP : MCircuit Np) (pre post xs : List Bool) :
    ∃ f : List Bool → List Bool,
      Prog (2 * Lk + 2 * m + 5) f
        (2 * (Np * (9 * Np + 20) + m * ((Lk + 1) * (3 * Lk + 20) + 2)) + CP.base.gates.length
          + (pre.length + post.length + xs.length) * 2) ∧
      (∀ y, y.length = 2 * Lk + 2 * m + 5 →
        (f y).length = pre.length + CP.outs.length + post.length + m + xs.length) ∧
      ∀ kp w : List Bool, kp.length ≤ Lk → w.length = m →
        f (padIn (2 * Lk + 2 * m + 5) (QAdvFew.PoQOracle.tup [kp, w]))
          = pre ++ CP.eval (padIn Np (P ++ QAdvFew.PoQOracle.tup [kp])) ++ post ++ w ++ xs := by
  obtain ⟨f, hf, hfl, hfs⟩ := front_prog Lk m Np P hNp
  have take : Prog (Np + m) (fun z => CP.eval ((List.range Np).map (fun i => z.getD (0 + i) false)))
      CP.base.gates.length :=
    ((Prog.proj (Np + m) 0 Np (by omega)).comp (Prog.circuit CP) (fun _ _ => by simp)).mono
      (by omega)
  have rest := Prog.proj (Np + m) Np m le_rfl
  have g1 := hf.comp take (fun y _ => hfl y)
  have g2 := hf.comp rest (fun y _ => hfl y)
  have all := ((((prog_const (2 * Lk + 2 * m + 5) pre).append g1).append
    (prog_const (2 * Lk + 2 * m + 5) post)).append g2).append
    (prog_const (2 * Lk + 2 * m + 5) xs)
  refine ⟨_, all.mono (by omega), fun y _ => by simp [MCircuit.eval]; omega, ?_⟩
  intro kp w hkp hw
  have h := hfs kp w hkp hw
  have hl : (QAdvFew.PoQOracle.tup [kp]).length = 2 * kp.length + 2 := by
    rw [tup_one]; simp [enc_length]
  have hs : (P ++ QAdvFew.PoQOracle.tup [kp]).length < Np := by
    rw [List.length_append]; omega
  have hp := padIn_length Np _ hs
  simp only [h]
  have e1 : (List.range Np).map
      (fun i => (padIn Np (P ++ QAdvFew.PoQOracle.tup [kp]) ++ w).getD (0 + i) false)
        = padIn Np (P ++ QAdvFew.PoQOracle.tup [kp]) :=
    map_range_getD _ 0 _ Np hp (fun t ht => by rw [Nat.zero_add, getD_app_l _ _ _ (by omega)])
  have e2 : (List.range m).map
      (fun i => (padIn Np (P ++ QAdvFew.PoQOracle.tup [kp]) ++ w).getD (Np + i) false) = w :=
    map_range_getD _ Np w m hw (fun t _ => getD_app_r _ _ _ _ (by rw [hp]))
  rw [e1, e2]

/-! ## Back end: obfuscate the template and run the given distinguisher -/

lemma padTo_size {n : ℕ} (S : ℕ) (C : MCircuit n) (h : C.size ≤ S) : (padTo S C).size = S := by
  unfold padTo MCircuit.size at *
  simp only [List.length_append, List.length_replicate]
  omega

lemma coinAvg_cast (coins : ℕ → ℕ) (s S : ℕ) (h : s = S) (Q : (Fin (coins s) → Bool) → ℝ) :
    coinAvg (coins S) (fun ρ => Q (fun i => ρ (Fin.cast (congrArg coins h) i)))
      = coinAvg (coins s) Q := by
  subst h
  rfl

lemma obfPad_eq (O : MIOScheme) (lam n S : ℕ) (C : MCircuit n)
    (ρ : Fin (O.coins lam n S) → Bool) (h : (padTo S C).size = S) :
    obfPad O lam n S C ρ =
      O.obf lam n (padTo S C) (fun i => ρ (Fin.cast (congrArg (O.coins lam n) h) i)) := by
  unfold obfPad
  rw [dif_pos h]

lemma bits_cast {a b : ℕ} (h : a = b) (ρ : Fin b → Bool) :
    bits (fun i => ρ (Fin.cast h i)) = bits ρ := by
  subst h
  rfl

lemma back_prog (O : MIOScheme) (MO : OracleTM) (lam n S K : ℕ) (T : List Bool → MCircuit n)
    (hT : Wiring K (fun c => (padTo S (T c)).code))
    (hTs : ∀ c, (padTo S (T c)).size = S)
    (Lc : ℕ) (hLc : ∀ c, (padTo S (T c)).code.length = Lc)
    (No To : ℕ) (CO : MCircuit No)
    (hCO : ∀ (w : List (List Bool)) (out : List Bool),
        (QAdvFew.PoQOracle.tup w).length < No → RunsWithin MO w out To →
          unpadOut (CO.eval (padIn No (QAdvFew.PoQOracle.tup w))) = out)
    (hrun : ∀ (C : MCircuit n) (ρ : Fin (O.coins lam n C.size) → Bool), C.size = S →
      C.code.length = Lc →
      RunsWithin MO [unary lam, C.code, bits ρ] (O.obf lam n C ρ).code To)
    (hNo : 2 * (lam + Lc + O.coins lam n S) + 6 < No)
    (k : ℕ) (D : MCircuit k) (ρ : Fin (O.coins lam n S) → Bool) :
    ∃ f : List Bool → List Bool,
      Prog K f (CO.base.gates.length + D.base.gates.length + 10) ∧
      (∀ c, (f c).length = 1) ∧
      ∀ c : List Bool, c.length = K →
        accepts D (obfPad O lam n S (T c) ρ).code = if f c = [true] then 1 else 0 := by
  -- the obfuscator input
  have w1 : Wiring K (fun c => padIn No (QAdvFew.PoQOracle.tup
      [unary lam, (padTo S (T c)).code, bits ρ])) := by
    refine Wiring.padIn No ?_
    refine Wiring.tup_cons (l := fun c => [(padTo S (T c)).code, bits ρ]) (Wiring.const K _) ?_
    refine Wiring.tup_cons (l := fun _ => [bits ρ]) hT ?_
    exact Wiring.const K _
  set w := fun c => padIn No (QAdvFew.PoQOracle.tup [unary lam, (padTo S (T c)).code, bits ρ])
    with hw
  have htl : ∀ c, (QAdvFew.PoQOracle.tup [unary lam, (padTo S (T c)).code, bits ρ]).length < No := by
    intro c
    rw [tup_length]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hLc c, unary, bits,
      List.length_replicate, List.length_ofFn]
    omega
  have hwl : ∀ c, (w c).length = No := fun c => padIn_length _ _ (htl c)
  have p1 := w1.prog.comp (Prog.circuit CO) (fun c _ => hwl c)
  have hol : ∀ z, (CO.eval z).length = CO.outs.length := fun z => by simp [MCircuit.eval]
  set Wo := CO.outs.length with hWo
  have p2 := p1.append (prog_const K [false])
  have sel := Prog.select (Wo + 1) ((List.range k).map (fun i => min i Wo)) (by
    intro i hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hi
    omega)
  have p3 := p2.comp sel (fun c _ => by rw [List.length_append, hol]; rfl)
  have p4 := p3.comp (Prog.circuit D) (fun c _ => by simp)
  have hd : Prog D.outs.length (fun z => [z.headD false]) 2 := by
    by_cases h : D.outs.length = 0
    · have := Prog.formulas D.outs.length [fls] 2 (by simp [fls_below]) (by simp)
      refine (this.mono (by simp)).congr (fun z hz => ?_)
      have : z = [] := List.length_eq_zero_iff.1 (hz.trans h)
      simp [this]
    · have := Prog.formulas D.outs.length [Fm.var 0] 2 (by
        simp only [List.mem_singleton, forall_eq, Fm.Below]; omega) (by simp [Fm.sz])
      refine (this.mono (by simp)).congr (fun z hz => ?_)
      cases z with
      | nil => simp at hz; omega
      | cons a z => simp [Fm.ev]
  have p5 := p4.comp hd (fun c _ => by simp [MCircuit.eval])
  refine ⟨_, p5.mono (by simp; omega), fun c => rfl, fun c hc => ?_⟩
  have key : ∀ (C : MCircuit n) (ρ' : Fin (O.coins lam n C.size) → Bool), C.size = S →
      C.code.length = Lc → bits ρ' = bits ρ → C.code = (padTo S (T c)).code →
      RunsWithin MO [unary lam, (padTo S (T c)).code, bits ρ] (O.obf lam n C ρ').code To := by
    intro C ρ' h1 h2 h3 h4
    have := hrun C ρ' h1 h2
    rwa [h3, h4] at this
  set ρ' : Fin (O.coins lam n (padTo S (T c)).size) → Bool :=
    fun i => ρ (Fin.cast (congrArg (O.coins lam n) (hTs c)) i) with hρ'
  have hb : bits ρ' = bits ρ := bits_cast _ ρ
  have hu := hCO _ _ (htl c) (key _ ρ' (hTs c) (hLc c) hb rfl)
  rw [obfPad_eq O lam n S (T c) ρ (hTs c), ← hρ']
  set code := (O.obf lam n (padTo S (T c)) ρ').code with hcode
  have hu' : unpadOut (CO.eval (w c)) = code := hu
  have hne : unpadOut (CO.eval (w c)) ≠ [] := by
    rw [hu']
    intro h
    have := two_le_code (O.obf lam n (padTo S (T c)) ρ')
    rw [← hcode, h] at this
    simp at this
  have hp := padIn_unpad k _ hne
  rw [hu', hol] at hp
  have e : (List.map (fun i => min i Wo) (List.range k)).map
      (fun i => (CO.eval (w c) ++ [false]).getD i false) = padIn k code := by
    rw [hp, List.map_map]
    rfl
  unfold accepts
  simp only [e, List.cons.injEq, and_true]

/-! ## The whole distinguisher -/

lemma dist_circuit {N K Bf Bb : ℕ} {f g : List Bool → List Bool} (hf : Prog N f Bf)
    (hg : Prog K g Bb) (hfl : ∀ y : List Bool, y.length = N → (f y).length = K)
    (hgl : ∀ c, (g c).length = 1) :
    ∃ D' : MCircuit N, D'.size ≤ Bf + Bb + 1 ∧
      ∀ s : List Bool, s.length < N → ∀ c : List Bool, c.length = K → f (padIn N s) = c →
        ∀ a : ℝ, a = (if g c = [true] then 1 else 0) → a = accepts D' s := by
  obtain ⟨D', h1, h2, h3⟩ := (hf.comp hg hfl).toCircuit 1 (fun y _ => hgl _)
  refine ⟨D', by unfold MCircuit.size; omega, fun s hs c _ hfc a ha => ?_⟩
  rw [ha]
  unfold accepts
  rw [h3 _ (padIn_length _ _ hs), hfc]
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 (hgl c)
  rw [hb]
  cases b <;> simp

end Dev.Hybrid
end NearOptOWF
end

section
/-!
# Lemma 3.5 (Canetti–Chen–Reyzin): the hybrid argument
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Hybrid
open Dev.Formula Dev.Compiler

/-! ## Machines and polynomials -/

lemma poly_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma runs_mono {M : OracleTM} {w : List (List Bool)} {out : List Bool} {t t' : ℕ}
    (h : t ≤ t') (hr : RunsWithin M w out t) : RunsWithin M w out t' := by
  have e : M.run ∅ t' (M.init (tupleEnc w)) = M.run ∅ t (M.init (tupleEnc w)) := by
    obtain ⟨d, rfl⟩ : ∃ d, t' = d + t := ⟨t' - t, by omega⟩
    unfold OracleTM.run
    rw [Function.iterate_add_apply]
    apply Function.iterate_fixed
    have : ((M.step ∅)^[t] (M.init (tupleEnc w))).state = M.qaccept ∨
        ((M.step ∅)^[t] (M.init (tupleEnc w))).state = M.qreject := hr.1
    have fix : ∀ c : M.Cfg, c.state = M.qaccept ∨ c.state = M.qreject → M.step ∅ c = c := by
      intro c hc
      unfold OracleTM.step
      exact if_pos hc
    exact fix _ this
  unfold RunsWithin OracleTM.HaltsWithin at *
  rw [e]
  exact hr

lemma runs_time {M : OracleTM} {w : List (List Bool)} {out : List Bool} {c E : ℕ}
    (hE : (QAdvFew.PoQOracle.tup w).length ≤ E)
    (hr : RunsWithin M w out (((tupleEnc w).length + 2) ^ c)) :
    RunsWithin M w out ((E + 2) ^ c) :=
  runs_mono (Nat.pow_le_pow_left (by have := tup_length_ge w; omega) _) hr

noncomputable def pR (c d : ℕ) (e : Polynomial ℕ) : Polynomial ℕ := (e + (e + 2) ^ c + 3) ^ d

lemma pR_eval (c d : ℕ) (e : Polynomial ℕ) (x : ℕ) :
    (pR c d e).eval x = (e.eval x + (e.eval x + 2) ^ c + 3) ^ d := by
  simp [pR]

/-- Outputs of a time-bounded machine are short. -/
lemma out_len (M : OracleTM) : ∃ d : ℕ, ∀ (w : List (List Bool)) (out : List Bool) (c E : ℕ),
    RunsWithin M w out (((tupleEnc w).length + 2) ^ c) →
    (QAdvFew.PoQOracle.tup w).length ≤ E → out.length ≤ (E + (E + 2) ^ c + 3) ^ d := by
  obtain ⟨d, hd⟩ := exists_circuit_of_oracleTM M
  refine ⟨d, fun w out c E hr hE => ?_⟩
  obtain ⟨C, h1, h2⟩ := hd (E + 1) ((E + 2) ^ c)
  have h := h2 w out (by omega) (runs_time hE hr)
  have hl : (unpadOut (C.eval (padIn (E + 1) (QAdvFew.PoQOracle.tup w)))).length ≤ C.outs.length := by
    unfold unpadOut
    rw [List.length_reverse, List.length_drop]
    refine le_trans (Nat.sub_le _ _) (le_trans (List.length_dropWhile_le _ _) ?_)
    simp [MCircuit.eval]
  rw [h] at hl
  have e : E + 1 + (E + 2) ^ c + 2 = E + (E + 2) ^ c + 3 := by omega
  rw [e] at h1
  unfold MCircuit.size at h1
  omega

/-! ## The points of `{0,1}ⁿ` in lexicographic order -/

def pts : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (pts n).map (false :: ·) ++ (pts n).map (true :: ·)

lemma pts_length (n : ℕ) : (pts n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pts, ih, pow_succ, Nat.mul_two]

lemma mem_pts (n : ℕ) : ∀ x : List Bool, x ∈ pts n ↔ x.length = n := by
  induction n with
  | zero => intro x; simp [pts]
  | succ n ih =>
    intro x
    simp only [pts, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> simp [(ih y).1 hy]
    · intro h
      cases x with
      | nil => simp at h
      | cons a x =>
        have hx := (ih x).2 (by simpa using h)
        cases a
        · exact Or.inl ⟨x, hx, rfl⟩
        · exact Or.inr ⟨x, hx, rfl⟩

lemma pts_sorted (n : ℕ) : (pts n).Pairwise (fun a b => ltb a b = true) := by
  induction n with
  | zero => simp [pts]
  | succ n ih =>
    rw [pts, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact ih.imp (fun h => by simpa [ltb] using h)
    · rw [List.pairwise_map]
      exact ih.imp (fun h => by simpa [ltb] using h)
    · intro a ha b hb
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hb
      simp [ltb]

lemma ltb_irrefl (a : List Bool) : ltb a a = false := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp [ltb, ih]

lemma ltb_asymm (a : List Bool) : ∀ b, ltb a b = true → ltb b a = false := by
  induction a with
  | nil => intro b h; simp [ltb] at h
  | cons x a ih =>
    intro b h
    cases b with
    | nil => simp [ltb] at h
    | cons y b =>
      cases x <;> cases y <;> simp [ltb] at h ⊢
      · exact ih b h
      · exact ih b h

def pt (n i : ℕ) : List Bool := (pts n).getD i []

lemma pt_eq (n i : ℕ) (h : i < 2 ^ n) : pt n i = (pts n)[i]'(by rw [pts_length]; exact h) := by
  unfold pt
  rw [List.getD_eq_getElem]

lemma pt_length (n i : ℕ) (h : i < 2 ^ n) : (pt n i).length = n := by
  rw [pt_eq n i h, ← mem_pts]
  exact List.getElem_mem _

lemma pt_surj (n : ℕ) (x : List Bool) (h : x.length = n) : ∃ j < 2 ^ n, x = pt n j := by
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 ((mem_pts n x).2 h)
  rw [pts_length] at hj
  exact ⟨j, hj, by rw [pt_eq n j hj, e]⟩

lemma pt_cmp (n i j : ℕ) (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    (pt n j = pt n i ↔ j = i) ∧ ltb (pt n j) (pt n i) = decide (j < i) := by
  have hs := List.pairwise_iff_getElem.1 (pts_sorted n)
  have lt : ∀ a b, a < 2 ^ n → b < 2 ^ n → a < b → ltb (pt n a) (pt n b) = true := by
    intro a b ha hb h
    rw [pt_eq n a ha, pt_eq n b hb]
    exact hs a b _ _ h
  rcases lt_trichotomy j i with h | h | h
  · have l := lt j i hj hi h
    refine ⟨⟨fun e => ?_, fun e => by omega⟩, by simp [l, h]⟩
    rw [e, ltb_irrefl] at l
    exact absurd l (by simp)
  · subst h
    simp [ltb_irrefl]
  · have l := lt i j hi hj h
    refine ⟨⟨fun e => ?_, fun e => by omega⟩, ?_⟩
    · rw [e, ltb_irrefl] at l
      exact absurd l (by simp)
    · rw [ltb_asymm _ _ l, decide_eq_false (by omega)]

/-! ## Averages -/

lemma ca_comm (a b : ℕ) (f : (Fin a → Bool) → (Fin b → Bool) → ℝ) :
    coinAvg a (fun x => coinAvg b (fun y => f x y))
      = coinAvg b (fun y => coinAvg a (fun x => f x y)) := by
  unfold coinAvg
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, div_div, div_div, mul_comm]

lemma ca_const (m : ℕ) (c : ℝ) : coinAvg m (fun _ => c) = c := by
  unfold coinAvg
  simp

lemma ca_le (m : ℕ) (f g : (Fin m → Bool) → ℝ) (ε : ℝ) (h : ∀ r, |f r - g r| ≤ ε) :
    |coinAvg m f - coinAvg m g| ≤ ε := by
  unfold coinAvg
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m),
    div_le_iff₀ (by positivity)]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (fun r _ => h r)) ?_
  simp [mul_comm]

lemma funEquiv_padTo {n : ℕ} (S : ℕ) (C : MCircuit n) (x : List Bool) (hx : x.length = n) :
    (padTo S C).eval x = C.eval x := by
  unfold MCircuit.eval
  apply List.map_congr_left
  intro i hi
  have h := C.outs_wf i hi
  rw [wires_eq, wires_eq]
  simp only [padTo]
  rw [runG_append, runG_getD_lt]
  rw [runG_length, hx]
  exact h

/-- One use of the security of `iO`. -/
lemma io_step (O : MIOScheme) (lam n S k : ℕ) (D : MCircuit k) (ε : ℝ)
    (h : ∀ (C₀ C₁ : MCircuit n), FunEquiv C₀ C₁ → C₀.size = C₁.size → C₀.size = S →
        |coinAvg (O.coins lam n C₀.size) (fun ρ => accepts D (O.obf lam n C₀ ρ).code) -
          coinAvg (O.coins lam n C₁.size) (fun ρ => accepts D (O.obf lam n C₁ ρ).code)| ≤ ε)
    (C C' : MCircuit n) (hfe : ∀ x : List Bool, x.length = n → C.eval x = C'.eval x)
    (hC : C.size ≤ S) (hC' : C'.size ≤ S) :
    |coinAvg (O.coins lam n S) (fun ρ => accepts D (obfPad O lam n S C ρ).code) -
      coinAvg (O.coins lam n S) (fun ρ => accepts D (obfPad O lam n S C' ρ).code)| ≤ ε := by
  have e : ∀ C : MCircuit n, C.size ≤ S →
      coinAvg (O.coins lam n S) (fun ρ => accepts D (obfPad O lam n S C ρ).code)
        = coinAvg (O.coins lam n (padTo S C).size)
          (fun ρ => accepts D (O.obf lam n (padTo S C) ρ).code) := by
    intro C hC
    have hs := padTo_size S C hC
    simp only [obfPad_eq O lam n S C _ hs]
    exact coinAvg_cast (O.coins lam n) (padTo S C).size S hs
      (fun ρ => accepts D (O.obf lam n (padTo S C) ρ).code)
  rw [e C hC, e C' hC']
  refine h (padTo S C) (padTo S C') (fun x hx => ?_)
    (by rw [padTo_size S C hC, padTo_size S C' hC']) (padTo_size S C hC)
  rw [funEquiv_padTo S C x hx, funEquiv_padTo S C' x hx]
  exact hfe x hx

lemma eps_le (lam : ℕ) (hl : 1 ≤ lam) (c δ : ℝ) (h : c ≤ δ) :
    (2 : ℝ) ^ (-(lam : ℝ) ^ δ) ≤ (2 : ℝ) ^ (-(lam : ℝ) ^ c) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply neg_le_neg
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hl) h

/-! ## Bounds for one puncturable PRF -/

/-- What the efficiency and correctness of a puncturable PRF give, uniformly. -/
lemma pprf_data (F : PPRF) (hF : F.IsSubexpPPRF) :
    ∃ codeP LP CP : Polynomial ℕ,
      (∀ (lam n m : ℕ) (k : Fin (F.keyLen lam n m) → Bool),
        (F.circ lam n m k).size ≤ codeP.eval (lam + n + m)) ∧
      (∀ (lam n m : ℕ) (k : Fin (F.keyLen lam n m) → Bool) (xs : List Bool), xs.length = n →
        (F.punc lam n m k xs).length ≤ LP.eval (lam + n + m)) ∧
      (∀ lam n m : ℕ, ∃ C : MCircuit (2 * (lam + n + m) + 2 * LP.eval (lam + n + m) + 9),
        C.base.gates.length + C.outs.length ≤ CP.eval (lam + n + m) ∧
        ∀ (k : Fin (F.keyLen lam n m) → Bool) (xs : List Bool), xs.length = n →
          ∃ rest : List Bool,
            C.eval (padIn (2 * (lam + n + m) + 2 * LP.eval (lam + n + m) + 9)
              (QAdvFew.PoQOracle.tup [unary lam, unary n, unary m, F.punc lam n m k xs]))
            = (F.pcirc lam n m (F.punc lam n m k xs)).code ++ rest) := by
  obtain ⟨⟨q, hq⟩, ⟨c1, M1, h1⟩, ⟨c2, M2, h2⟩, ⟨c3, M3, h3⟩, _, _, _⟩ := hF
  obtain ⟨d1, hd1⟩ := out_len M1
  obtain ⟨d2, hd2⟩ := out_len M2
  obtain ⟨d3, hd3⟩ := exists_circuit_of_oracleTM M3
  set codeP := pR c1 d1 (2 * Polynomial.X + 2 * q + 8) with hcodeP
  set LP := pR c2 d2 (4 * Polynomial.X + 2 * q + 10) with hLP
  set e3 : Polynomial ℕ := 2 * Polynomial.X + 2 * LP + 8 with he3
  set CP := pR c3 d3 e3 with hCP
  have hpunc : ∀ (lam n m : ℕ) (k : Fin (F.keyLen lam n m) → Bool) (xs : List Bool),
      xs.length = n → (F.punc lam n m k xs).length ≤ LP.eval (lam + n + m) := by
    intro lam n m k xs hxs
    have hr := h2 ⟨lam, n, m, (k, ⟨xs, hxs⟩)⟩
    dsimp only at hr
    rw [hLP, pR_eval]
    refine hd2 _ _ c2 _ hr ?_
    rw [tup_length]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary, bits,
      List.length_replicate, List.length_ofFn, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, hxs]
    have := hq lam n m
    omega
  refine ⟨codeP, LP, CP, ?_, hpunc, ?_⟩
  · intro lam n m k
    have hr := h1 ⟨lam, n, m, k⟩
    dsimp only at hr
    refine le_trans (size_le_code _) ?_
    rw [hcodeP, pR_eval]
    refine hd1 _ _ c1 _ hr ?_
    rw [tup_length]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary, bits,
      List.length_replicate, List.length_ofFn, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    have := hq lam n m
    omega
  · intro lam n m
    set s := lam + n + m with hs
    set N := 2 * s + 2 * LP.eval s + 9 with hN
    have heval : e3.eval s = 2 * s + 2 * LP.eval s + 8 := by
      rw [he3]; simp
    obtain ⟨C, hC1, hC2⟩ := hd3 N ((e3.eval s + 2) ^ c3)
    refine ⟨C, ?_, fun k xs hxs => ?_⟩
    · rw [hCP, pR_eval]
      have e : N + (e3.eval s + 2) ^ c3 + 2 = e3.eval s + (e3.eval s + 2) ^ c3 + 3 := by omega
      rw [e] at hC1
      exact hC1
    · have hr := h3 ⟨lam, n, m, (k, ⟨xs, hxs⟩)⟩
      dsimp only at hr
      have hl : (QAdvFew.PoQOracle.tup [unary lam, unary n, unary m, F.punc lam n m k xs]).length
          ≤ e3.eval s := by
        rw [heval, tup_length]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary,
          List.length_replicate]
        have := hpunc lam n m k xs hxs
        rw [← hs] at this
        omega
      have h := hC2 _ _ (by omega) (runs_time hl hr)
      have hne : unpadOut (C.eval (padIn N (QAdvFew.PoQOracle.tup
          [unary lam, unary n, unary m, F.punc lam n m k xs]))) ≠ [] := by
        rw [h]
        intro e
        have := two_le_code (F.pcirc lam n m (F.punc lam n m k xs))
        rw [e] at this
        simp at this
      obtain ⟨j, hj⟩ := of_unpadOut _ hne
      rw [h] at hj
      exact ⟨_, hj⟩

/-! ## The lemma -/

end Dev.Hybrid

end NearOptOWF
end

section
/-!
# Claim 4.6: the composed circuit `g ∘ h`
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Claim46
open Dev.Formula Dev.Compiler Dev.Hybrid

lemma mk_gates {n : ℕ} (gs : List Gate) (outs : List ℕ) (h : WF n gs) :
    (mkMCircuit n gs outs).base.gates = gs := by
  simp only [mkMCircuit]
  apply List.ext_getElem
  · simp
  intro i h1 h2
  simp only [List.getElem_mapIdx]
  exact if_pos (h i h2)

lemma mk_outs {n : ℕ} (gs : List Gate) (outs : List ℕ) (h : ∀ o ∈ outs, o < n + gs.length) :
    (mkMCircuit n gs outs).outs = outs := by
  simp only [mkMCircuit]
  rw [List.filter_eq_self]
  simpa using h

lemma runG_copies (l : List ℕ) : ∀ w : List Bool, (∀ o ∈ l, o < w.length) →
    runG (l.map (fun o => Gate.or o o)) w = w ++ l.map (fun o => w.getD o false) := by
  induction l with
  | nil => simp [runG]
  | cons a l ih =>
    intro w h
    have e : runG ((a :: l).map (fun o => Gate.or o o)) w
        = runG (l.map (fun o => Gate.or o o)) (w ++ [gval w (Gate.or a a)]) := rfl
    have eg : gval w (Gate.or a a) = w.getD a false := by simp [gval]
    rw [e, eg, ih _ (fun o ho => by
      have := h o (List.mem_cons_of_mem _ ho)
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega)]
    rw [List.append_assoc, List.map_cons, List.singleton_append]
    congr 2
    apply List.map_congr_left
    intro o ho
    exact List.getD_append _ _ _ _ (h o (List.mem_cons_of_mem _ ho))

lemma comp_facts {n N : ℕ} (g : MCircuit N) (h : MCircuit n) (hN : h.outs.length = N) :
    (∀ x : List Bool, x.length = n → (comp g h).eval x = g.eval (h.eval x)) ∧
    (comp g h).size ≤ h.base.gates.length + N + g.base.gates.length + g.outs.length := by
  set hg := h.base.gates with hhg
  set copies := h.outs.map (fun o => Gate.or o o) with hcop
  set off := n + hg.length with hoff
  set rel : ℕ → ℕ := fun w => if w < N then off + w else off + h.outs.length + (w - N) with hrel
  set sh := g.base.gates.map (gmap rel) with hsh
  have ecomp : comp g h = mkMCircuit n (hg ++ copies ++ sh) (g.outs.map rel) := by
    have e : sh = g.base.gates.map (fun gt => match gt with
        | .const b => Gate.const b
        | .not i => .not (rel i)
        | .and i j => .and (rel i) (rel j)
        | .or i j => .or (rel i) (rel j)) := by
      rw [hsh]
      apply List.map_congr_left
      intro gt _
      cases gt <;> rfl
    rw [e]
    rfl
  have hclen : copies.length = N := by simp [hcop, hN]
  have wf1 : WF n (hg ++ copies) := by
    refine WF_append h.base.wf (fun i hi j hj => ?_)
    simp only [hcop, List.getElem_map, Gate.refs, List.mem_cons, List.not_mem_nil, or_false,
      or_self] at hj
    simp only [hcop, List.length_map] at hi
    have := h.outs_wf _ (List.getElem_mem hi)
    rw [← hhg] at this
    omega
  set os := (List.range N).map (fun i => off + i) with hos
  have hosl : os.length = N := by simp [hos]
  have erel : rel = fun i => if i < N then os.getD i 0 else n + (hg.length + N) + (i - N) := by
    funext i
    simp only [hrel]
    split
    · rename_i hi
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp [hos]
    · rw [hN, hoff]
      omega
  have key : ∀ x : List Bool, x.length = n →
      (∀ i < N + g.base.gates.length, rel i < n + (hg.length + N) + g.base.gates.length) ∧
      WF (n + (hg.length + N)) sh ∧
      ∀ i < N + g.base.gates.length,
        (runG sh (runG (hg ++ copies) x)).getD (rel i) false
          = (runG g.base.gates (h.eval x)).getD i false := by
    intro x hx
    have hv : (runG (hg ++ copies) x).length = n + (hg.length + N) := by
      rw [runG_length, List.length_append, hclen, hx]
    have hu : os.map (fun o => (runG (hg ++ copies) x).getD o false) = h.eval x := by
      have hl : (runG hg x).length = off := by rw [runG_length, hx]
      have ec : runG (hg ++ copies) x = runG hg x ++ h.eval x := by
        rw [runG_append, hcop, runG_copies _ _ (fun o ho => by
          have := h.outs_wf o ho
          rw [← hhg] at this
          rw [hl]; omega)]
        unfold MCircuit.eval
        rw [wires_eq, ← hhg]
      have hel : (h.eval x).length = N := by simp [MCircuit.eval, hN]
      rw [ec, hos, List.map_map]
      refine Eq.trans ?_ (map_getD_range (h.eval x) N hel)
      apply List.map_congr_left
      intro i _
      exact getD_app_r _ _ _ i (by rw [hl])
    have r := relabel n (hg.length + N) N os hosl (fun o ho => by
      simp only [hos, List.mem_map, List.mem_range] at ho
      obtain ⟨i, hi, rfl⟩ := ho
      omega) (runG (hg ++ copies) x) (h.eval x) hv hu g.base.gates g.base.wf
    dsimp only at r
    have e2 : ∀ i, (if i < N then os.getD i 0 else n + (hg.length + N) + (i - N)) = rel i :=
      fun i => (congrFun erel i).symm
    simp only [e2] at r
    exact r
  have k0 := key (List.replicate n false) (by simp)
  have wfall : WF n (hg ++ copies ++ sh) := by
    refine WF_append wf1 ?_
    rw [List.length_append, hclen]
    exact k0.2.1
  have hlen : (hg ++ copies ++ sh).length = hg.length + N + g.base.gates.length := by
    simp only [List.length_append, hclen, hsh, List.length_map]
  have houts : ∀ o ∈ g.outs.map rel, o < n + (hg ++ copies ++ sh).length := by
    intro o ho
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
    have := k0.1 i (g.outs_wf i hi)
    rw [hlen]
    omega
  have eg := mk_gates (n := n) _ (g.outs.map rel) wfall
  have eo := mk_outs _ _ houts
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [ecomp]
    unfold MCircuit.eval
    rw [wires_eq, wires_eq, eg, eo, List.map_map]
    apply List.map_congr_left
    intro i hi
    rw [runG_append]
    have := (key x hx).2.2 i (g.outs_wf i hi)
    unfold MCircuit.eval at this
    rw [wires_eq] at this
    exact this
  · rw [ecomp]
    unfold MCircuit.size
    rw [eg, eo, hlen, List.length_map]

end Dev.Claim46
end NearOptOWF
end

section
/-!
# Claim 4.6: the `2^n` hybrid from `iO(F_k)` to `iO(G ∘ H_{k₂})`, for a fixed injective `H_{k₂}`
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Claim46
open Dev.Formula Dev.Compiler Dev.Hybrid

section Template
variable (n m Wa Wb N : ℕ) (e : List Bool → List Bool)

/-- The output of the hybrid circuit on `x ++ a ++ b ++ v ++ xs`, where the second punctured
circuit is evaluated at `e x`. -/
def pick' (x a b v xs : List Bool) : List Bool :=
  if x = xs then v else if ltb x xs = true then univ N m Wb (b ++ e x) else univ n m Wa (a ++ x)

lemma template_prog' (Be : ℕ) (he : Prog n e Be)
    (helen : ∀ y : List Bool, y.length = n → (e y).length = N) : ∃ f : List Bool → List Bool,
    Prog (n + Kc n m Wa Wb) f (tBound (n + m + Wa + Wb + N + 2) + Be) ∧
    (∀ y, (f y).length = m) ∧
    ∀ x a b v xs : List Bool, x.length = n → a.length = Wa → b.length = Wb → v.length = m →
      xs.length = n → f (x ++ (a ++ b ++ v ++ xs)) = pick' n m Wa Wb N e x a b v xs := by
  set L := n + Kc n m Wa Wb with hL
  have hLe : L = n + (Wa + Wb + m + n) := rfl
  -- the two universal circuits
  have inF := (Prog.proj L n Wa (by omega)).append (Prog.proj L 0 n (by omega))
  have evF := inF.comp (univ_prog n m Wa) (fun _ _ => by simp)
  have inH := (Prog.proj L 0 n (by omega)).comp he (fun _ _ => by simp)
  have inG := (Prog.proj L (n + Wa) Wb (by omega)).append inH
  have evG := inG.comp (univ_prog N m Wb) (fun _ _ => by
    rw [List.length_append, helen _ (by simp), List.length_map, List.length_range])
  have pv := Prog.proj L (n + Wa + Wb) m (by omega)
  have cmp := Prog.formulas L [eqF 0 (n + Wa + Wb + m) n, ltF 0 (n + Wa + Wb + m) n]
    (15 * n + 2) (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact eqF_below _ _ _ _ (by omega) (by omega)
      · exact ltF_below _ _ _ _ (by omega) (by omega)) (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · have := eqF_sz 0 (n + Wa + Wb + m) n; omega
      · exact ltF_sz _ _ _)
  have all := ((evF.append evG).append pv).append cmp
  have last := Prog.forms (m + m + m + 2) m 20 (fun j =>
      .disj (.conj (.var (m + m + m)) (.var (m + m + j)))
        (.conj (.neg (.var (m + m + m)))
          (.disj (.conj (.var (m + m + m + 1)) (.var (m + j)))
            (.conj (.neg (.var (m + m + m + 1))) (.var j)))))
    (fun j hj => by
      simp only [Fm.Below]
      omega) (fun j _ => by simp [Fm.sz])
  have tot := all.comp last (fun y _ => by simp [univ_length]; omega)
  refine ⟨_, tot.mono ?_, fun y => by simp, ?_⟩
  · set M := n + m + Wa + Wb + N + 2 with hM
    have h1 : uBound (n + m + Wa + 2) ≤ uBound M :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have h2 : uBound (N + m + Wb + 2) ≤ uBound M :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have h3 : M ≤ M ^ 2 := Nat.le_self_pow (by omega) _
    have h4 : n ≤ M := by omega
    have h5 : m ≤ M := by omega
    have h6 : 2 ≤ M := by omega
    simp only [tBound, List.length_cons, List.length_nil]
    omega
  · intro x a b v xs hx ha hb hv hxs
    set y := x ++ (a ++ b ++ v ++ xs) with hy
    have gx : ∀ t < n, y.getD (0 + t) false = x.getD t false := fun t ht => by
      rw [Nat.zero_add, hy, getD_app_l _ _ _ (by omega)]
    have ga : ∀ t < Wa, y.getD (n + t) false = a.getD t false := fun t ht => by
      rw [hy, getD_app_r _ _ _ t (by omega), List.append_assoc, List.append_assoc,
        getD_app_l _ _ _ (by omega)]
    have gb : ∀ t < Wb, y.getD (n + Wa + t) false = b.getD t false := fun t ht => by
      rw [hy, getD_app_r _ _ _ (Wa + t) (by omega), List.append_assoc, List.append_assoc,
        getD_app_r _ _ _ t (by omega), getD_app_l _ _ _ (by omega)]
    have gv : ∀ t < m, y.getD (n + Wa + Wb + t) false = v.getD t false := fun t ht => by
      rw [hy, getD_app_r _ _ _ (Wa + Wb + t) (by omega), List.append_assoc, List.append_assoc,
        getD_app_r _ _ _ (Wb + t) (by omega), getD_app_r _ _ _ t (by omega),
        getD_app_l _ _ _ (by omega)]
    have gxs : ∀ t < n, y.getD (n + Wa + Wb + m + t) false = xs.getD t false := fun t ht => by
      rw [hy, getD_app_r _ _ _ (Wa + Wb + m + t) (by omega),
        getD_app_r _ _ _ t (by simp; omega)]
    have eA := map_range_getD y n a Wa ha ga
    have eB := map_range_getD y (n + Wa) b Wb hb gb
    have eV := map_range_getD y (n + Wa + Wb) v m hv gv
    have eX := map_range_getD y 0 x n hx gx
    have eq1 : (eqF 0 (n + Wa + Wb + m) n).ev y = decide (x = xs) := by
      have := eqF_ev y x xs 0 (n + Wa + Wb + m) (by omega) (by rw [hx]; exact gx)
        (by rw [hxs]; exact gxs)
      rwa [hx] at this
    have lt1 : (ltF 0 (n + Wa + Wb + m) n).ev y = ltb x xs := by
      have := ltF_ev y x xs 0 (n + Wa + Wb + m) (by omega) (by rw [hx]; exact gx)
        (by rw [hxs]; exact gxs)
      rwa [hx] at this
    simp only [eA, eB, eV, eX, List.map_cons, List.map_nil, eq1, lt1]
    set fv := univ n m Wa (a ++ x) with hfv
    set gv' := univ N m Wb (b ++ e x) with hgv
    have lf : fv.length = m := univ_length _ _ _ _
    have lg : gv'.length = m := univ_length _ _ _ _
    set u := fv ++ gv' ++ v ++ [decide (x = xs), ltb x xs] with hu
    have u1 : ∀ j < m, u.getD j false = fv.getD j false := fun j hj => by
      rw [hu, List.append_assoc, List.append_assoc, getD_app_l _ _ _ (by omega)]
    have u2 : ∀ j < m, u.getD (m + j) false = gv'.getD j false := fun j hj => by
      rw [hu, List.append_assoc, List.append_assoc, getD_app_r _ _ _ j (by omega),
        getD_app_l _ _ _ (by omega)]
    have u3 : ∀ j < m, u.getD (m + m + j) false = v.getD j false := fun j hj => by
      rw [hu, List.append_assoc, List.append_assoc, getD_app_r _ _ _ (m + j) (by omega),
        getD_app_r _ _ _ j (by omega), getD_app_l _ _ _ (by omega)]
    have u4 : u.getD (m + m + m) false = decide (x = xs) := by
      rw [hu, getD_app_r _ _ _ 0 (by simp; omega)]
      rfl
    have u5 : u.getD (m + m + m + 1) false = ltb x xs := by
      rw [hu, getD_app_r _ _ _ 1 (by simp; omega)]
      rfl
    have lp : (pick' n m Wa Wb N e x a b v xs).length = m := by
      unfold pick'
      split
      · exact hv
      · split
        · exact univ_length _ _ _ _
        · exact univ_length _ _ _ _
    apply List.ext_getElem
    · simp [lp]
    intro j h1 h2
    have hj : j < m := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, Fm.ev, u1 j hj, u2 j hj, u3 j hj, u4, u5]
    have e : (pick' n m Wa Wb N e x a b v xs)[j] = (pick' n m Wa Wb N e x a b v xs).getD j false := by
      rw [List.getD_eq_getElem _ _ h2]
    rw [e]
    unfold pick'
    rw [← hfv, ← hgv]
    by_cases h : x = xs
    · simp [h]
    · by_cases h' : ltb x xs = true
      · simp [h, h']
      · simp [h, h']

end Template

/-! ## The hybrids -/

set_option maxHeartbeats 1000000 in
theorem inj_hybrid (O : MIOScheme) (hO : O.IsSubexpIO) (F G H : PPRF) (hF : F.IsSubexpPPRF)
    (hG : G.IsSubexpPPRF) (hH : H.IsSubexpPPRF) :
    ∃ c : ℝ, 0 < c ∧ ∃ S₀ : Polynomial ℕ, ∀ p : Polynomial ℕ, ∀ᶠ lam : ℕ in Filter.atTop,
      ∀ n m : ℕ, n ≤ p.eval lam → m ≤ p.eval lam →
      ∀ S : ℕ, S₀.eval (lam + n + m) ≤ S → S ≤ p.eval lam →
      ∀ (k : ℕ) (D : MCircuit k), D.size ≤ p.eval lam →
      ∀ k2 : Fin (H.keyLen lam n (10 * n)) → Bool,
        (∀ x x' : List Bool, x.length = n → x'.length = n →
          (H.circ lam n (10 * n) k2).eval x = (H.circ lam n (10 * n) k2).eval x' → x = x') →
        |coinAvg (F.keyLen lam n m) (fun key => coinAvg (O.coins lam n S) (fun ρ =>
            accepts D (obfPad O lam n S (F.circ lam n m key) ρ).code)) -
          coinAvg (G.keyLen lam (10 * n) m) (fun key => coinAvg (O.coins lam n S) (fun ρ =>
            accepts D (obfPad O lam n S
              (comp (G.circ lam (10 * n) m key) (H.circ lam n (10 * n) k2)) ρ).code))| ≤
          4 * 2 ^ n * (2 : ℝ) ^ (-(lam : ℝ) ^ c) := by
  obtain ⟨codeF, LF, CF, hFsize, hFpunc, hFC⟩ := pprf_data F hF
  obtain ⟨codeG0, LG0, CG0, hGsize0, hGpunc0, hGC⟩ := pprf_data G hG
  obtain ⟨codeH0, _, _, hHsize0, _, _⟩ := pprf_data H hH
  obtain ⟨_, _, _, _, hHm, _, _⟩ := hH
  set codeG := codeG0.comp (11 * Polynomial.X) with hcodeG
  set LG := LG0.comp (11 * Polynomial.X) with hLG
  set CG := CG0.comp (11 * Polynomial.X) with hCG
  set codeH := codeH0.comp (11 * Polynomial.X) with hcodeH
  have h11 : ∀ (P : Polynomial ℕ) (a s : ℕ), a ≤ 11 * s →
      P.eval a ≤ (P.comp (11 * Polynomial.X)).eval s := by
    intro P a s h
    rw [Polynomial.eval_comp]
    refine poly_mono _ ?_
    simpa using h
  obtain ⟨_, _, _, _, hFm, hFcorr, δF, hδF, hFsec⟩ := hF
  obtain ⟨_, _, _, _, hGm, hGcorr, δG, hδG, hGsec⟩ := hG
  obtain ⟨⟨qO, hqO⟩, ⟨cO, MO, hMO⟩, _, δO, hδO, hOsec⟩ := hO
  obtain ⟨dO, hdO⟩ := exists_circuit_of_oracleTM MO
  set c := min δF (min δG δO) with hc
  set Mp : Polynomial ℕ := 11 * Polynomial.X + CF + CG + 2 with hMp
  set S₀ : Polynomial ℕ := codeF + codeG + (CF + CG + 2 * Polynomial.X)
    + (2000 * Mp ^ 5 + 100 * Mp ^ 2) + 2 * codeH + 11 * Polynomial.X with hS₀
  set pLc : Polynomial ℕ := 20 * (Polynomial.X + 2) ^ 2 with hpLc
  set pNo : Polynomial ℕ := 2 * Polynomial.X + 2 * pLc + 2 * qO + 7 with hpNo
  set pCO : Polynomial ℕ := (pNo + (pNo + 2) ^ cO + 2) ^ dO with hpCO
  set side : Polynomial ℕ → Polynomial ℕ → Polynomial ℕ → Polynomial ℕ := fun L C C' =>
    2 * ((22 * Polynomial.X + 2 * L + 9) * (9 * (22 * Polynomial.X + 2 * L + 9) + 20)
        + Polynomial.X * ((L + 1) * (3 * L + 20) + 2))
      + C + (C' + Polynomial.X) * 2 + pCO + 11 with hside
  set pD : Polynomial ℕ := side LF CF CG + side LG CG CF with hpD
  refine ⟨c, lt_min hδF (lt_min hδG hδO), S₀, fun p => ?_⟩
  set p' : Polynomial ℕ := pD.comp (Polynomial.X + 3 * p) + 11 * p with hp'
  filter_upwards [hFsec p', hGsec p', hOsec p, Filter.eventually_ge_atTop 1] with lam hFs hGs hOs
    hlam n m hn hm S hS0 hSp k D hD k2 hinj
  set s := lam + n + m with hs
  set sG := lam + 10 * n + m with hsG0
  set hk := H.circ lam n (10 * n) k2 with hhk
  set e := hk.eval with he0
  have hkout : hk.outs.length = 10 * n := hHm lam n (10 * n) k2
  have hel : ∀ x, (e x).length = 10 * n := fun x => by simp [he0, MCircuit.eval, hkout]
  have hksize : hk.base.gates.length ≤ codeH.eval s := by
    have := hHsize0 lam n (10 * n) k2
    rw [← hhk] at this
    unfold MCircuit.size at this
    refine le_trans (le_trans (Nat.le_add_right _ _) this) ?_
    rw [hcodeH]
    exact h11 _ _ _ (by omega)
  set ε : ℝ := (2 : ℝ) ^ (-(lam : ℝ) ^ c) with hε
  have εF : (2 : ℝ) ^ (-(lam : ℝ) ^ δF) ≤ ε := eps_le lam hlam _ _ (min_le_left _ _)
  have εG : (2 : ℝ) ^ (-(lam : ℝ) ^ δG) ≤ ε :=
    eps_le lam hlam _ _ (le_trans (min_le_right _ _) (min_le_left _ _))
  have εO : (2 : ℝ) ^ (-(lam : ℝ) ^ δO) ≤ ε :=
    eps_le lam hlam _ _ (le_trans (min_le_right _ _) (min_le_right _ _))
  have hpp' : 10 * p.eval lam ≤ p'.eval lam ∧ p.eval lam ≤ p'.eval lam := by
    have e11 : (11 * p : Polynomial ℕ).eval lam = 11 * p.eval lam := by simp
    rw [hp', Polynomial.eval_add, e11]
    omega
  -- the compiled punctured-circuit machines
  have hFC' := hFC lam n m
  have hGC' := hGC lam (10 * n) m
  rw [← hs] at hFC'
  rw [← hsG0] at hGC'
  obtain ⟨NF, hNF⟩ : ∃ N, N = 2 * s + 2 * LF.eval s + 9 := ⟨_, rfl⟩
  obtain ⟨NG, hNG⟩ : ∃ N, N = 2 * sG + 2 * LG0.eval sG + 9 := ⟨_, rfl⟩
  rw [← hNF] at hFC'
  rw [← hNG] at hGC'
  obtain ⟨CPF, hCPF1, hCPF2⟩ := hFC'
  obtain ⟨CPG, hCPG1, hCPG2⟩ := hGC'
  set Wa := CPF.outs.length with hWa
  set Wb := CPG.outs.length with hWb
  have hWaC : Wa ≤ CF.eval s := by omega
  have hCGle : CG0.eval sG ≤ CG.eval s := by
    rw [hCG]; exact h11 _ _ _ (by omega)
  have hWbC : Wb ≤ CG.eval s := by omega
  -- the template
  obtain ⟨f, hf, _, hfs⟩ := template_prog' n m Wa Wb (10 * n) e _ (Prog.circuit hk)
    (fun x _ => hel x)
  have hfl : ∀ y, (f y).length = m := by assumption
  obtain ⟨P, os, hP, hPl, hos, hPf⟩ := hf
  set K := Kc n m Wa Wb with hK
  have hKe : K = Wa + Wb + m + n := rfl
  have hosl : os.length = m := by
    have := hPf (List.replicate (n + K) false) (by simp)
    have := congrArg List.length this
    simpa [hfl] using this
  set T : List Bool → MCircuit n := mkT n K P os hP hos with hT
  have hMpe : Mp.eval s = 11 * s + CF.eval s + CG.eval s + 2 := by rw [hMp]; simp
  have hS₀e : S₀.eval s = codeF.eval s + codeG.eval s + (CF.eval s + CG.eval s + 2 * s)
      + (2000 * Mp.eval s ^ 5 + 100 * Mp.eval s ^ 2) + 2 * codeH.eval s + 11 * s := by
    rw [hS₀]; simp
  have hTsize : ∀ c, (T c).size ≤ S := by
    intro c
    rw [hT, mkT_size, hosl]
    have h1 : tBound (n + m + Wa + Wb + 10 * n + 2) ≤ tBound (Mp.eval s) := by
      have : n + m + Wa + Wb + 10 * n + 2 ≤ Mp.eval s := by omega
      unfold tBound uBound
      gcongr
    have h2 : tBound (Mp.eval s) = 2000 * Mp.eval s ^ 5 + 100 * Mp.eval s ^ 2 := by
      unfold tBound uBound; ring
    omega
  have hTS : ∀ c, (padTo S (T c)).size = S := fun c => padTo_size S _ (hTsize c)
  have hTw : Wiring K (fun c => (padTo S (T c)).code) := by
    refine code_wiring K (fun c => padTo S (T c))
      (P ++ List.replicate (S - (K + P.length + os.length)) (Gate.const false)) os
      (fun c => ?_) (fun c => rfl)
    show (T c).base.gates ++ List.replicate (S - (T c).size) (Gate.const false) = _
    rw [hT, mkT_size]
    simp [mkT]
  set Lc := (padTo S (T [])).code.length with hLc
  have hLcc : ∀ c, (padTo S (T c)).code.length = Lc := by
    intro c
    have : (padTo S (T c)).base.gates.length = (padTo S (T [])).base.gates.length := by
      simp [padTo, hT, mkT, constGates, MCircuit.size]
    have e : (padTo S (T c)).outs.length = (padTo S (T [])).outs.length := rfl
    rw [hLc, code_length, code_length, this, e]
  have hLcb : Lc ≤ 20 * (n + S + 2) ^ 2 := by
    have := code_le (padTo S (T []))
    rwa [hTS] at this
  -- the compiled obfuscator
  set No := 2 * (lam + Lc + O.coins lam n S) + 7 with hNo
  obtain ⟨CO, hCO1, hCO2⟩ := hdO No ((No + 2) ^ cO)
  have hrun : ∀ (C : MCircuit n) (ρ : Fin (O.coins lam n C.size) → Bool), C.size = S →
      C.code.length = Lc →
      RunsWithin MO [unary lam, C.code, bits ρ] (O.obf lam n C ρ).code ((No + 2) ^ cO) := by
    intro C ρ h1 h2
    have hr := hMO ⟨lam, n, C, ρ⟩
    dsimp only at hr
    refine runs_time ?_ hr
    rw [tup_length]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary, bits,
      List.length_replicate, List.length_ofFn, h1, h2]
    omega
  have hback := fun ρ => back_prog O MO lam n S K T hTw hTS Lc hLcc No _ CO hCO2 hrun
    (by omega) k D ρ
  -- the size of the compiled obfuscator
  set t := s + S with ht
  have hLcp : Lc ≤ pLc.eval t := by
    have : pLc.eval t = 20 * (t + 2) ^ 2 := by rw [hpLc]; simp
    rw [this]
    exact le_trans hLcb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hcoins : O.coins lam n S ≤ qO.eval t := le_trans (hqO lam n S) (poly_mono _ (by omega))
  have hCOb : CO.base.gates.length ≤ pCO.eval t := by
    have e1 : pNo.eval t = 2 * t + 2 * pLc.eval t + 2 * qO.eval t + 7 := by rw [hpNo]; simp
    have e2 : pCO.eval t = (pNo.eval t + (pNo.eval t + 2) ^ cO + 2) ^ dO := by rw [hpCO]; simp
    have h1 : No ≤ pNo.eval t := by omega
    refine le_trans (le_trans (Nat.le_add_right _ _) hCO1) ?_
    rw [e2]
    gcongr
  -- the pieces of the hybrid circuits
  set PP := QAdvFew.PoQOracle.tup [unary lam, unary n, unary m] with hPP
  set PPG := QAdvFew.PoQOracle.tup [unary lam, unary (10 * n), unary m] with hPPG
  have hPPGl : PPG.length = 2 * sG + 6 := by
    rw [hPPG, tup_length]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary,
      List.length_replicate]
    omega
  have hPPl : PP.length = 2 * s + 6 := by
    rw [hPP, tup_length]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary,
      List.length_replicate]
    omega
  set aF : (Fin (F.keyLen lam n m) → Bool) → List Bool → List Bool := fun kk xs =>
    CPF.eval (padIn NF (PP ++ QAdvFew.PoQOracle.tup [F.punc lam n m kk xs])) with haF
  set bG : (Fin (G.keyLen lam (10 * n) m) → Bool) → List Bool → List Bool := fun kk xs =>
    CPG.eval (padIn NG (PPG ++ QAdvFew.PoQOracle.tup [G.punc lam (10 * n) m kk xs])) with hbG
  have haFl : ∀ kk xs, (aF kk xs).length = Wa := fun kk xs => by simp [haF, MCircuit.eval, hWa]
  have hbGl : ∀ kk xs, (bG kk xs).length = Wb := fun kk xs => by simp [hbG, MCircuit.eval, hWb]
  have hFl : ∀ kk (x : List Bool), ((F.circ lam n m kk).eval x).length = m := fun kk x => by
    simp [MCircuit.eval, hFm lam n m kk]
  have hGl : ∀ kk (x : List Bool), ((G.circ lam (10 * n) m kk).eval x).length = m := fun kk x => by
    simp [MCircuit.eval, hGm lam (10 * n) m kk]
  set cons := fun (kk : Fin (F.keyLen lam n m) → Bool) (kk' : Fin (G.keyLen lam (10 * n) m) → Bool)
    (xs w : List Bool) => aF kk xs ++ bG kk' (e xs) ++ w ++ xs with hcons
  have hconsl : ∀ kk kk' (xs w : List Bool), xs.length = n → w.length = m →
      (cons kk kk' xs w).length = K := by
    intro kk kk' xs w hxs hw
    simp only [hcons, List.length_append, haFl, hbGl, hxs, hw, hKe]
  have hTeval : ∀ kk kk' (xs w x : List Bool), xs.length = n → w.length = m → x.length = n →
      (T (cons kk kk' xs w)).eval x =
        if x = xs then w else if ltb x xs = true then (G.circ lam (10 * n) m kk').eval (e x)
          else (F.circ lam n m kk).eval x := by
    intro kk kk' xs w x hxs hw hx
    have hl := hconsl kk kk' xs w hxs hw
    rw [hT, mkT_eval _ x hl, hPf (x ++ cons kk kk' xs w) (by rw [List.length_append, hx, hl])]
    rw [hcons]
    dsimp only
    rw [hfs x _ _ _ _ hx (haFl _ _) (hbGl _ _) hw hxs]
    unfold pick'
    by_cases h : x = xs
    · rw [if_pos h, if_pos h]
    rw [if_neg h, if_neg h]
    have uF' : univ n m Wa (aF kk xs ++ x) = (F.circ lam n m kk).eval x := by
      obtain ⟨rest, hrest⟩ := hCPF2 kk xs hxs
      have e : aF kk xs = (F.pcirc lam n m (F.punc lam n m kk xs)).code ++ rest := by
        rw [← hrest, haF]
        dsimp only
        rw [hPP, ← tup_append]
        rfl
      have hc := hFcorr lam n m kk xs x hxs hx h
      have houts : (F.pcirc lam n m (F.punc lam n m kk xs)).outs.length = m := by
        have := congrArg List.length hc
        rw [hFl] at this
        simpa [MCircuit.eval] using this
      rw [e, univ_spec Wa _ rest (by rw [← e]; exact haFl _ _) houts x hx, hc]
    have uG' : univ (10 * n) m Wb (bG kk' (e xs) ++ e x) = (G.circ lam (10 * n) m kk').eval (e x) := by
      have hz : (e xs).length = 10 * n := hel xs
      have hne : e x ≠ e xs := fun he => h (hinj x xs hx hxs he)
      obtain ⟨rest, hrest⟩ := hCPG2 kk' (e xs) hz
      have ee : bG kk' (e xs)
          = (G.pcirc lam (10 * n) m (G.punc lam (10 * n) m kk' (e xs))).code ++ rest := by
        rw [← hrest, hbG]
        dsimp only
        rw [hPPG, ← tup_append]
        rfl
      have hc := hGcorr lam (10 * n) m kk' (e xs) (e x) hz (hel x) hne
      have houts : (G.pcirc lam (10 * n) m (G.punc lam (10 * n) m kk' (e xs))).outs.length = m := by
        have := congrArg List.length hc
        rw [hGl] at this
        simpa [MCircuit.eval] using this
      rw [ee, univ_spec Wb _ rest (by rw [← ee]; exact hbGl _ _) houts (e x) (hel x), hc]
    rw [uF', uG']
  -- the quantities
  set Φ := fun (kk : Fin (F.keyLen lam n m) → Bool) (kk' : Fin (G.keyLen lam (10 * n) m) → Bool)
    (xs w : List Bool) (ρ : Fin (O.coins lam n S) → Bool) =>
    accepts D (obfPad O lam n S (T (cons kk kk' xs w)) ρ).code with hΦ
  -- iO
  have hio : ∀ (C C' : MCircuit n), (∀ x : List Bool, x.length = n → C.eval x = C'.eval x) →
      C.size ≤ S → C'.size ≤ S →
      |coinAvg (O.coins lam n S) (fun ρ => accepts D (obfPad O lam n S C ρ).code) -
        coinAvg (O.coins lam n S) (fun ρ => accepts D (obfPad O lam n S C' ρ).code)| ≤ ε := by
    intro C C' h1 h2 h3
    refine le_trans (io_step O lam n S k D _ (fun C₀ C₁ h4 h5 h6 => ?_) C C' h1 h2 h3) εO
    exact hOs n C₀ C₁ h4 h5 hn (by omega) k D hD
  have hsF : codeF.eval s ≤ S := by omega
  have hsG : codeG.eval s ≤ S := by omega
  have hFS : ∀ kk, (F.circ lam n m kk).size ≤ S := fun kk => le_trans (hFsize lam n m kk) hsF
  have hGS : ∀ kk, (comp (G.circ lam (10 * n) m kk) hk).size ≤ S := by
    intro kk
    refine le_trans (comp_facts _ hk hkout).2 ?_
    have h1 : (G.circ lam (10 * n) m kk).size ≤ codeG.eval s := by
      refine le_trans (hGsize0 lam (10 * n) m kk) ?_
      rw [hcodeG]; exact h11 _ _ _ (by omega)
    unfold MCircuit.size at h1
    omega
  -- the distinguishers
  have htp : t ≤ lam + 3 * p.eval lam := by omega
  have hsize : pD.eval t + D.size ≤ p'.eval lam := by
    have : pD.eval t ≤ pD.eval (lam + 3 * p.eval lam) := poly_mono _ htp
    have e : p'.eval lam = pD.eval (lam + 3 * p.eval lam) + 11 * p.eval lam := by
      rw [hp']
      simp [Polynomial.eval_comp]
    omega
  have hside_le : ∀ (L C C' : Polynomial ℕ) (Lv Wv Wv' g : ℕ), Lv ≤ L.eval s → Wv ≤ C.eval s →
      Wv' ≤ C'.eval s → g ≤ Wv →
      ∀ s' : ℕ, s' ≤ 11 * s →
      2 * ((2 * s' + 2 * Lv + 9) * (9 * (2 * s' + 2 * Lv + 9) + 20)
          + m * ((Lv + 1) * (3 * Lv + 20) + 2)) + g + (Wv' + n) * 2
        + (CO.base.gates.length + D.base.gates.length + 10) + 1
        ≤ (side L C C').eval t + D.size := by
    intro L C C' Lv Wv Wv' g hLv hW hW' hg s' hs'
    have hst : s ≤ t := by omega
    have hL : Lv ≤ L.eval t := le_trans hLv (poly_mono _ hst)
    have hW1 : g ≤ C.eval t := le_trans hg (le_trans hW (poly_mono _ hst))
    have hW2 : Wv' ≤ C'.eval t := le_trans hW' (poly_mono _ hst)
    have hmt : m ≤ t := by omega
    have hnt : n ≤ t := by omega
    have e : (side L C C').eval t =
        2 * ((22 * t + 2 * L.eval t + 9) * (9 * (22 * t + 2 * L.eval t + 9) + 20)
          + t * ((L.eval t + 1) * (3 * L.eval t + 20) + 2))
        + C.eval t + (C'.eval t + t) * 2 + pCO.eval t + 11 := by rw [hside]; simp
    have h22 : 2 * s' ≤ 22 * t := by omega
    have main : 2 * ((2 * s' + 2 * Lv + 9) * (9 * (2 * s' + 2 * Lv + 9) + 20)
          + m * ((Lv + 1) * (3 * Lv + 20) + 2))
        ≤ 2 * ((22 * t + 2 * L.eval t + 9) * (9 * (22 * t + 2 * L.eval t + 9) + 20)
          + t * ((L.eval t + 1) * (3 * L.eval t + 20) + 2)) := by gcongr
    have hDg : D.base.gates.length ≤ D.size := Nat.le_add_right _ _
    rw [e]
    omega
  have hLFp : ∀ kk xs, xs.length = n → (F.punc lam n m kk xs).length ≤ LF.eval s :=
    fun kk xs h => hFpunc lam n m kk xs h
  have hLGp : ∀ kk (z : List Bool), z.length = 10 * n →
      (G.punc lam (10 * n) m kk z).length ≤ LG0.eval sG := fun kk z h =>
    hGpunc0 lam (10 * n) m kk z h
  have hLGle : LG0.eval sG ≤ LG.eval s := by
    rw [hLG]; exact h11 _ _ _ (by omega)
  have hdistF : ∀ (xs : List Bool), xs.length = n → ∀ kk' (ρ : Fin (O.coins lam n S) → Bool),
      ∃ (N : ℕ) (D' : MCircuit N), D'.size ≤ p'.eval lam ∧
        ∀ kk (w : List Bool), w.length = m →
          accepts D' (QAdvFew.PoQOracle.tup [F.punc lam n m kk xs, w]) = Φ kk kk' xs w ρ := by
    intro xs hxs kk' ρ
    obtain ⟨gf, hgf, hgfl, hgfs⟩ := consts_prog (LF.eval s) m NF PP (by omega) CPF []
      (bG kk' (e xs)) xs
    obtain ⟨gb, hgb, hgbl, hgbs⟩ := hback ρ
    obtain ⟨D', hD1, hD2⟩ := dist_circuit hgf hgb (fun y hy => by
      rw [hgfl y hy, hbGl, hxs, hKe, List.length_nil]; omega) hgbl
    refine ⟨_, D', ?_, fun kk w hw => ?_⟩
    · refine le_trans hD1 (le_trans ?_ hsize)
      have h1 : CPF.base.gates.length ≤ CF.eval s := by omega
      have h2 := hside_le LF CF CG _ (CF.eval s) Wb CPF.base.gates.length le_rfl le_rfl hWbC h1 s
        (by omega)
      have h3 : (side LF CF CG).eval t ≤ pD.eval t := by
        rw [hpD]
        rw [Polynomial.eval_add (p := side LF CF CG) (q := side LG CG CF)]
        omega
      rw [← hNF] at h2
      simp only [List.length_nil, hbGl, hxs, Nat.zero_add]
      omega
    · have hkp := hLFp kk xs hxs
      have hl := hconsl kk kk' xs w hxs hw
      refine (hD2 _ (front_len _ (LF.eval s) m _ w hkp hw rfl) (cons kk kk' xs w) hl ?_ _ ?_).symm
      · rw [hgfs _ _ hkp hw]
        simp [hcons, haF]
      · exact hgbs _ hl
  have hdistG : ∀ (xs : List Bool), xs.length = n → ∀ kk (ρ : Fin (O.coins lam n S) → Bool),
      ∃ (N : ℕ) (D' : MCircuit N), D'.size ≤ p'.eval lam ∧
        ∀ kk' (w : List Bool), w.length = m →
          accepts D' (QAdvFew.PoQOracle.tup [G.punc lam (10 * n) m kk' (e xs), w])
            = Φ kk kk' xs w ρ := by
    intro xs hxs kk ρ
    obtain ⟨gf, hgf, hgfl, hgfs⟩ := consts_prog (LG0.eval sG) m NG PPG (by omega) CPG (aF kk xs)
      [] xs
    obtain ⟨gb, hgb, hgbl, hgbs⟩ := hback ρ
    obtain ⟨D', hD1, hD2⟩ := dist_circuit hgf hgb (fun y hy => by
      rw [hgfl y hy, haFl, hxs, hKe, List.length_nil]; omega) hgbl
    refine ⟨_, D', ?_, fun kk' w hw => ?_⟩
    · refine le_trans hD1 (le_trans ?_ hsize)
      have h1 : CPG.base.gates.length ≤ CG.eval s := by omega
      have h2 := hside_le LG CG CF _ (CG.eval s) Wa CPG.base.gates.length hLGle le_rfl hWaC h1
        sG (by omega)
      have h3 : (side LG CG CF).eval t ≤ pD.eval t := by
        rw [hpD]
        rw [Polynomial.eval_add (p := side LF CF CG) (q := side LG CG CF)]
        omega
      rw [← hNG] at h2
      simp only [List.length_nil, haFl, hxs, Nat.add_zero]
      omega
    · have hkp := hLGp kk' (e xs) (hel xs)
      have hl := hconsl kk kk' xs w hxs hw
      refine (hD2 _ (front_len _ (LG0.eval sG) m _ w hkp hw rfl) (cons kk kk' xs w) hl ?_ _ ?_).symm
      · rw [hgfs _ _ hkp hw]
        simp [hcons, hbG]
      · exact hgbs _ hl
  -- the hybrids
  set α : ℕ → ℝ := fun i => coinAvg (F.keyLen lam n m) (fun kk =>
    coinAvg (G.keyLen lam (10 * n) m) (fun kk' => coinAvg (O.coins lam n S) (fun ρ =>
      Φ kk kk' (pt n i) ((F.circ lam n m kk).eval (pt n i)) ρ))) with hα
  set β : ℕ → ℝ := fun i => coinAvg (F.keyLen lam n m) (fun kk =>
    coinAvg (G.keyLen lam (10 * n) m) (fun kk' => coinAvg (O.coins lam n S) (fun ρ =>
      coinAvg m (fun u => Φ kk kk' (pt n i) (bits u) ρ)))) with hβ
  set γ : ℕ → ℝ := fun i => coinAvg (F.keyLen lam n m) (fun kk =>
    coinAvg (G.keyLen lam (10 * n) m) (fun kk' => coinAvg (O.coins lam n S) (fun ρ =>
      Φ kk kk' (pt n i) ((G.circ lam (10 * n) m kk').eval (e (pt n i))) ρ))) with hγ
  set AF := coinAvg (F.keyLen lam n m) (fun key => coinAvg (O.coins lam n S) (fun ρ =>
    accepts D (obfPad O lam n S (F.circ lam n m key) ρ).code)) with hAF
  set AG := coinAvg (G.keyLen lam (10 * n) m) (fun key => coinAvg (O.coins lam n S) (fun ρ =>
    accepts D (obfPad O lam n S (comp (G.circ lam (10 * n) m key) hk) ρ).code)) with hAG
  have hab : ∀ i < 2 ^ n, |α i - β i| ≤ ε := by
    intro i hi
    set xs := pt n i with hxs'
    have hxs : xs.length = n := pt_length n i hi
    have eα : α i = coinAvg (G.keyLen lam (10 * n) m) (fun kk' => coinAvg (O.coins lam n S) (fun ρ =>
        coinAvg (F.keyLen lam n m) (fun kk =>
          Φ kk kk' xs ((F.circ lam n m kk).eval xs) ρ))) := by
      rw [hα]
      dsimp only
      rw [ca_comm]
      congr 1; funext kk'
      rw [ca_comm]
    have eβ : β i = coinAvg (G.keyLen lam (10 * n) m) (fun kk' => coinAvg (O.coins lam n S) (fun ρ =>
        coinAvg (F.keyLen lam n m) (fun kk => coinAvg m (fun u => Φ kk kk' xs (bits u) ρ)))) := by
      rw [hβ]
      dsimp only
      rw [ca_comm]
      congr 1; funext kk'
      rw [ca_comm]
    rw [eα, eβ]
    refine ca_le _ _ _ _ (fun kk' => ca_le _ _ _ _ (fun ρ => ?_))
    obtain ⟨N, D', hD1, hD2⟩ := hdistF xs hxs kk' ρ
    have h := hFs n m (le_trans hn hpp'.2) (le_trans hm hpp'.2) xs hxs N D' hD1
    have e1 : ∀ kk, accepts D' (QAdvFew.PoQOracle.tup
        [F.punc lam n m kk xs, (F.circ lam n m kk).eval xs])
        = Φ kk kk' xs ((F.circ lam n m kk).eval xs) ρ := fun kk => hD2 kk _ (hFl _ _)
    have e2 : ∀ kk (u : Fin m → Bool), accepts D' (QAdvFew.PoQOracle.tup
        [F.punc lam n m kk xs, bits u]) = Φ kk kk' xs (bits u) ρ :=
      fun kk u => hD2 kk _ (by simp [bits])
    simp only [e1, e2] at h
    exact le_trans h εF
  have hbc : ∀ i < 2 ^ n, |β i - γ i| ≤ ε := by
    intro i hi
    set xs := pt n i with hxs'
    have hxs : xs.length = n := pt_length n i hi
    have eβ : β i = coinAvg (F.keyLen lam n m) (fun kk => coinAvg (O.coins lam n S) (fun ρ =>
        coinAvg (G.keyLen lam (10 * n) m) (fun kk' => coinAvg m (fun u => Φ kk kk' xs (bits u) ρ)))) := by
      rw [hβ]
      dsimp only
      congr 1; funext kk
      rw [ca_comm]
    have eγ : γ i = coinAvg (F.keyLen lam n m) (fun kk => coinAvg (O.coins lam n S) (fun ρ =>
        coinAvg (G.keyLen lam (10 * n) m) (fun kk' =>
          Φ kk kk' xs ((G.circ lam (10 * n) m kk').eval (e xs)) ρ))) := by
      rw [hγ]
      dsimp only
      congr 1; funext kk
      rw [ca_comm]
    rw [eβ, eγ]
    refine ca_le _ _ _ _ (fun kk => ca_le _ _ _ _ (fun ρ => ?_))
    obtain ⟨N, D', hD1, hD2⟩ := hdistG xs hxs kk ρ
    have h := hGs (10 * n) m (le_trans (Nat.mul_le_mul_left _ hn) hpp'.1) (le_trans hm hpp'.2)
      (e xs) (hel xs) N D' hD1
    have e1 : ∀ kk', accepts D' (QAdvFew.PoQOracle.tup
        [G.punc lam (10 * n) m kk' (e xs), (G.circ lam (10 * n) m kk').eval (e xs)])
        = Φ kk kk' xs ((G.circ lam (10 * n) m kk').eval (e xs)) ρ := fun kk' => hD2 kk' _ (hGl _ _)
    have e2 : ∀ kk' (u : Fin m → Bool), accepts D' (QAdvFew.PoQOracle.tup
        [G.punc lam (10 * n) m kk' (e xs), bits u]) = Φ kk kk' xs (bits u) ρ :=
      fun kk' u => hD2 kk' _ (by simp [bits])
    simp only [e1, e2] at h
    rw [abs_sub_comm]
    exact le_trans h εG
  have h0 : 0 < 2 ^ n := Nat.pow_pos (by omega)
  -- first endpoint
  have hstart : |AF - α 0| ≤ ε := by
    rw [hAF, hα]
    dsimp only
    refine ca_le _ _ _ _ (fun kk => ?_)
    have : coinAvg (O.coins lam n S) (fun ρ =>
          accepts D (obfPad O lam n S (F.circ lam n m kk) ρ).code)
        = coinAvg (G.keyLen lam (10 * n) m) (fun _ => coinAvg (O.coins lam n S) (fun ρ =>
          accepts D (obfPad O lam n S (F.circ lam n m kk) ρ).code)) := (ca_const _ _).symm
    rw [this]
    refine ca_le _ _ _ _ (fun kk' => ?_)
    have hx0 := pt_length n 0 h0
    refine hio _ _ (fun x hx => ?_) (hFS kk) (hTsize _)
    rw [hTeval kk kk' _ _ x hx0 (hFl _ _) hx]
    obtain ⟨j, hj, rfl⟩ := pt_surj n x hx
    have hc := pt_cmp n 0 j h0 hj
    split
    · rename_i h; rw [h]
    · rw [if_neg (by rw [hc.2]; simp)]
  -- middle steps
  have hmid : ∀ i, i + 1 < 2 ^ n → |γ i - α (i + 1)| ≤ ε := by
    intro i hi1
    have hi : i < 2 ^ n := by omega
    rw [hγ, hα]
    dsimp only
    refine ca_le _ _ _ _ (fun kk => ca_le _ _ _ _ (fun kk' => ?_))
    refine hio _ _ (fun x hx => ?_) (hTsize _) (hTsize _)
    rw [hTeval kk kk' _ _ x (pt_length n i hi) (hGl _ _) hx,
      hTeval kk kk' _ _ x (pt_length n _ hi1) (hFl _ _) hx]
    obtain ⟨j, hj, rfl⟩ := pt_surj n x hx
    have c1 := pt_cmp n i j hi hj
    have c2 := pt_cmp n (i + 1) j hi1 hj
    simp only [c1.1, c2.1, c1.2, c2.2, decide_eq_true_eq]
    rcases lt_trichotomy j i with h | h | h
    · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_pos (by omega)]
    · subst h
      rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
    · by_cases h' : j = i + 1
      · subst h'
        rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
      · rw [if_neg (by omega), if_neg (by omega), if_neg h', if_neg (by omega)]
  -- last endpoint
  have hend : |γ (2 ^ n - 1) - AG| ≤ ε := by
    have hl : 2 ^ n - 1 < 2 ^ n := by omega
    have eG : AG = coinAvg (F.keyLen lam n m) (fun _ => AG) := (ca_const _ _).symm
    rw [eG, hγ]
    dsimp only
    refine ca_le _ _ _ _ (fun kk => ?_)
    rw [hAG]
    refine ca_le _ _ _ _ (fun kk' => ?_)
    refine hio _ _ (fun x hx => ?_) (hTsize _) (hGS kk')
    rw [(comp_facts _ hk hkout).1 x hx, ← he0]
    rw [hTeval kk kk' _ _ x (pt_length n _ hl) (hGl _ _) hx]
    obtain ⟨j, hj, rfl⟩ := pt_surj n x hx
    have c1 := pt_cmp n (2 ^ n - 1) j hl hj
    split
    · rename_i h; rw [h]
    · rename_i h
      rw [c1.1] at h
      rw [if_pos (by rw [c1.2, decide_eq_true_eq]; omega)]
  -- chaining
  have hchain : ∀ i, i < 2 ^ n → |AF - γ i| ≤ (i + 1 : ℕ) * (3 * ε) := by
    intro i
    induction i with
    | zero =>
      intro _
      have t1 := abs_sub_le AF (α 0) (γ 0)
      have t2 := abs_sub_le (α 0) (β 0) (γ 0)
      have := hab 0 h0
      have := hbc 0 h0
      push_cast
      linarith
    | succ i ih =>
      intro hi
      have t0 := abs_sub_le AF (γ i) (γ (i + 1))
      have t1 := abs_sub_le (γ i) (α (i + 1)) (γ (i + 1))
      have t2 := abs_sub_le (α (i + 1)) (β (i + 1)) (γ (i + 1))
      have := ih (by omega)
      have := hmid i hi
      have := hab (i + 1) hi
      have := hbc (i + 1) hi
      push_cast at *
      linarith
  have hfin := hchain (2 ^ n - 1) (by omega)
  have e : 2 ^ n - 1 + 1 = 2 ^ n := by omega
  rw [e] at hfin
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have t := abs_sub_le AF (γ (2 ^ n - 1)) AG
  push_cast at hfin ⊢
  have := mul_le_mul_of_nonneg_right h1 hε0
  nlinarith

end Dev.Claim46
end NearOptOWF
end

section
/-!
# Claim 4.6: `{iO(F)}` and `{iO(G ∘ H)}` are indistinguishable
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Claim46
open Dev.Formula Dev.Compiler Dev.Hybrid

/-! ## Averages -/

lemma ca_split (a b : ℕ) (f : (Fin (a + b) → Bool) → ℝ) :
    coinAvg (a + b) f = coinAvg a (fun x => coinAvg b (fun y => f (Fin.append x y))) := by
  have e : ∑ r : Fin (a + b) → Bool, f r
      = ∑ x : Fin a → Bool, ∑ y : Fin b → Bool, f (Fin.append x y) := by
    rw [← Fintype.sum_prod_type']
    exact (Equiv.sum_comp (Fin.appendEquiv a b) f).symm
  unfold coinAvg
  rw [e, ← Finset.sum_div, div_div, pow_add, mul_comm ((2 : ℝ) ^ b)]

lemma ca_mono (m : ℕ) (f g : (Fin m → Bool) → ℝ) (h : ∀ r, f r ≤ g r) :
    coinAvg m f ≤ coinAvg m g := by
  unfold coinAvg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun r _ => h r)) (by positivity)

lemma ca_nonneg (m : ℕ) (f : (Fin m → Bool) → ℝ) (h : ∀ r, 0 ≤ f r) : 0 ≤ coinAvg m f := by
  unfold coinAvg
  exact div_nonneg (Finset.sum_nonneg (fun r _ => h r)) (by positivity)

lemma ca_le_one (m : ℕ) (f : (Fin m → Bool) → ℝ) (h : ∀ r, f r ≤ 1) : coinAvg m f ≤ 1 :=
  le_trans (ca_mono m f (fun _ => 1) h) (le_of_eq (ca_const m 1))

lemma ca_add (m : ℕ) (f g : (Fin m → Bool) → ℝ) :
    coinAvg m (fun r => f r + g r) = coinAvg m f + coinAvg m g := by
  unfold coinAvg
  rw [Finset.sum_add_distrib, add_div]

lemma ca_sum {α : Type*} (s : Finset α) (m : ℕ) (f : α → (Fin m → Bool) → ℝ) :
    coinAvg m (fun r => ∑ a ∈ s, f a r) = ∑ a ∈ s, coinAvg m (f a) := by
  unfold coinAvg
  rw [Finset.sum_comm, Finset.sum_div]

lemma ca_abs (m : ℕ) (f g : (Fin m → Bool) → ℝ) :
    |coinAvg m f - coinAvg m g| ≤ coinAvg m (fun r => |f r - g r|) := by
  unfold coinAvg
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

lemma accepts_01 {k : ℕ} (D : MCircuit k) (s : List Bool) : 0 ≤ accepts D s ∧ accepts D s ≤ 1 := by
  unfold accepts
  split <;> norm_num

/-- A fixed string of length `m` is hit by a uniform one with probability `2^{-m}`. -/
lemma ca_point (m : ℕ) (s : List Bool) (hs : s.length = m) :
    coinAvg m (fun u => if s = bits u then 1 else 0) = 1 / 2 ^ m := by
  subst hs
  have e : ∀ u : Fin s.length → Bool, (s = bits u) ↔ s.get = u := by
    intro u
    unfold bits
    constructor
    · intro h
      have : List.ofFn s.get = List.ofFn u := by rw [List.ofFn_get]; exact h
      exact List.ofFn_injective this
    · rintro rfl
      exact (List.ofFn_get s).symm
  unfold coinAvg
  simp only [e]
  rw [Finset.sum_ite_eq]
  simp

/-! ## `H_k` is injective except with small probability -/

def Inj (H : PPRF) (lam n : ℕ) (k : Fin (H.keyLen lam n (10 * n)) → Bool) : Prop :=
  ∀ x x' : List Bool, x.length = n → x'.length = n →
    (H.circ lam n (10 * n) k).eval x = (H.circ lam n (10 * n) k).eval x' → x = x'

open Classical in
lemma collision (H : PPRF) (hH : H.IsSubexpPPRF) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : Polynomial ℕ, ∀ᶠ lam : ℕ in Filter.atTop, ∀ n : ℕ, n ≤ p.eval lam →
      coinAvg (H.keyLen lam n (10 * n)) (fun k => if Inj H lam n k then 0 else 1) ≤
        2 ^ n * 2 ^ n * (1 / 2 ^ (10 * n) + (2 : ℝ) ^ (-(lam : ℝ) ^ δ)) := by
  obtain ⟨_, LP, CP, _, hpunc, hC⟩ := pprf_data H hH
  obtain ⟨_, _, _, _, hm, hcorr, δ, hδ, hsec⟩ := hH
  set pD : Polynomial ℕ :=
    2 * ((22 * Polynomial.X + 2 * LP + 9) * (9 * (22 * Polynomial.X + 2 * LP + 9) + 20)
        + 10 * Polynomial.X * ((LP + 1) * (3 * LP + 20) + 2))
      + CP + 2 * Polynomial.X + 1000 * (11 * Polynomial.X + CP + 2) ^ 5
      + 100 * Polynomial.X + 10 with hpD
  refine ⟨δ, hδ, fun p => ?_⟩
  set p' : Polynomial ℕ := pD.comp (Polynomial.X + 11 * p) + 11 * p with hp'
  filter_upwards [hsec p'] with lam hs n hn
  set s := lam + n + 10 * n with hs0
  have hp'e : p'.eval lam = pD.eval (lam + 11 * p.eval lam) + 11 * p.eval lam := by
    rw [hp']
    simp [Polynomial.eval_comp]
  have hn' : n ≤ p'.eval lam := by omega
  have h10n : 10 * n ≤ p'.eval lam := by omega
  have key : ∀ x x' : List Bool, x.length = n → x'.length = n → x ≠ x' →
      coinAvg (H.keyLen lam n (10 * n)) (fun k =>
        if (H.circ lam n (10 * n) k).eval x' = (H.circ lam n (10 * n) k).eval x then 1 else 0) ≤
        1 / 2 ^ (10 * n) + (2 : ℝ) ^ (-(lam : ℝ) ^ δ) := by
    intro x x' hx hx' hne
    have hC' := hC lam n (10 * n)
    rw [← hs0] at hC'
    obtain ⟨Np, hNp⟩ : ∃ N, N = 2 * s + 2 * LP.eval s + 9 := ⟨_, rfl⟩
    rw [← hNp] at hC'
    obtain ⟨CPH, hCPH1, hCPH2⟩ := hC'
    set Wc := CPH.outs.length with hWc
    have hWcle : Wc ≤ CP.eval s := by omega
    set PP := QAdvFew.PoQOracle.tup [unary lam, unary n, unary (10 * n)] with hPP
    have hPPl : PP.length = 2 * s + 6 := by
      rw [hPP, tup_length]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary,
        List.length_replicate]
      omega
    obtain ⟨f, hf, hfl, hfs⟩ := consts_prog (LP.eval s) (10 * n) Np PP (by omega) CPH [] [] x'
    set K := Wc + 10 * n + n with hK
    -- the comparison
    have inA := (Prog.proj K 0 Wc (by omega)).append (Prog.proj K (Wc + 10 * n) n (by omega))
    have ev := inA.comp (univ_prog n (10 * n) Wc) (fun _ _ => by simp)
    have pw := Prog.proj K Wc (10 * n) (by omega)
    have both := ev.append pw
    have cmp := Prog.formulas (10 * n + 10 * n) [eqF 0 (10 * n) (10 * n)] (10 * n * 10 + 1) (by
        intro f hf
        simp only [List.mem_singleton] at hf
        subst hf
        exact eqF_below _ _ _ _ (by omega) (by omega)) (by
        intro f hf
        simp only [List.mem_singleton] at hf
        subst hf
        exact eqF_sz _ _ _)
    have g := both.comp cmp (fun _ _ => by simp [univ_length])
    obtain ⟨D', hD1, hD2⟩ := dist_circuit hf g (fun y hy => by
      rw [hfl y hy, hK, hx']
      simp only [List.length_nil]
      omega) (fun _ => rfl)
    have hD : D'.size ≤ p'.eval lam := by
      refine le_trans hD1 ?_
      set t := lam + 11 * p.eval lam with ht
      have hst : s ≤ t := by omega
      have hnt : n ≤ t := by omega
      have hL : LP.eval s ≤ LP.eval t := poly_mono _ hst
      have hW : Wc ≤ CP.eval t := le_trans hWcle (poly_mono _ hst)
      have hg : CPH.base.gates.length ≤ CP.eval t := by
        have : CPH.base.gates.length ≤ CP.eval s := by omega
        exact le_trans this (poly_mono _ hst)
      have e : pD.eval t = 2 * ((22 * t + 2 * LP.eval t + 9) * (9 * (22 * t + 2 * LP.eval t + 9) + 20)
            + 10 * t * ((LP.eval t + 1) * (3 * LP.eval t + 20) + 2))
          + CP.eval t + 2 * t + 1000 * (11 * t + CP.eval t + 2) ^ 5 + 100 * t + 10 := by
        rw [hpD]; simp
      have h1 : Np * (9 * Np + 20) ≤
          (22 * t + 2 * LP.eval t + 9) * (9 * (22 * t + 2 * LP.eval t + 9) + 20) := by
        have : Np ≤ 22 * t + 2 * LP.eval t + 9 := by omega
        gcongr
      have h2 : 10 * n * ((LP.eval s + 1) * (3 * LP.eval s + 20) + 2) ≤
          10 * t * ((LP.eval t + 1) * (3 * LP.eval t + 20) + 2) := by gcongr
      have h3 : uBound (n + 10 * n + Wc + 2) ≤ 1000 * (11 * t + CP.eval t + 2) ^ 5 := by
        unfold uBound
        have : n + 10 * n + Wc + 2 ≤ 11 * t + CP.eval t + 2 := by omega
        gcongr
      simp only [List.length_nil, List.length_cons]
      rw [hp'e]
      omega
    have hsecx := hs n (10 * n) hn' h10n x hx _ D' hD
    have hacc : ∀ (k : Fin (H.keyLen lam n (10 * n)) → Bool) (w : List Bool), w.length = 10 * n →
        accepts D' (QAdvFew.PoQOracle.tup [H.punc lam n (10 * n) k x, w])
          = if (H.circ lam n (10 * n) k).eval x' = w then 1 else 0 := by
      intro k w hw
      have hkp : (H.punc lam n (10 * n) k x).length ≤ LP.eval s := hpunc lam n (10 * n) k x hx
      set a := CPH.eval (padIn Np (PP ++ QAdvFew.PoQOracle.tup [H.punc lam n (10 * n) k x]))
        with ha
      have hal : a.length = Wc := by simp [ha, MCircuit.eval, hWc]
      have hout : ∀ z, ((H.circ lam n (10 * n) k).eval z).length = 10 * n := fun z => by
        simp [MCircuit.eval, hm lam n (10 * n) k]
      have hu : univ n (10 * n) Wc (a ++ x') = (H.circ lam n (10 * n) k).eval x' := by
        obtain ⟨rest, hrest⟩ := hCPH2 k x hx
        have e : a = (H.pcirc lam n (10 * n) (H.punc lam n (10 * n) k x)).code ++ rest := by
          rw [← hrest, ha, hPP, ← tup_append]
          rfl
        have hc := hcorr lam n (10 * n) k x x' hx hx' (Ne.symm hne)
        have houts : (H.pcirc lam n (10 * n) (H.punc lam n (10 * n) k x)).outs.length = 10 * n := by
          have := congrArg List.length hc
          rw [hout] at this
          simpa [MCircuit.eval] using this
        rw [e, univ_spec Wc _ rest (by rw [← e]; exact hal) houts x' hx', hc]
      have hfv := hfs (H.punc lam n (10 * n) k x) w hkp hw
      simp only [List.nil_append, List.append_nil, ← ha] at hfv
      set c := a ++ w ++ x' with hc
      have hcl : c.length = K := by
        rw [hc, hK, List.length_append, List.length_append, hal, hw, hx']
      have eA : (List.range Wc).map (fun i => c.getD (0 + i) false) = a :=
        map_range_getD _ 0 _ Wc hal (fun t ht => by
          rw [Nat.zero_add, hc, List.append_assoc, getD_app_l _ _ _ (by omega)])
      have eW : (List.range (10 * n)).map (fun i => c.getD (Wc + i) false) = w :=
        map_range_getD _ Wc w (10 * n) hw (fun t ht => by
          rw [hc, List.append_assoc, getD_app_r _ _ _ t (by omega), getD_app_l _ _ _ (by omega)])
      have eX : (List.range n).map (fun i => c.getD (Wc + 10 * n + i) false) = x' :=
        map_range_getD _ (Wc + 10 * n) x' n hx' (fun t ht => by
          rw [hc, getD_app_r _ _ _ t (by simp [hal, hw])])
      refine (hD2 _ (front_len _ (LP.eval s) (10 * n) _ w hkp hw rfl) c hcl hfv _ ?_).symm
      simp only [eA, eW, eX, hu, List.map_cons, List.map_nil]
      set v := (H.circ lam n (10 * n) k).eval x' with hv
      have hvl : v.length = 10 * n := hout x'
      have heq : (eqF 0 (10 * n) (10 * n)).ev (v ++ w) = decide (v = w) := by
        have := eqF_ev (v ++ w) v w 0 (10 * n) (by omega) (fun t ht => by
          rw [Nat.zero_add, getD_app_l _ _ _ ht]) (fun t _ => getD_app_r _ _ _ _ (by rw [hvl]))
        rwa [hvl] at this
      rw [heq]
      simp
    have e1 : ∀ k, accepts D' (QAdvFew.PoQOracle.tup
        [H.punc lam n (10 * n) k x, (H.circ lam n (10 * n) k).eval x])
        = if (H.circ lam n (10 * n) k).eval x' = (H.circ lam n (10 * n) k).eval x then 1 else 0 :=
      fun k => hacc k _ (by simp [MCircuit.eval, hm lam n (10 * n) k])
    have e2 : ∀ k, coinAvg (10 * n) (fun u => accepts D' (QAdvFew.PoQOracle.tup
        [H.punc lam n (10 * n) k x, bits u])) = 1 / 2 ^ (10 * n) := by
      intro k
      have : ∀ u : Fin (10 * n) → Bool, accepts D' (QAdvFew.PoQOracle.tup
          [H.punc lam n (10 * n) k x, bits u])
          = if (H.circ lam n (10 * n) k).eval x' = bits u then 1 else 0 :=
        fun u => hacc k _ (by simp [bits])
      simp only [this]
      exact ca_point _ _ (by simp [MCircuit.eval, hm lam n (10 * n) k])
    simp only [e1, e2, ca_const] at hsecx
    have := (abs_le.1 hsecx).2
    linarith
  -- union bound
  set X := (pts n).toFinset with hX
  have hXc : X.card ≤ 2 ^ n := le_trans (List.toFinset_card_le _) (le_of_eq (pts_length n))
  have hmem : ∀ x : List Bool, x ∈ X ↔ x.length = n := fun x => by
    rw [hX, List.mem_toFinset, mem_pts]
  set E : List Bool → List Bool → (Fin (H.keyLen lam n (10 * n)) → Bool) → ℝ := fun x x' k =>
    if x ≠ x' ∧ (H.circ lam n (10 * n) k).eval x' = (H.circ lam n (10 * n) k).eval x then 1 else 0
    with hE
  have hE0 : ∀ x x' k, 0 ≤ E x x' k := fun x x' k => by
    simp only [hE]; split <;> norm_num
  have hun : ∀ k, (if Inj H lam n k then (0 : ℝ) else 1) ≤ ∑ x ∈ X, ∑ x' ∈ X, E x x' k := by
    intro k
    split
    · exact Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun x' _ => hE0 _ _ _))
    · rename_i h
      unfold Inj at h
      simp only [not_forall] at h
      obtain ⟨x, x', hx, hx', he, hne⟩ := h
      have h1 : E x x' k = 1 := by
        simp only [hE]
        exact if_pos ⟨hne, he.symm⟩
      rw [← h1]
      refine le_trans ?_ (Finset.single_le_sum
        (fun x _ => Finset.sum_nonneg (fun x' _ => hE0 x x' k)) ((hmem x).2 hx))
      exact Finset.single_le_sum (fun x' _ => hE0 x x' k) ((hmem x').2 hx')
  set B : ℝ := 1 / 2 ^ (10 * n) + (2 : ℝ) ^ (-(lam : ℝ) ^ δ) with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hpair : ∀ x ∈ X, ∀ x' ∈ X, coinAvg (H.keyLen lam n (10 * n)) (E x x') ≤ B := by
    intro x hx x' hx'
    by_cases h : x = x'
    · have : E x x' = fun _ => 0 := by
        funext k
        simp [hE, h]
      rw [this, ca_const]
      exact hB0
    · have : E x x' = fun k => if (H.circ lam n (10 * n) k).eval x'
          = (H.circ lam n (10 * n) k).eval x then 1 else 0 := by
        funext k
        simp [hE, h]
      rw [this]
      exact key x x' ((hmem x).1 hx) ((hmem x').1 hx') h
  refine le_trans (ca_mono _ _ _ hun) ?_
  rw [ca_sum]
  simp only [ca_sum]
  refine le_trans (Finset.sum_le_card_nsmul X _ (X.card • B) (fun x hx =>
    Finset.sum_le_card_nsmul X _ B (fun x' hx' => hpair x hx x' hx'))) ?_
  rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
  have : (X.card : ℝ) ≤ 2 ^ n := by exact_mod_cast hXc
  exact mul_le_mul_of_nonneg_right (mul_le_mul this this (by positivity) (by positivity)) hB0

/-! ## The claim -/

lemma exponent_bound (lam n k₀ : ℕ) (c δ : ℝ) (hc : 0 < c) (hcδ : c ≤ δ / 2) (hk : 4 ≤ (k₀ : ℝ) * δ)
    (hn : 2 ≤ n) (hlam : n ^ k₀ ≤ lam) :
    (n : ℝ) + (lam : ℝ) ^ c ≤ (lam : ℝ) ^ δ := by
  have hδ : 0 < δ := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : ((n : ℝ) ^ k₀) ≤ lam := by exact_mod_cast hlam
  have hl1 : (1 : ℝ) ≤ lam := le_trans (one_le_pow₀ hn1) hl
  set u := (lam : ℝ) ^ (δ / 2) with hu
  have huu : (lam : ℝ) ^ δ = u * u := by
    rw [hu, ← Real.rpow_add (by linarith)]
    congr 1; ring
  have hcu : (lam : ℝ) ^ c ≤ u := Real.rpow_le_rpow_of_exponent_le hl1 hcδ
  have hnu : (n : ℝ) ^ 2 ≤ u := by
    have h1 : ((n : ℝ) ^ k₀) ^ (δ / 2) ≤ u := Real.rpow_le_rpow (by positivity) hl (by linarith)
    refine le_trans ?_ h1
    rw [← Real.rpow_natCast (n : ℝ) k₀, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (n : ℝ) 2]
    refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
    push_cast
    linarith
  have hu1 : (n : ℝ) + 1 ≤ u := by nlinarith
  have hu0 : (1 : ℝ) ≤ u := by linarith
  rw [huu]
  nlinarith

open Classical in
theorem claim (O : MIOScheme) (hO : O.IsSubexpIO) (F G H : PPRF) (hF : F.IsSubexpPPRF)
    (hG : G.IsSubexpPPRF) (hH : H.IsSubexpPPRF) :
    ∃ c : ℝ, 0 < c ∧ ∃ (k₀ : ℕ) (q S₀ : Polynomial ℕ), ∀ lam S m : ℕ → ℕ,
      (∃ r : Polynomial ℕ, ∀ n, lam n ≤ r.eval n ∧ S n ≤ r.eval n ∧ m n ≤ r.eval n) →
      (∀ n, n ^ k₀ ≤ lam n) → (∀ n, S₀.eval (lam n + n + m n) ≤ S n) →
      ∀ p : Polynomial ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ (k : ℕ) (D : MCircuit k), D.size ≤ p.eval n →
        |coinAvg ((famH O F lam S m).coins n)
            (fun ρ => accepts D ((famH O F lam S m).samp n ρ).code) -
          coinAvg ((famHprime O G H lam S m).coins n)
            (fun ρ => accepts D ((famHprime O G H lam S m).samp n ρ).code)| ≤
          2 ^ n * (2 : ℝ) ^ (-((lam n : ℕ) : ℝ) ^ c) * ((q.eval n : ℕ) : ℝ) +
            (2 : ℝ) ^ (-(8 * n : ℝ)) := by
  obtain ⟨ch, hch, S₀, hyb⟩ := inj_hybrid O hO F G H hF hG hH
  obtain ⟨δ, hδ, hcol⟩ := collision H hH
  set c := min ch (δ / 2) with hc
  have hc0 : 0 < c := lt_min hch (by linarith)
  set k₀ := ⌈4 / δ⌉₊ + 1 with hk₀
  have hk4 : 4 ≤ (k₀ : ℝ) * δ := by
    have h1 : 4 / δ ≤ (k₀ : ℝ) := by
      refine le_trans (Nat.le_ceil _) ?_
      rw [hk₀]; push_cast; linarith
    rwa [div_le_iff₀ hδ] at h1
  refine ⟨c, hc0, k₀, 5, S₀, fun lam S m hr hlam hS p => ?_⟩
  obtain ⟨r, hr⟩ := hr
  set p0 : Polynomial ℕ := r + p + Polynomial.X with hp0
  have hnlam : ∀ n, n ≤ lam n := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · omega
    · exact le_trans (Nat.le_self_pow (by omega) n) (hlam n)
  have htend : Filter.Tendsto lam Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hnlam Filter.tendsto_id
  filter_upwards [htend.eventually (hyb p0), htend.eventually (hcol p0),
    Filter.eventually_ge_atTop 2] with n hh hcl hn k D hD
  have hp0e : ∀ x, p0.eval x = r.eval x + p.eval x + x := fun x => by
    rw [hp0]; simp
  have hln := hnlam n
  have hrm : r.eval n ≤ r.eval (lam n) := poly_mono _ hln
  have hpm : p.eval n ≤ p.eval (lam n) := poly_mono _ hln
  have hnp : n ≤ p0.eval (lam n) := by rw [hp0e]; omega
  have hmp : m n ≤ p0.eval (lam n) := by
    rw [hp0e]; have := (hr n).2.2; omega
  have hSp : S n ≤ p0.eval (lam n) := by
    rw [hp0e]; have := (hr n).2.1; omega
  have hDp : D.size ≤ p0.eval (lam n) := by rw [hp0e]; omega
  set AF := coinAvg (F.keyLen (lam n) n (m n)) (fun key => coinAvg (O.coins (lam n) n (S n))
    (fun ρ => accepts D (obfPad O (lam n) n (S n) (F.circ (lam n) n (m n) key) ρ).code)) with hAF
  set A : (Fin (H.keyLen (lam n) n (10 * n)) → Bool) → ℝ := fun k2 =>
    coinAvg (G.keyLen (lam n) (10 * n) (m n)) (fun key => coinAvg (O.coins (lam n) n (S n))
      (fun ρ => accepts D (obfPad O (lam n) n (S n)
        (comp (G.circ (lam n) (10 * n) (m n) key) (H.circ (lam n) n (10 * n) k2)) ρ).code))
    with hA
  have e1 : coinAvg ((famH O F lam S m).coins n)
      (fun ρ => accepts D ((famH O F lam S m).samp n ρ).code) = AF := by
    refine (ca_split (F.keyLen (lam n) n (m n)) (O.coins (lam n) n (S n)) _).trans ?_
    rw [hAF]
    simp only [famH, Fin.append_left, Fin.append_right]
  have e2 : coinAvg ((famHprime O G H lam S m).coins n)
      (fun ρ => accepts D ((famHprime O G H lam S m).samp n ρ).code)
      = coinAvg (H.keyLen (lam n) n (10 * n)) A := by
    refine (ca_split (G.keyLen (lam n) (10 * n) (m n) + H.keyLen (lam n) n (10 * n))
      (O.coins (lam n) n (S n)) _).trans ?_
    rw [ca_split]
    simp only [famHprime, Fin.append_left, Fin.append_right]
    rw [ca_comm]
  rw [e1, e2]
  set B : ℝ := 4 * 2 ^ n * (2 : ℝ) ^ (-((lam n : ℕ) : ℝ) ^ ch) with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hAF01 : 0 ≤ AF ∧ AF ≤ 1 :=
    ⟨ca_nonneg _ _ (fun _ => ca_nonneg _ _ (fun _ => (accepts_01 _ _).1)),
      ca_le_one _ _ (fun _ => ca_le_one _ _ (fun _ => (accepts_01 _ _).2))⟩
  have hA01 : ∀ k2, 0 ≤ A k2 ∧ A k2 ≤ 1 := fun k2 =>
    ⟨ca_nonneg _ _ (fun _ => ca_nonneg _ _ (fun _ => (accepts_01 _ _).1)),
      ca_le_one _ _ (fun _ => ca_le_one _ _ (fun _ => (accepts_01 _ _).2))⟩
  have hpt : ∀ k2, |AF - A k2| ≤ B + (if Inj H (lam n) n k2 then 0 else 1) := by
    intro k2
    by_cases h : Inj H (lam n) n k2
    · rw [if_pos h, add_zero]
      exact hh n (m n) hnp hmp (S n) (hS n) hSp k D hDp k2 h
    · rw [if_neg h]
      have : |AF - A k2| ≤ 1 := by
        have := hA01 k2
        rw [abs_le]
        constructor <;> linarith [hAF01.1, hAF01.2]
      linarith
  have main : |AF - coinAvg (H.keyLen (lam n) n (10 * n)) A| ≤
      B + coinAvg (H.keyLen (lam n) n (10 * n))
        (fun k2 => if Inj H (lam n) n k2 then 0 else 1) := by
    have e : AF = coinAvg (H.keyLen (lam n) n (10 * n)) (fun _ => AF) := (ca_const _ _).symm
    conv_lhs => rw [e]
    refine le_trans (ca_abs _ _ _) (le_trans (ca_mono _ _ _ hpt) (le_of_eq ?_))
    rw [ca_add, ca_const]
  refine le_trans main (le_trans (add_le_add le_rfl (hcl n hnp)) ?_)
  have hl1 : 1 ≤ lam n := by omega
  set ε : ℝ := (2 : ℝ) ^ (-((lam n : ℕ) : ℝ) ^ c) with hε
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have h1 : (2 : ℝ) ^ (-((lam n : ℕ) : ℝ) ^ ch) ≤ ε := eps_le _ hl1 _ _ (min_le_left _ _)
  have h2 : (2 : ℝ) ^ n * (2 : ℝ) ^ (-((lam n : ℕ) : ℝ) ^ δ) ≤ ε := by
    have h := exponent_bound (lam n) n k₀ c δ hc0 (min_le_right _ _) hk4 hn (hlam n)
    rw [hε, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h3 : (2 : ℝ) ^ n * 2 ^ n * (1 / 2 ^ (10 * n)) ≤ (2 : ℝ) ^ (-(8 * n : ℝ)) := by
    have e : (2 : ℝ) ^ (-(8 * n : ℝ)) = 1 / 2 ^ (8 * n) := by
      rw [Real.rpow_neg (by norm_num), one_div, ← Real.rpow_natCast (2 : ℝ) (8 * n)]
      push_cast
      rfl
    have e' : (2 : ℝ) ^ (10 * n) = 2 ^ n * 2 ^ n * 2 ^ (8 * n) := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    rw [e, e']
    apply le_of_eq
    field_simp
  have hq : ((5 : Polynomial ℕ).eval n : ℕ) = 5 := by simp
  rw [hq, hB]
  have h4 : (2 : ℝ) ^ n * 2 ^ n * (2 : ℝ) ^ (-((lam n : ℕ) : ℝ) ^ δ) ≤ 2 ^ n * ε := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h5 : (4 : ℝ) * 2 ^ n * (2 : ℝ) ^ (-((lam n : ℕ) : ℝ) ^ ch) ≤ 4 * 2 ^ n * ε :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [mul_add]
  push_cast
  linarith

end Dev.Claim46

theorem chk_claim_4_6 (O : MIOScheme) (hO : O.IsSubexpIO) (F G H : PPRF) (hF : F.IsSubexpPPRF)
    (hG : G.IsSubexpPPRF) (hH : H.IsSubexpPPRF) :
    ∃ c : ℝ, 0 < c ∧ ∃ (k₀ : ℕ) (q S₀ : Polynomial ℕ), ∀ lam S m : ℕ → ℕ,
      (∃ r : Polynomial ℕ, ∀ n, lam n ≤ r.eval n ∧ S n ≤ r.eval n ∧ m n ≤ r.eval n) →
      (∀ n, n ^ k₀ ≤ lam n) → (∀ n, S₀.eval (lam n + n + m n) ≤ S n) →
      ∀ p : Polynomial ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ (k : ℕ) (D : MCircuit k), D.size ≤ p.eval n →
        |coinAvg ((famH O F lam S m).coins n)
            (fun ρ => accepts D ((famH O F lam S m).samp n ρ).code) -
          coinAvg ((famHprime O G H lam S m).coins n)
            (fun ρ => accepts D ((famHprime O G H lam S m).samp n ρ).code)| ≤
          2 ^ n * (2 : ℝ) ^ (-((lam n : ℕ) : ℝ) ^ c) * ((q.eval n : ℕ) : ℝ) + (2 : ℝ) ^ (-(8 * n : ℝ)) :=
  Dev.Claim46.claim O hO F G H hF hG hH

end NearOptOWF
end

theorem solution : type_of% @NearOptOWF.chk_claim_4_6 := @NearOptOWF.chk_claim_4_6
