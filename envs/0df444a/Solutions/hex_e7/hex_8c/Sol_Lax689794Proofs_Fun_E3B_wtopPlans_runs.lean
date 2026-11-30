-- Prove2me | solution 1 for Lax689794Proofs.Fun.E3B.wtopPlans_runs
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T16:11:41.295265+00:00
-- url     : https://prove2.me/submissions/7d89eb8f-f32f-4d89-b26c-c104a98f7da9

import Definitions.hex_a5.hex_fb.Def_BodlaenderKloks_CharacteristicOperations
import Definitions.hex_73.hex_3c.Def_BodlaenderKloks_CharacteristicTables
import Definitions.hex_cb.hex_e4.Def_BodlaenderKloks_FunctionalMachine
import Definitions.hex_22.hex_2a.Def_BodlaenderKloks_TreeDecompositionPrograms
import Definitions.hex_a6.hex_e1.Def_EdgeSublinearMWIS_Main_NativeSchemeInterfaces
import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM
import Definitions.hex_50.hex_d6.Def_Lax228581_Treewidth
import Definitions.hex_a4.hex_34.Def_Lax689794_GraphWords
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

-- Lax689794Proofs.Chars.Norm
section SourceModule12

/-!
# The normal form `norm`: basic API and idempotence (work package C1)

* `keep S k` — the kid `k` of a run labelled `S` is *not* junk (a leaf run whose label lies in `S` is junk);
* `normF S y F` — `normNode` as a function of the *filtered* kids (`normNode_eq` is `rfl`);
* `Nf` — the syntactic normal forms; `norm_nf : Nf (norm q)`, `nf_norm : Nf q → norm q = q`, hence `norm_idem`;
* `verts_norm : verts (norm q) = verts q`, `S_norm : (norm q).S = q.S`;
* sorting API (`sortKids` is a stable merge sort on keys).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

/-! ## `keep`, `normF` -/

theorem normL_eq_map (ks : List CT) : normL ks = ks.map norm := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [normL, ih]

theorem verts_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    verts (node S y ks) = S ∪ vertsL ks := rfl

theorem mem_vertsL {v : ℕ} {ks : List CT} : v ∈ vertsL ks ↔ ∃ k ∈ ks, v ∈ verts k := by
  induction ks with
  | nil => simp [vertsL]
  | cons k ks ih => simp [vertsL, ih]

/-! ## the sorting -/

/-! ## normal forms and idempotence -/

/-! ## `norm` keeps the vertices and the root label -/

end CT

end Lax689794Proofs.Chars

end SourceModule12

-- Lax689794Proofs.Chars.CountRuns
section SourceModule23

/-!
# Counting characteristics (1): a well-formed characteristic has at most `(2b+2)²` runs

`CT.Wf.count_le : t.count ≤ runBound B.card` (`PLAN.md §d`).  The proof is by a potential argument on the run tree:

* `leaves t` is the number of leaf runs.  A non-root leaf run owns a vertex (`Good`: its label is not inside its
  parent's), the kids of a run own disjoint sets of vertices (`Conn`): `leaves t ≤ |verts t \ t.S|` for a
  non-leaf run `t` (`leaves_le_of_kids_ne_nil`);
* `φ t = |verts t| + |verts t \ t.S|` never increases when going to a kid, and **strictly decreases** when
  going to the only kid of a run (`Good`: its label differs; a vertex leaves, or a vertex enters), because
  `v ∈ S`, `v ∈ verts k` ⇒ `v ∈ k.S` (`Conn`);
* by induction, `count t + (p + 1) ≤ 2 · leaves t · (p + 1)` for all `p ≥ φ t` (`count_add_le`), i.e.
  `count t ≤ (2 L − 1)(φ + 1)`; with `L ≤ b`, `φ ≤ 2b` this is `count ≤ 2b (2b + 1) ≤ (2b + 2)²`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

/-! ## an induction principle and the list views -/

/-- Structural induction over the nested inductive `CT`. -/
theorem ind {P : CT → Prop} (h : ∀ S y ks, (∀ k ∈ ks, P k) → P (.node S y ks)) (t : CT) : P t := by
  refine CT.rec (motive_1 := P) (motive_2 := fun ks => ∀ k ∈ ks, P k) ?_ ?_ ?_ t
  · intro S y ks ih
    exact h S y ks ih
  · intro k hk
    simp at hk
  · intro k ks ihk ihks x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ihk
    · exact ihks x hx

theorem mem_verts_node {S : Finset ℕ} {y : List ℕ} {ks : List CT} {v : ℕ} :
    v ∈ verts (.node S y ks) ↔ v ∈ S ∨ ∃ k ∈ ks, v ∈ verts k := by
  simp [verts, mem_vertsL]

theorem subset_verts (t : CT) : t.S ⊆ t.verts := by
  cases t with
  | node S y ks => intro v hv; exact mem_verts_node.2 (Or.inl hv)

/-! ## leaves -/

/-! ### the number of leaves -/

/-! ## the potential -/

/-! ## the count -/

end CT

end Lax689794Proofs.Chars

end SourceModule23

-- Lax689794Proofs.Fun.ToVal
section SourceModule45

/-!
# typed views of values (`ToVal`), sizes `sz`, and maximal naturals `mx`

`toVal : α → Val` is injective.  Conventions: lists end in `nat 0`; `Bool` is `nat 0/1`; `Option`: `none = nat 0`,
`some a = cons (nat 1) (toVal a)`; products are `cons`; `Finset ℕ` is the strictly sorted list of its elements.
-/

namespace Lax689794Proofs.Fun

open ToVal

/-! ### the `simp` set for `toVal` -/

section simps

variable {α β : Type} [ToVal α] [ToVal β]

@[simp] theorem toVal_nat (n : ℕ) : toVal n = Val.nat n := by rfl

@[simp] theorem toVal_nil : toVal ([] : List α) = Val.nat 0 := by rfl

@[simp] theorem toVal_cons (a : α) (l : List α) : toVal (a :: l) = Val.cons (toVal a) (toVal l) := by rfl

@[simp] theorem toVal_pair (a : α) (b : β) : toVal (a, b) = Val.cons (toVal a) (toVal b) := by rfl

@[simp] theorem toVal_none : toVal (none : Option α) = Val.nat 0 := by rfl

@[simp] theorem toVal_some (a : α) : toVal (some a) = Val.cons (Val.nat 1) (toVal a) := by rfl

theorem toVal_finset (S : Finset ℕ) : toVal S = toVal (S.sort (· ≤ ·)) := rfl

@[simp] theorem toVal_empty_finset : toVal (∅ : Finset ℕ) = Val.nat 0 := by
  rw [toVal_finset]; simp

end simps

/-! ### sizes and maximal naturals -/

theorem Val.size_pos (v : Val) : 0 < v.size := by cases v <;> simp [Val.size]

section sizes

variable {α β : Type} [ToVal α] [ToVal β]

theorem sz_pos (a : α) : 0 < sz a := Val.size_pos _

@[simp] theorem sz_nat (n : ℕ) : sz n = 1 := by rfl

@[simp] theorem sz_nil : sz ([] : List α) = 1 := by rfl

theorem sz_cons (a : α) (l : List α) : sz (a :: l) = sz a + sz l + 1 := rfl

/-- size of a list: one terminal cell, plus one cons cell and the element size per element. -/
theorem sz_list (l : List α) : sz l = 1 + l.length + (l.map sz).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [sz_cons, ih, List.length_cons, List.map_cons, List.sum_cons]; omega

theorem sz_list_nat (l : List ℕ) : sz l = 2 * l.length + 1 := by
  rw [sz_list]
  have : (l.map sz).sum = l.length := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]; omega
  omega

theorem length_le_sz (l : List α) : l.length ≤ sz l := by rw [sz_list]; omega

theorem sz_finset (S : Finset ℕ) : sz S = 2 * S.card + 1 := by
  have : sz S = sz (S.sort (· ≤ ·)) := rfl
  rw [this, sz_list_nat, Finset.length_sort]

@[simp] theorem mx_nat (n : ℕ) : mx n = n := by rfl

@[simp] theorem mx_nil : mx ([] : List α) = 0 := by rfl

theorem mx_cons (a : α) (l : List α) : mx (a :: l) = max (mx a) (mx l) := rfl

theorem mx_le_of_mem {a : α} {l : List α} (h : a ∈ l) : mx a ≤ mx l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [mx_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem mx_list_le {l : List α} {M : ℕ} : mx l ≤ M ↔ ∀ a ∈ l, mx a ≤ M := by
  induction l with
  | nil => simp
  | cons b l ih => simp [mx_cons, ih]

end sizes

end Lax689794Proofs.Fun

end SourceModule45

-- Lax689794Proofs.Fun.Kit
section SourceModule46

/-! ### `Lax689794Proofs.Fun.Meta` -/

section

/-!
# meta-theory of `Ev` / `EvL` / `Runs`

* determinism (value and cost),
* weakening in the bound `B` and in the function table `Δ` (`Δ ⊑ Δ'`),
* environment extension,
* `EvLe` (evaluation within a cost *bound*) and its constructor lemmas — the working interface of `ev_step`,
* congruence of `Runs` (`Runs.mono`, `Runs.mono_B`, `Runs.bind`, …).
-/

namespace Lax689794Proofs.Fun



theorem Ext.trans {Δ₁ Δ₂ Δ₃ : ℕ → Option Tm} (h₁ : Δ₁ ⊑ Δ₂) (h₂ : Δ₂ ⊑ Δ₃) : Δ₁ ⊑ Δ₃ :=
  fun f b h => h₂ f b (h₁ f b h)

theorem Ext.layer {base : ℕ → Option Tm} {lo : ℕ} (tbl : ℕ → Option Tm) (h : ∀ f b, base f = some b → f < lo) :
    base ⊑ layerΔ base lo tbl := by
  intro f b hf
  have := h f b hf
  simp [layerΔ, Nat.not_le.mpr this, hf]

theorem layerΔ_ge {base : ℕ → Option Tm} {lo f : ℕ} (tbl : ℕ → Option Tm) (hf : lo ≤ f) :
    layerΔ base lo tbl f = tbl f := by simp [layerΔ, hf]

theorem lookupL_mem {es : List (ℕ × Tm)} {f : ℕ} {b : Tm} (h : lookupL es f = some b) : ∃ p ∈ es, p.1 = f := by
  induction es with
  | nil => simp [lookupL] at h
  | cons e es ih =>
    obtain ⟨i, t⟩ := e
    by_cases hi : i = f
    · exact ⟨(i, t), by simp, hi⟩
    · simp only [lookupL, hi, if_false] at h
      obtain ⟨p, hp, hpf⟩ := ih h
      exact ⟨p, List.mem_cons_of_mem _ hp, hpf⟩

theorem lookupL_lt {es : List (ℕ × Tm)} {size : ℕ} (hes : ∀ p ∈ es, p.1 < size) {f : ℕ} {b : Tm}
    (h : lookupL es f = some b) : f < size := by
  obtain ⟨p, hp, rfl⟩ := lookupL_mem h
  exact hes p hp

/-! ### weakening -/

/-! ### determinism -/

/-! ### environment extension -/

/-! ### evaluation within a cost bound -/

/-- `t` evaluates to `v` in at most `c` steps. -/
def EvLe (Δ : ℕ → Option Tm) (B : ℕ) (ρ : List Val) (t : Tm) (v : Val) (c : ℕ) : Prop :=
  ∃ c' ≤ c, Ev Δ B ρ t v c'

/-- The argument list evaluates to `vs` in at most `c` steps. -/
def EvLL (Δ : ℕ → Option Tm) (B : ℕ) (ρ : List Val) (ts : List Tm) (vs : List Val) (c : ℕ) : Prop :=
  ∃ c' ≤ c, EvL Δ B ρ ts vs c'

theorem Ev.le {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val} {t : Tm} {v : Val} {c : ℕ} (h : Ev Δ B ρ t v c) :
    EvLe Δ B ρ t v c := ⟨c, Nat.le_refl _, h⟩

theorem EvL.le {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val} {ts : List Tm} {vs : List Val} {c : ℕ}
    (h : EvL Δ B ρ ts vs c) : EvLL Δ B ρ ts vs c := ⟨c, Nat.le_refl _, h⟩

namespace EvLe

variable {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val}

theorem mono {t : Tm} {v : Val} {c c' : ℕ} (h : EvLe Δ B ρ t v c) (hc : c ≤ c') : EvLe Δ B ρ t v c' := by
  obtain ⟨d, hd, e⟩ := h; exact ⟨d, Nat.le_trans hd hc, e⟩

theorem lit {n : ℕ} {v : Val} (h : n < B) (hv : v = .nat n) : EvLe Δ B ρ (.lit n) v 1 := hv ▸ (Ev.lit h).le

theorem var {i : ℕ} {v : Val} (h : ρ[i]? = some v) : EvLe Δ B ρ (.var i) v 1 := (Ev.var h).le

theorem add {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hm : m + n < B) (hv : v = .nat (m + n)) :
    EvLe Δ B ρ (.add a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .add e₁ e₂ hm⟩

theorem sub {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (m - n)) :
    EvLe Δ B ρ (.sub a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .sub e₁ e₂⟩

theorem lt {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (if m < n then 1 else 0)) :
    EvLe Δ B ρ (.lt a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .lt e₁ e₂⟩

theorem eq {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (if m = n then 1 else 0)) :
    EvLe Δ B ρ (.eq a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .eq e₁ e₂⟩

theorem cons {a b : Tm} {u v : Val} {c₁ c₂ : ℕ} (ha : EvLe Δ B ρ a u c₁) (hb : EvLe Δ B ρ b v c₂) :
    EvLe Δ B ρ (.cons a b) (.cons u v) (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .cons e₁ e₂⟩

theorem fst {a : Tm} {u v : Val} {c : ℕ} (ha : EvLe Δ B ρ a (.cons u v) c) :
    EvLe Δ B ρ (.fst a) u (c + 1) := by
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .fst e⟩

theorem snd {a : Tm} {u v : Val} {c : ℕ} (ha : EvLe Δ B ρ a (.cons u v) c) :
    EvLe Δ B ρ (.snd a) v (c + 1) := by
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .snd e⟩

theorem isNatT {a : Tm} {n c : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat n) c) (hv : v = .nat 1) :
    EvLe Δ B ρ (.isNat a) v (c + 1) := by
  subst hv
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .isNatT e⟩

theorem isNatF {a : Tm} {u w : Val} {c : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.cons u w) c) (hv : v = .nat 0) :
    EvLe Δ B ρ (.isNat a) v (c + 1) := by
  subst hv
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .isNatF e⟩

theorem iteT {cnd t e : Tm} {n : ℕ} {v : Val} {c₁ c₂ : ℕ} (hc : EvLe Δ B ρ cnd (.nat n) c₁) (hn : n ≠ 0)
    (ht : EvLe Δ B ρ t v c₂) : EvLe Δ B ρ (.ite cnd t e) v (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := hc; obtain ⟨d₂, h₂, e₂⟩ := ht
  exact ⟨d₁ + d₂ + 1, by omega, .iteT e₁ hn e₂⟩

theorem iteF {cnd t e : Tm} {n : ℕ} {v : Val} {c₁ c₂ : ℕ} (hc : EvLe Δ B ρ cnd (.nat n) c₁) (hn : n = 0)
    (he : EvLe Δ B ρ e v c₂) : EvLe Δ B ρ (.ite cnd t e) v (c₁ + c₂ + 1) := by
  subst hn
  obtain ⟨d₁, h₁, e₁⟩ := hc; obtain ⟨d₂, h₂, e₂⟩ := he
  exact ⟨d₁ + d₂ + 1, by omega, .iteF e₁ e₂⟩

theorem letE {a b : Tm} {u v : Val} {c₁ c₂ : ℕ} (ha : EvLe Δ B ρ a u c₁) (hb : EvLe Δ B (u :: ρ) b v c₂) :
    EvLe Δ B ρ (.letE a b) v (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .letE e₁ e₂⟩

theorem call {f : ℕ} {args : List Tm} {body : Tm} {vs : List Val} {v : Val} {c₁ c₂ : ℕ}
    (hargs : EvLL Δ B ρ args vs c₁) (hf : Δ f = some body) (hb : EvLe Δ B vs body v c₂) :
    EvLe Δ B ρ (.call f args) v (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := hargs; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .call e₁ hf e₂⟩

theorem callv {ft : Tm} {f : ℕ} {args : List Tm} {body : Tm} {vs : List Val} {v : Val} {c₀ c₁ c₂ : ℕ}
    (hft : EvLe Δ B ρ ft (.nat f) c₀) (hargs : EvLL Δ B ρ args vs c₁) (hf : Δ f = some body)
    (hb : EvLe Δ B vs body v c₂) : EvLe Δ B ρ (.callv ft args) v (c₀ + c₁ + c₂ + 1) := by
  obtain ⟨d₀, h₀, e₀⟩ := hft; obtain ⟨d₁, h₁, e₁⟩ := hargs; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₀ + d₁ + d₂ + 1, by omega, .callv e₀ e₁ hf e₂⟩

end EvLe

namespace EvLL

variable {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val}

theorem nil : EvLL Δ B ρ [] [] 0 := EvL.nil.le

theorem cons {t : Tm} {ts : List Tm} {v : Val} {vs : List Val} {c₁ c₂ : ℕ} (ht : EvLe Δ B ρ t v c₁)
    (hts : EvLL Δ B ρ ts vs c₂) : EvLL Δ B ρ (t :: ts) (v :: vs) (c₁ + c₂) := by
  obtain ⟨d₁, h₁, e₁⟩ := ht; obtain ⟨d₂, h₂, e₂⟩ := hts
  exact ⟨d₁ + d₂, by omega, .cons e₁ e₂⟩

end EvLL

/-! ### `Runs` -/

namespace Runs

variable {Δ : ℕ → Option Tm} {B f : ℕ} {xs : List Val} {y : Val} {c : ℕ}

theorem mk {body : Tm} (hf : Δ f = some body) (h : EvLe Δ B xs body y c) : Runs Δ B f xs y c :=
  ⟨body, hf, h⟩

theorem mono {c' : ℕ} (h : Runs Δ B f xs y c) (hc : c ≤ c') : Runs Δ B f xs y c' := by
  obtain ⟨b, hb, d, hd, e⟩ := h; exact ⟨b, hb, d, Nat.le_trans hd hc, e⟩

/-- the call of a function inside a term. -/
theorem evle {ρ : List Val} {args : List Tm} {c₁ : ℕ} (hargs : EvLL Δ B ρ args xs c₁) (h : Runs Δ B f xs y c) :
    EvLe Δ B ρ (.call f args) y (c₁ + c + 1) := by
  obtain ⟨b, hb, h⟩ := h; exact EvLe.call hargs hb h

theorem evle_v {ρ : List Val} {ft : Tm} {args : List Tm} {c₀ c₁ : ℕ} (hft : EvLe Δ B ρ ft (.nat f) c₀)
    (hargs : EvLL Δ B ρ args xs c₁) (h : Runs Δ B f xs y c) :
    EvLe Δ B ρ (.callv ft args) y (c₀ + c₁ + c + 1) := by
  obtain ⟨b, hb, h⟩ := h; exact EvLe.callv hft hargs hb h

end Runs

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.Kit` -/

/-!
# The `ev_*` tactic kit

Goals of the form `EvLe Δ B ρ t v c` (term `t` evaluates to `v` within cost `c`) are discharged by

* `ev_start` : replaces the cost bound `c` by a metavariable (the exact cost, assembled bottom-up) and leaves
  the side goal `?c ≤ c` **last** (close it with `omega`/`nlinarith` after everything else);
* `ev_step`  : one construct — `lit var add sub mul lt eq cons fst snd isNat(T/F) ite(T/F) letE`, and argument lists;
* `ev_run`   : `repeat' ev_step`, leaving only side goals (`n < B`, `ρ[i]? = some v`, `n ≠ 0`, …);
* `ev_side`  : closes the standard side goals (`rfl`, `simp`, `omega`, `decide`);
* `ev_call h`, `ev_callv h` : a call of a function whose behaviour is a `Runs` fact `h`.

`ite` needs the branch: `ev_iteT` / `ev_iteF`.
-/

end SourceModule46

-- Lax689794Proofs.Fun.Lib1
section SourceModule47

/-!
# F1, layer 1: first-order list combinators as F-functions

Function ids `0 … 63` are reserved for the library (layer 1: `0 … 31`).  Every function is a `Tm` body over the
argument list (de Bruijn: `var 0` is the first argument).  Lemmas are stated for every table `Δ` extending
`Lib1.Δ` (`Lib1.Δ ⊑ Δ`).  Costs are upper bounds on the number of constructs evaluated by the *body*
(the `Runs` convention).  Naturals produced must be `< B`; the hypotheses say how large `B` must be.
-/

namespace Lax689794Proofs.Fun

namespace Lib1

open ToVal

/-- The layer-1 function table. -/
def Δ : ℕ → Option Tm := fun f =>
  match f with
  | 0 => some appendTm | 1 => some lengthTm | 2 => some nthTm | 3 => some takeTm | 4 => some dropTm
  | 5 => some mapTm | 6 => some filterTm | 7 => some foldlTm | 8 => some flatMapTm | 9 => some anyTm
  | 10 => some allTm | 11 => some rangeAuxTm | 12 => some rangeTm | 13 => some zipTm | 14 => some eqVTm
  | 15 => some memTm | 16 => some minTm | 17 => some maxTm
  | _ => none

/-- the layer occupies exactly the ids below `size`. -/
abbrev size : ℕ := 18

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 18 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ; split <;> first | rfl | omega
  rw [this] at h; cases h

variable {Δ' : ℕ → Option Tm}

theorem Δ_append : Δ fAppend = some appendTm := rfl

theorem Δ_length : Δ fLength = some lengthTm := rfl

theorem Δ_take : Δ fTake = some takeTm := rfl

theorem Δ_drop : Δ fDrop = some dropTm := rfl

theorem Δ_map : Δ fMap = some mapTm := rfl

theorem Δ_foldl : Δ fFoldl = some foldlTm := rfl

theorem Δ_flatMap : Δ fFlatMap = some flatMapTm := rfl

theorem Δ_rangeAux : Δ fRangeAux = some rangeAuxTm := rfl

theorem Δ_range : Δ fRange = some rangeTm := rfl

/-- total cost of the calls made by a left fold. -/
def foldCost {α β : Type} (g : β → α → β) (cf : β → α → ℕ) : β → List α → ℕ
  | _, [] => 0
  | b, a :: l => cf b a + foldCost g cf (g b a) l

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ) {α β : Type} [ToVal α] [ToVal β]

include hΔ

theorem append_runs (xs ys : List α) :
    Runs Δ' B fAppend [toVal xs, toVal ys] (toVal (xs ++ ys)) (10 * xs.length + 4) := by
  induction xs with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_append) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a xs ih =>
    refine Runs.mk (hΔ _ _ Δ_append) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply Runs.evle ?hargs6167_9 ?hrun6167_9);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp; omega

theorem length_runs (xs : List α) (hB : 8 * xs.length + 8 < B) :
    Runs Δ' B fLength [toVal xs] (toVal xs.length) (8 * xs.length + 5) := by
  induction xs with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_length) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | cons a xs ih =>
    simp only [List.length_cons] at hB
    have ih := ih (by omega)
    refine Runs.mk (hΔ _ _ Δ_length) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.add;
       apply Runs.evle ?hargs6600_7 ?hrun6600_7; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.lit; omega; rfl; omega; rfl)
    · simp; omega

theorem take_runs (n : ℕ) (xs : List α) (hB : 1 < B) :
    Runs Δ' B fTake [toVal n, toVal xs] (toVal (xs.take n)) (20 * min n xs.length + 12) := by
  induction xs generalizing n with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_take) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; simp)
    · simp
  | cons a xs ih =>
    refine Runs.mk (hΔ _ _ Δ_take) ?_
    cases n with
    | zero =>
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         simp; apply EvLe.lit; omega; rfl)
      · simp
    | succ n =>
      have ih := ih n
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         rfl; apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
         (on_goal 3 => apply Runs.evle ?hargs7103_18 ?hrun7103_18);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.sub);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLe.lit);
         (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.snd);
         (on_goal 10 => apply EvLe.var); (on_goal 12 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => rfl);
         (on_goal 4 => assumption); rfl)
      · simp; omega

theorem drop_runs (n : ℕ) (xs : List α) (hB : 1 < B) :
    Runs Δ' B fDrop [toVal n, toVal xs] (toVal (xs.drop n)) (20 * min n xs.length + 12) := by
  induction xs generalizing n with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_drop) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; simp)
    · simp
  | cons a xs ih =>
    refine Runs.mk (hΔ _ _ Δ_drop) ?_
    cases n with
    | zero =>
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         simp; apply EvLe.var; rfl)
      · simp
    | succ n =>
      have ih := ih n
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         rfl; apply Runs.evle ?hargs7608_15 ?hrun7608_15; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.sub); (on_goal 2 => apply EvLe.var);
         (on_goal 3 => apply EvLe.lit); (on_goal 8 => apply EvLL.cons);
         (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.var);
         (on_goal 10 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => omega);
         (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => assumption))
      · simp; omega

theorem map_runs (fid : ℕ) (ctx : Val) (g : α → β) (cf : α → ℕ) (l : List α)
    (hf : ∀ a ∈ l, Runs Δ' B fid [ctx, toVal a] (toVal (g a)) (cf a)) :
    Runs Δ' B fMap [.nat fid, ctx, toVal l] (toVal (l.map g)) (20 * l.length + 6 + (l.map cf).sum) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_map) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a l ih =>
    have ih := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have h1 := hf a (List.mem_cons_self ..)
    refine Runs.mk (hΔ _ _ Δ_map) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply Runs.evle_v ?hft8204_7 ?hargs8204_7 ?hrun8204_7; (on_goal 6 => apply EvLe.var);
       (on_goal 5 => rfl); (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.var);
       (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption);
       apply Runs.evle ?hargs8204_19 ?hrun8204_19; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp; omega

theorem foldl_runs (fid : ℕ) (ctx : Val) (g : β → α → β) (cf : β → α → ℕ) (P : β → Prop) (b : β)
    (l : List α) (hP : P b) (hstep : ∀ b' a, P b' → a ∈ l → P (g b' a))
    (hf : ∀ b' a, P b' → a ∈ l → Runs Δ' B fid [ctx, toVal b', toVal a] (toVal (g b' a)) (cf b' a)) :
    Runs Δ' B fFoldl [.nat fid, ctx, toVal b, toVal l] (toVal (l.foldl g b))
      (18 * l.length + 6 + foldCost g cf b l) := by
  induction l generalizing b with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_foldl) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp [foldCost]
  | cons a l ih =>
    have h1 := hf b a hP (List.mem_cons_self ..)
    have ih := ih (g b a) (hstep b a hP (List.mem_cons_self ..))
      (fun b' x hb hx => hstep b' x hb (List.mem_cons_of_mem _ hx))
      (fun b' x hb hx => hf b' x hb (List.mem_cons_of_mem _ hx))
    refine Runs.mk (hΔ _ _ Δ_foldl) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle ?hargs10001_6 ?hrun10001_6; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply Runs.evle_v ?hft10001_12 ?hargs10001_12 ?hrun10001_12);
       (on_goal 10 => apply EvLe.var); (on_goal 9 => rfl); (on_goal 8 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
       (on_goal 7 => apply EvLe.var); (on_goal 8 => apply EvLL.cons);
       (on_goal 8 => apply EvLe.fst); (on_goal 8 => apply EvLe.var);
       (on_goal 10 => exact EvLL.nil); (on_goal 6 => rfl); (on_goal 6 => rfl);
       (on_goal 6 => rfl); (on_goal 6 => assumption); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp [foldCost]; omega

theorem flatMap_runs (fid : ℕ) (ctx : Val) (g : α → List β) (cf : α → ℕ) (l : List α)
    (hf : ∀ a ∈ l, Runs Δ' B fid [ctx, toVal a] (toVal (g a)) (cf a)) :
    Runs Δ' B fFlatMap [.nat fid, ctx, toVal l] (toVal (l.flatMap g))
      ((l.map (fun a => cf a + 10 * (g a).length + 20)).sum + 8) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_flatMap) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a l ih =>
    have ih := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have h1 := hf a (List.mem_cons_self ..)
    have h2 := append_runs hΔ B (g a) (l.flatMap g)
    refine Runs.mk (hΔ _ _ Δ_flatMap) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle ?hargs10712_6 ?hrun10712_6; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle_v ?hft10712_8 ?hargs10712_8 ?hrun10712_8);
       (on_goal 8 => apply EvLe.var); (on_goal 7 => rfl); (on_goal 6 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => assumption); (on_goal 2 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?hargs10712_21 ?hrun10712_21);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.snd);
       (on_goal 6 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption);
       (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
    · simp; omega

theorem rangeAux_runs (k : ℕ) : ∀ (i : ℕ), i + k + 2 < B →
    Runs Δ' B fRangeAux [toVal i, toVal (i + k)] (toVal (List.range' i k)) (24 * k + 10) := by
  induction k with
  | zero =>
    intro i hB
    refine Runs.mk (hΔ _ _ Δ_rangeAux) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl; rfl;
       simp; apply EvLe.lit; omega; rfl)
    · simp
  | succ k ih =>
    intro i hB
    have ih := ih (i + 1) (by omega)
    rw [show i + 1 + k = i + (k + 1) by omega] at ih
    refine Runs.mk (hΔ _ _ Δ_rangeAux) ?_
    rw [List.range'_succ]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl; rfl;
       simp; apply EvLe.cons; apply EvLe.var;
       (on_goal 2 => apply Runs.evle ?hargs12124_10 ?hrun12124_10);
       (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.add);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.lit);
       (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.var);
       (on_goal 11 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => omega);
       (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => rfl);
       (on_goal 3 => assumption); rfl)
    · simp; omega

theorem range_runs (n : ℕ) (hB : n + 2 < B) :
    Runs Δ' B fRange [toVal n] (toVal (List.range n)) (24 * n + 16) := by
  have h := rangeAux_runs hΔ B n 0 (by omega)
  simp only [Nat.zero_add] at h
  rw [List.range_eq_range']
  refine Runs.mk (hΔ _ _ Δ_range) ?_
  apply EvLe.mono
  · (apply Runs.evle ?hargs12436_0 ?hrun12436_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => exact EvLL.nil); (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · omega

end proofs

end Lib1

end Lax689794Proofs.Fun

end SourceModule47

-- Lax689794Proofs.Fun.Lib2
section SourceModule48

/-!
# F1, layer 2: `foldr`, `reverse`, `dedup`, insertion sort (= `List.mergeSort` on total preorders)

Ids `32 …`.  Extends `Lib1.Δ` through `layerΔ`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace Lib2

open ToVal Lib1

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 32 => some foldrTm | 33 => some revAuxTm | 34 => some reverseTm | 35 => some dedupTm
  | 36 => some insTm | 37 => some isortTm | _ => none

/-- The layer-2 table. -/
def Δ : ℕ → Option Tm := layerΔ Lib1.Δ 32 tbl

abbrev size : ℕ := 38

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 38 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have : ¬ 32 ≤ f → Lib1.Δ f = none := fun h32 => by omega
    by_cases h32 : 32 ≤ f
    · simp only [h32, if_true]; unfold tbl; split <;> first | rfl | omega
    · omega
  rw [this] at h; cases h

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := Lib1.Δ_lt h; simp [Lib1.size] at this; omega)

end Lib2

end Lax689794Proofs.Fun

end SourceModule48

-- Lax689794Proofs.Fun.Lib4
section SourceModule49

/-! ### `Lax689794Proofs.Fun.Lib3` -/

section

/-!
# F1, layer 3: `Finset ℕ` as strictly sorted lists — membership, insert, erase, union, inter, diff, subset

Ids `48 …`.  The functions run on raw lists (`unionL`, …, no sortedness needed for the *cost*); on strictly sorted lists
they implement the `Finset` operations (`toVal (S ∪ T)` etc.).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace Lib3

open ToVal Lib1

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 48 => some memSTm | 49 => some insertSTm | 50 => some eraseSTm | 51 => some unionSTm
  | 52 => some interSTm | 53 => some diffSTm | 54 => some subsetSTm | _ => none

/-- The layer-3 table. -/
def Δ : ℕ → Option Tm := layerΔ Lib2.Δ 48 tbl

abbrev size : ℕ := 55

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 55 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h48 : 48 ≤ f := by omega
    simp only [h48, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem ext2 : Lib2.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := Lib2.Δ_lt h; simp [Lib2.size] at this; omega)

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.trans Lib2.ext1 ext2

theorem Δ_insertS : Δ fInsertS = some insertSTm := by simp [Δ, layerΔ_ge tbl (show 48 ≤ fInsertS by decide)]; rfl

theorem Δ_unionS : Δ fUnionS = some unionSTm := by simp [Δ, layerΔ_ge tbl (show 48 ≤ fUnionS by decide)]; rfl

/-! ### the list-level functions (same recursion as the F bodies) -/

/-- `a ∈ xs`, scanning a sorted list only up to the first element `≥ a`. -/
def memL (a : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => if a < x then false else if a = x then true else memL a xs

def insertL (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | x :: xs => if a < x then a :: x :: xs else if a = x then x :: xs else x :: insertL a xs

def unionL : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys =>
    if x < y then x :: unionL xs (y :: ys) else if y < x then y :: unionL (x :: xs) ys else x :: unionL xs ys
termination_by xs ys => xs.length + ys.length

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem unionL_runs (xs ys : List ℕ) :
    Runs Δ' B fUnionS [toVal xs, toVal ys] (toVal (unionL xs ys)) (60 * (xs.length + ys.length) + 20) := by
  fun_induction unionL xs ys with
  | case1 ys =>
    refine Runs.mk (hΔ _ _ Δ_unionS) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | case2 x xs =>
    refine Runs.mk (hΔ _ _ Δ_unionS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | case3 x xs y ys hxy ih =>
    refine Runs.mk (hΔ _ _ Δ_unionS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs6448_25 ?hrun6448_25);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega
  | case4 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_unionS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs6594_35 ?hrun6594_35);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega
  | case5 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_unionS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs6740_35 ?hrun6740_35);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var);
       (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega

theorem insertL_runs (a : ℕ) (xs : List ℕ) :
    Runs Δ' B fInsertS [toVal a, toVal xs] (toVal (insertL a xs)) (40 * xs.length + 20) := by
  fun_induction insertL a xs with
  | case1 =>
    refine Runs.mk (hΔ _ _ Δ_insertS) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.cons;
       apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl)
    · simp
  | case2 =>
    refine Runs.mk (hΔ _ _ Δ_insertS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.cons;
       apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl)
    · simp
  | case3 =>
    refine Runs.mk (hΔ _ _ Δ_insertS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp; apply EvLe.iteT; apply EvLe.eq;
       apply EvLe.var; (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var); rfl; rfl;
       rfl; simp; apply EvLe.var; rfl)
    · simp
  | case4 =>
    refine Runs.mk (hΔ _ _ Δ_insertS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.eq;
       apply EvLe.var; (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var); rfl; rfl;
       rfl; simp [ * ]; apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs9754_27 ?hrun9754_27);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega

end proofs

theorem mem_unionL (xs ys : List ℕ) (a : ℕ) : a ∈ unionL xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  fun_induction unionL xs ys with
  | case1 ys => simp
  | case2 x xs => simp
  | case3 x xs y ys hxy ih => simp [ih]; tauto
  | case4 x xs y ys hxy hyx ih => simp [ih]; tauto
  | case5 x xs y ys hxy hyx ih =>
    have : x = y := by omega
    subst this
    simp [ih]; tauto

theorem sorted_unionL (xs ys : List ℕ) (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) :
    (unionL xs ys).Pairwise (· < ·) := by
  fun_induction unionL xs ys with
  | case1 ys => simpa using hy
  | case2 x xs => simpa using hx
  | case3 x xs y ys hxy ih =>
    rw [List.pairwise_cons] at hx ⊢
    refine ⟨fun a ha => ?_, ih hx.2 hy⟩
    rw [mem_unionL] at ha
    rcases ha with ha | ha
    · exact hx.1 a ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hxy
      · exact lt_trans hxy ((List.pairwise_cons.mp hy).1 a ha)
  | case4 x xs y ys hxy hyx ih =>
    rw [List.pairwise_cons] at hy ⊢
    refine ⟨fun a ha => ?_, ih hx hy.2⟩
    rw [mem_unionL] at ha
    rcases ha with ha | ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hyx
      · exact lt_trans hyx ((List.pairwise_cons.mp hx).1 a ha)
    · exact hy.1 a ha
  | case5 x xs y ys hxy hyx ih =>
    have : x = y := by omega
    subst this
    rw [List.pairwise_cons] at hx hy ⊢
    refine ⟨fun a ha => ?_, ih hx.2 hy.2⟩
    rw [mem_unionL] at ha
    rcases ha with ha | ha
    · exact hx.1 a ha
    · exact hy.1 a ha

theorem mem_insertL (a : ℕ) (xs : List ℕ) (b : ℕ) : b ∈ insertL a xs ↔ b = a ∨ b ∈ xs := by
  fun_induction insertL a xs with
  | case1 => simp
  | case2 x xs h => simp
  | case3 => simp
  | case4 x xs h1 h2 ih => simp [ih]; tauto

theorem sorted_insertL (a : ℕ) (xs : List ℕ) (hx : xs.Pairwise (· < ·)) : (insertL a xs).Pairwise (· < ·) := by
  fun_induction insertL a xs with
  | case1 => simp
  | case2 x xs h =>
    have hx' := List.pairwise_cons.mp hx
    rw [List.pairwise_cons]
    refine ⟨fun b hb => ?_, hx⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h
    · have := hx'.1 b hb; omega
  | case3 => simpa using hx
  | case4 x xs h1 h2 ih =>
    have hx' := List.pairwise_cons.mp hx
    have := ih hx'.2
    rw [List.pairwise_cons]
    refine ⟨fun b hb => ?_, this⟩
    have hb' : b = a ∨ b ∈ xs := (mem_insertL a xs b).mp hb
    rcases hb' with rfl | hb'
    · omega
    · exact hx'.1 b hb'

/-! ### the `Finset` operations -/

theorem sorted_sort (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have h1 := Finset.pairwise_sort S (· ≤ ·)
  have h2 := Finset.sort_nodup S (· ≤ ·)
  have := (List.pairwise_and_iff.mpr ⟨h1, List.nodup_iff_pairwise_ne.mp h2⟩)
  exact this.imp (fun ⟨a, b⟩ => lt_of_le_of_ne a b)

/-- a strictly sorted list with the members of `S` is the view of `S`. -/
theorem toVal_finset_of_sorted {S : Finset ℕ} {l : List ℕ} (hl : l.Pairwise (· < ·)) (h : ∀ a, a ∈ S ↔ a ∈ l) :
    toVal S = toVal l := by
  have hS : S = l.toFinset := by ext a; simp [h]
  have hnd : l.Nodup := hl.imp (fun h => ne_of_lt h)
  have hs : S.sort (· ≤ ·) = l := by
    rw [hS]; exact (List.toFinset_sort (· ≤ ·) hnd).mpr (hl.imp (fun h => le_of_lt h))
  rw [toVal_finset, hs]

section proofs2

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem union_runs (S T : Finset ℕ) :
    Runs Δ' B fUnionS [toVal S, toVal T] (toVal (S ∪ T)) (60 * (S.card + T.card) + 20) := by
  have h := unionL_runs hΔ B (S.sort (· ≤ ·)) (T.sort (· ≤ ·))
  rw [Finset.length_sort, Finset.length_sort] at h
  have e : toVal (S ∪ T) = toVal (unionL (S.sort (· ≤ ·)) (T.sort (· ≤ ·))) :=
    toVal_finset_of_sorted (sorted_unionL _ _ (sorted_sort S) (sorted_sort T))
      (fun a => by simp [mem_unionL])
  rw [e]; exact h

theorem insert_runs (a : ℕ) (S : Finset ℕ) :
    Runs Δ' B fInsertS [toVal a, toVal S] (toVal (insert a S)) (40 * S.card + 20) := by
  have h := insertL_runs hΔ B a (S.sort (· ≤ ·))
  rw [Finset.length_sort] at h
  have e : toVal (insert a S) = toVal (insertL a (S.sort (· ≤ ·))) :=
    toVal_finset_of_sorted (sorted_insertL _ _ (sorted_sort S))
      (fun b => by simp [mem_insertL])
  rw [e]; exact h

end proofs2

end Lib3

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.Lib4` -/

section

/-!
# F1, layer 4: `find?`, `findSome?`, `filterMap`, `sum`, `head?`, `toFinset`, `sublists`, `card`

Ids `64 …`.  `Option`: `none = nat 0`, `some a = cons (nat 1) (toVal a)`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace Lib4

open ToVal Lib1

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 64 => some findTm | 65 => some findSomeTm | 66 => some filterMapTm | 67 => some sumTm
  | 68 => some headTm | 69 => some toFinsetTm | 70 => some sublistsTm | 71 => some pairUpTm | _ => none

/-- The layer-4 table. -/
def Δ : ℕ → Option Tm := layerΔ Lib3.Δ 64 tbl

abbrev size : ℕ := 72

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 72 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h64 : 64 ≤ f := by omega
    simp only [h64, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem ext3 : Lib3.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := Lib3.Δ_lt h; simp [Lib3.size] at this; omega)

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.trans Lib3.ext1 ext3

end Lib4

end Lax689794Proofs.Fun

end

end SourceModule49

-- Lax689794Proofs.Fun.Lib
section SourceModule50

/-! ### `Lax689794Proofs.Fun.Embeds` -/

/-! ### `Fits` -/

/-! ### term-level embeddings -/

/-! ### `Lax689794Proofs.Fun.Lib` -/

section

/-!
# The F library as one table

`Lib.entries` is the library as a finite association list (ids `0 … 71`; **ids `0 … 127` are reserved for the
library**), `Lib.Δ = lookupL Lib.entries`.  Algorithm-specific functions use ids `≥ 128`:

    def eTbl : ℕ → Option Tm := …            -- ids ≥ 128 only
    def algΔ : ℕ → Option Tm := layerΔ Lib.Δ 128 eTbl       -- `Lib.Δ ⊑ algΔ`   (`Lib.ext_layer`)

Several owners: give each a disjoint id range and a table `eTbl₁, eTbl₂ : ℕ → Option Tm`; the assembly uses
`layerΔ Lib.Δ 128 (orElseΔ eTbl₁ eTbl₂)` and `Ext.layer_mono (Ext.orElse_left …)` /
`Ext.layer_mono (Ext.orElse_right …)` to see that it extends each owner's own `layerΔ Lib.Δ 128 eTbl_i`.
All library lemmas take `hΔ : Lib_i.Δ ⊑ Δ'`; `Lib.ext1 … Lib.ext4` turn `Lib.Δ ⊑ Δ'` into that.
-/

namespace Lax689794Proofs.Fun

namespace Lib

open Lib1 Lib2 Lib3 Lib4

theorem entries_lt : ∀ p ∈ entries, p.1 < reserved := by
  unfold entries; decide

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < reserved := lookupL_lt entries_lt h

/-- the layered tables of the individual files are all contained in the library table -/
theorem ext4 : Lib4.Δ ⊑ Δ := by
  intro f b h
  have hf : f < Lib4.size := Lib4.Δ_lt h
  have h72 : f < 72 := hf
  interval_cases f <;> first | (rw [← h]; rfl) | (exfalso; simp [Lib4.Δ, layerΔ, Lib3.Δ, Lib2.Δ, Lib1.Δ, Lib4.tbl, Lib3.tbl, Lib2.tbl] at h)

theorem ext3 : Lib3.Δ ⊑ Δ := Ext.trans Lib4.ext3 ext4

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.trans Lib4.ext1 ext4

end Lib

end Lax689794Proofs.Fun

end

end SourceModule50

-- Lax689794Proofs.Size.Alph
section SourceModule52

/-!
# Size bounds (P1), part 1: counting trees by their number of runs

`CountCard` counts the well-formed characteristics via the bracket word `enc`; the count there uses the global bound
`count ≤ runBound |B|`.  Here the same injection is used with an arbitrary bound `m` on the number of runs and *no*
`Wf`/`Conn` hypothesis (only `Good B`, `maxEntry ≤ kmax`): the number of such trees is at most
`(2^{2b+2kmax+4})^{2m}` (`ncard_good_le`), and any duplicate-free list of them has at most `cbound b kmax m` elements.
This is what bounds `joinKids` (whose kids are *not* `Wf B`, but are `Good B`).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## list-length helpers -/

theorem length_flatMap_eq {α β : Type} {l : List α} {f : α → List β} {n : ℕ} (h : ∀ x ∈ l, (f x).length = n) :
    (l.flatMap f).length = l.length * n := by
  rw [List.length_flatMap]
  have : l.map (fun a => (f a).length) = l.map (fun _ => n) := List.map_congr_left h
  rw [this]
  simp

end Lax689794Proofs.Chars

end SourceModule52

-- Lax689794Proofs.Fun.ToValAlg
section SourceModule60

/-!
# `ToVal` instances for the data types of the algorithm

Types that flow through `tables`, `extract`, `realIntro`, `realJoin`, `niceOf`, `compress`, `NT.addEverywhere`,
`NT.encode`, `improveC`, `decomposeC`, `introPlans`, `joinC`, `ringTypList`, `mergeReal`, `analyze`:

| type | view |
|---|---|
| `CT` (`node S y ks`) | `cons (S) (cons (y) (ks))`, `ks` the ordinary list view |
| `RT` (`node X ks`) | `cons (X) (ks)` |
| `NT` | `leaf = 0`, `intro v c = (1, (v, c))`, `forget v c = (2, (v, c))`, `join a b = (3, (a, b))` (right-nested `cons`) |
| `CNode` | `cons bag junk` |
| `AR` (`run S chain ks`) | `cons S (cons chain ks)` |
| `Cut` | `t1 f = (1, f)`, `t2 f = (2, f)` |
| `WPlan` | `endAt c = (1, c)`, `whole ps = (2, ps)` |
| `Plan` | `att c chain M = (1, (c, (chain, M)))`, `top pre w = (2, (pre, w))` |
| `WithTop ℕ` (`CT.key`) | as `Option ℕ` (`⊤ = 0`, `↑n = (1, n)`) |

Everything else is already an instance of `Prod/List/Option/ℕ/Bool/Finset ℕ`: `LState = List ℕ × List (ℕ × ℕ)`,
`List (List ℕ × Plan × CT)` (`introPlans`), `Option RT`, `Option (List AR)`, lattice paths `List (ℕ × ℕ)`, …
`Adj` (a function) is *not* a value: the machine receives the graph word `x` and reads adjacency off it (`adjOfWord`).

Injectivity of the nested ones is proved by mutual structural recursion.  After each instance a `toVal_*` simp lemma
gives the view in terms of the *ordinary* list/option views (`encCTL ks = toVal ks` etc.).
-/

namespace Lax689794Proofs.Fun

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees

/-! ## `CT` -/

theorem encCTL_eq : ∀ ks : List CT, encCTL ks = toVal ks
  | [] => rfl
  | k :: ks => by simp only [encCTL, toVal_cons]; rw [encCTL_eq ks]; rfl

@[simp] theorem toVal_ct (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    toVal (CT.node S y ks) = Val.cons (toVal S) (Val.cons (toVal y) (toVal ks)) := by
  show encCT _ = _
  simp only [encCT, encCTL_eq]

/-! ## `RT` -/

/-! ## `NT` -/

/-! ## `CNode`, `AR` -/

/-! ## `CT.Cut`, `CT.WPlan`, `CT.Plan` -/

@[simp] theorem toVal_cut_t1 (f : ℕ) : toVal (CT.Cut.t1 f) = Val.cons (.nat 1) (.nat f) := by rfl

@[simp] theorem toVal_cut_t2 (f : ℕ) : toVal (CT.Cut.t2 f) = Val.cons (.nat 2) (.nat f) := by rfl

theorem encWPO_eq : ∀ p : Option CT.WPlan, encWPO p = toVal p
  | none => rfl
  | some _ => rfl

theorem encWPL_eq : ∀ ps : List (Option CT.WPlan), encWPL ps = toVal ps
  | [] => rfl
  | p :: ps => by simp only [encWPL, toVal_cons]; rw [encWPL_eq ps, encWPO_eq]

@[simp] theorem toVal_wp_endAt (c : CT.Cut) : toVal (CT.WPlan.endAt c) = Val.cons (.nat 1) (toVal c) := by rfl

@[simp] theorem toVal_wp_whole (ps : List (Option CT.WPlan)) :
    toVal (CT.WPlan.whole ps) = Val.cons (.nat 2) (toVal ps) := by
  show encWP _ = _
  simp only [encWP, encWPL_eq]

@[simp] theorem toVal_plan_top (pre : Option CT.Cut) (w : CT.WPlan) :
    toVal (CT.Plan.top pre w) = Val.cons (.nat 2) (Val.cons (toVal pre) (toVal w)) := by rfl

/-! ## `WithTop ℕ` (the key of `CT.key`) -/

end Lax689794Proofs.Fun

end SourceModule60

-- Lax689794Proofs.Size.Plans
section SourceModule61

/-!
# Size bounds (P1), part 3: the number of introduce plans

For a run tree `t` with `Good B t` and `maxEntry t ≤ kmax` (so every run sequence has length `≤ Y := 2 kmax + 1`),
with `K := 4 kmax + 4 = 2Y + 2`:

* `winPlans v lo t` has at most `K^(2·count t − 1)` elements (`kidChoices v ks`: at most `K^(2·countL ks)`);
* `wtopPlans v t` has at most `(2Y+1)·K^(2·count t − 1)`;
* `allChains S N` has at most `(2^|S| + 1)^(|S|+2)`; `attachPlans v N t` at most `(2Y+1)` times that;
* `introPlans v N t` has at most `count t · A` elements, `A = (2Y+1)(K^(2M) + (2^b+1)^(b+2))` when `count t ≤ M`,
  `|S| ≤ b` for all labels.

With `M = runBound b`, this is `≤ 2^(64 (b+kmax+2)^3)` (`introPlans_length_le`).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

namespace CT

theorem count_pos (t : CT) : 1 ≤ count t := by
  cases t with
  | node S y ks => simp [count]

/-! ## `allChains` -/

/-! ## `introPlans` -/

end CT

end Lax689794Proofs.Chars

end SourceModule61

-- Lax689794Proofs.Fun.ToValAlgSize
section SourceModule67

/-!
# the size bridge — `sz` and `mx` of the algorithm's data types

* **exact cell counts**: `sz c = c.vsz` (`CT`), `sz t = rvsz t` (`RT`), `sz nt = 4·nt.inner + 1` (`NT`), hence
  `2·nt.size ≤ sz nt + 1` and `sz nt + 3 ≤ 4·nt.size`; `sz w + 3 ≤ 8·CT.wsz w` for region plans;
* **lower bounds** in terms of the node counts (`count c ≤ sz c`, `t.size ≤ sz t`, `nt.size ≤ sz nt`);
* **P1 consequences in cell form** (`Wf.sz_le`, `tables_sz_le`, `sz_tables_le`, `extract_sz_le`);
* **`mx`** (largest natural in the view): `mx c ≤ M ↔ (all vertices ≤ M) ∧ maxEntry ≤ M`, `mx t ≤ M ↔ all vertices ≤ M`,
  and for `NT` the vertices mentioned by `intro`/`forget` plus the constructor tags `≤ 3`.
-/

namespace Lax689794Proofs.Fun

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees

/-! ## generic -/

/-! ## `CT` -/

theorem sz_ct_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    sz (CT.node S y ks) = sz S + (sz y + sz ks + 1) + 1 := by
  simp only [sz, toVal_ct, Val.size]

/-! ## `RT` -/

/-! ## `NT` -/

/-! ## region plans (`CT.wsz` of P1) -/

/-! ## `mx` -/

theorem mx_ct_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    mx (CT.node S y ks) = max (mx S) (max (mx y) (mx ks)) := by
  simp only [mx, toVal_ct, Val.maxNat]

end Lax689794Proofs.Fun

end SourceModule67

-- Lax689794Proofs.Fun.E3
section SourceModule69

/-! ### `Lax689794Proofs.Fun.E3DefsA` -/

section

/-!
# E3 (layer A): helpers, `winPlans`, `kidChoices` — the terms (ids `256 …`)

| id | function | arguments |
|---|---|---|
| 256 `fPlus1` | `plus1 y` | `[y]` |
| 257 `fRangeP` | `List.range' lo n` | `[lo, n]` |
| 258 `fEnds1` | the first-type end plans of `winPlans` (`map` callee) | `[(v,lo,t), f]` |
| 259 `fEnds2` | the second-type end plans | `[(v,lo,t), f]` |
| 260 `fFstF` | `x.1` (`map` callee) | `[_, x]` |
| 261 `fSndFstF` | `x.2.1` | `[_, x]` |
| 262 `fUnionStep` | `acc ∪ x.2.2` (`foldl` callee) | `[_, acc, x]` |
| 263 `fWhole` | the whole-plans of `winPlans` (`map` callee) | `[(v,lo,t), combo]` |
| 264 `fWinPlans` | `CT.winPlans` | `[v, lo, t]` |
| 265 `fSomeF` | `(some p.1, p.2.1, p.2.2)` | `[_, p]` |
| 266 `fConsF` | `o :: x` (`map` callee, context `o`) | `[o, x]` |
| 267 `fKcLam` | `(kidChoices v ks).map (o :: ·)` (`flatMap` callee, context = that list) | `[kc, o]` |
| 268 `fKidChoices` | `CT.kidChoices` | `[v, ks]` |
-/

namespace Lax689794Proofs.Fun

namespace E3A

open Lib1

theorem tbl_lt {f : ℕ} {b : Tm} (h : tbl f = some b) : 256 ≤ f ∧ f < 269 := by
  unfold tbl at h
  split at h <;> first | (simp at h; done) | omega

theorem extLib : Lib.Δ ⊑ Δ := Ext.layer tbl (fun f b h => Lib.Δ_lt h)

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < 269 := by
  unfold Δ layerΔ at h
  by_cases hf : 128 ≤ f
  · rw [if_pos hf] at h; exact (tbl_lt h).2
  · omega

theorem Δ_plus1 : Δ fPlus1 = some plus1Tm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fPlus1 by decide)]; rfl

theorem Δ_rangeP : Δ fRangeP = some rangePTm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fRangeP by decide)]; rfl

theorem Δ_ends1 : Δ fEnds1 = some ends1Tm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fEnds1 by decide)]; rfl

theorem Δ_ends2 : Δ fEnds2 = some ends2Tm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fEnds2 by decide)]; rfl

theorem Δ_fstF : Δ fFstF = some fstFTm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fFstF by decide)]; rfl

theorem Δ_sndFstF : Δ fSndFstF = some sndFstFTm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fSndFstF by decide)]; rfl

theorem Δ_unionStep : Δ fUnionStep = some unionStepTm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fUnionStep by decide)]; rfl

theorem Δ_whole : Δ fWhole = some wholeTm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fWhole by decide)]; rfl

theorem Δ_winPlans : Δ fWinPlans = some winPlansTm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fWinPlans by decide)]; rfl

theorem Δ_someF : Δ fSomeF = some someFTm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fSomeF by decide)]; rfl

theorem Δ_consF : Δ fConsF = some consFTm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fConsF by decide)]; rfl

theorem Δ_kcLam : Δ fKcLam = some kcLamTm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fKcLam by decide)]; rfl

theorem Δ_kidChoices : Δ fKidChoices = some kidChoicesTm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fKidChoices by decide)]; rfl

theorem ids_lt {B : ℕ} (h : 300 < B) :
    fPlus1 < B ∧ fRangeP < B ∧ fEnds1 < B ∧ fEnds2 < B ∧ fFstF < B ∧ fSndFstF < B ∧ fUnionStep < B ∧
      fWhole < B ∧ fWinPlans < B ∧ fSomeF < B ∧ fConsF < B ∧ fKcLam < B ∧ fKidChoices < B := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact Nat.lt_of_le_of_lt (by decide) h

end E3A

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3DefsB` -/

section

/-!
# E3 (layer B): `wtopPlans`, `allChains`, `attachPlans` — the terms (ids `288 …`)

| id | function | arguments |
|---|---|---|
| 288 `fTopDirect` | `(top none p.1, p.2.1, p.2.2)` (`map` callee) | `[_, p]` |
| 289 `fPre1In` | first-type pre-cut result (`map` callee, context `(f, v, t)`) | `[(f,v,t), p]` |
| 290 `fPre1` | `f ↦ (winPlans v f t).map …` (`flatMap` callee, context `(v, t)`) | `[(v,t), f]` |
| 291 `fPre2In` | second-type pre-cut result | `[(f,v,t), p]` |
| 292 `fPre2` | `f ↦ (winPlans v (f+1) t).map …` | `[(v,t), f]` |
| 293 `fWtopPlans` | `CT.wtopPlans` | `[v, t]` |
| 294 `fCandFn` | `c ↦ N ∪ c.toFinset` (context `N`) | `[N, c]` |
| 295 `fChainCands` | `CT.chainCands` | `[S, N]` |
| 296 `fPairCh` | `M ↦ (chain, M)` (context `chain`) | `[chain, M]` |
| 297 `fSubOf` | `X ↦ decide (X ⊆ bound)` (context `bound`) | `[bound, X]` |
| 298 `fSel` | `X ↦ X ⊆ bound && (chain.isEmpty || X ⊂ bound)` (context `(bound, chain)`) | `[(bound,chain), X]` |
| 299 `fGoStep` | `X ↦ chainsGo cands fuel X (chain ++ [X])` (context `(cands, fuel, chain)`) | `[ctx, X]` |
| 300 `fChainsGo` | `CT.chainsGo` | `[cands, fuel, bound, chain]` |
| 301 `fAllChains` | `CT.allChains` | `[S, N]` |
| 302 `fPathStep` | `node X [X.card] [acc]` (`foldr` callee) | `[_, X, acc]` |
| 303 `fPathSubtree` | `CT.pathSubtree` | `[v, chain, M]` |
| 304 `fAttIn1` | first-type cut result of `attachPlans` (context `(br, cm, t)`) | `[ctx, f]` |
| 305 `fAttIn2` | second-type cut result | `[ctx, f]` |
| 306 `fAtt` | `cm ↦ …` (`flatMap` callee, context `(v, t)`) | `[(v,t), cm]` |
| 307 `fAttachPlans` | `CT.attachPlans` | `[v, N, t]` |
-/

namespace Lax689794Proofs.Fun

namespace E3B

open Lib1

theorem extA : E3A.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E3A.Δ_lt h; omega)

theorem Δ_topDirect : Δ fTopDirect = some topDirectTm := by simp [Δ, layerΔ_ge tbl (show 288 ≤ fTopDirect by decide)]; rfl

theorem Δ_pre1In : Δ fPre1In = some pre1InTm := by simp [Δ, layerΔ_ge tbl (show 288 ≤ fPre1In by decide)]; rfl

theorem Δ_pre1 : Δ fPre1 = some pre1Tm := by simp [Δ, layerΔ_ge tbl (show 288 ≤ fPre1 by decide)]; rfl

theorem Δ_pre2In : Δ fPre2In = some pre2InTm := by simp [Δ, layerΔ_ge tbl (show 288 ≤ fPre2In by decide)]; rfl

theorem Δ_pre2 : Δ fPre2 = some pre2Tm := by simp [Δ, layerΔ_ge tbl (show 288 ≤ fPre2 by decide)]; rfl

theorem Δ_wtopPlans : Δ fWtopPlans = some wtopPlansTm := by simp [Δ, layerΔ_ge tbl (show 288 ≤ fWtopPlans by decide)]; rfl

theorem ids_lt {B : ℕ} (h : 400 < B) :
    fTopDirect < B ∧ fPre1In < B ∧ fPre1 < B ∧ fPre2In < B ∧ fPre2 < B ∧ fWtopPlans < B ∧ fCandFn < B ∧
      fChainCands < B ∧ fPairCh < B ∧ fSubOf < B ∧ fSel < B ∧ fGoStep < B ∧ fChainsGo < B ∧ fAllChains < B ∧
      fPathStep < B ∧ fPathSubtree < B ∧ fAttIn1 < B ∧ fAttIn2 < B ∧ fAtt < B ∧ fAttachPlans < B := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Nat.lt_of_le_of_lt (by decide) h

end E3B

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3DefsC` -/

/-!
# E3 (layer C): `introKids`, `introPlans`, `maxEntry`, `introC` — the terms (ids `320 …`)

| id | function | arguments |
|---|---|---|
| 320 `fSubN` | `p ↦ decide (N ⊆ p.2.2)` (`filter` callee, context `N`) | `[N, p]` |
| 321 `fMk1` | `p ↦ ([], p.1, p.2.1)` (`map` callee) | `[_, p]` |
| 322 `fMk2` | `p ↦ ([], p.1, p.2)` (`map` callee) | `[_, p]` |
| 323 `fKid` | `r ↦ (pre.length :: r.1, r.2.1, node S y (pre ++ r.2.2 :: post))` (context `(pre.length, S, y, pre, post)`) | `[ctx, r]` |
| 324 `fIntroKids` | `CT.introKids` | `[v, N, S, y, pre, ks]` |
| 325 `fIntroPlans` | `CT.introPlans` | `[v, N, t]` |
| 326 `fMaxL` | `l.foldr max 0` | `[l]` |
| 327 `fMaxEntryL` | `CT.maxEntryL` | `[ks]` |
| 328 `fMaxEntry` | `CT.maxEntry` | `[c]` |
| 329 `fNormOf` | `r ↦ norm r.2.2` (`map` callee; calls the id `fNormId = 166` of `E2`) | `[_, r]` |
| 330 `fLeKC` | `c ↦ decide (c.maxEntry ≤ kmax)` (`filter` callee, context `kmax`) | `[kmax, c]` |
| 331 `fIntroC` | `CT.introC` | `[kmax, v, N, t]` |
| 332 `fIntroCUn` | `CT.introC` on the packed argument `(kmax, v, N, t)` | `[p]` |

The id of `CT.norm` in the table of E2 is `fNormId = 166` (`E2.fNorm`).
-/

/-! ### `Lax689794Proofs.Fun.E3Util` -/

section

/-!
# E3: small utilities (size / `mx` facts about the data the enumerations manipulate)
-/

namespace Lax689794Proofs.Fun

open ToVal Lax689794Proofs.Chars

theorem mx_le_of_sublist {l l' : List ℕ} (h : l.Sublist l') : mx l ≤ mx l' := by
  rw [mx_list_le]
  intro a ha
  exact mx_le_of_mem (h.subset ha)

theorem mx_take_le (n : ℕ) (l : List ℕ) : mx (l.take n) ≤ mx l := mx_le_of_sublist (List.take_sublist _ _)

theorem mx_drop_le (n : ℕ) (l : List ℕ) : mx (l.drop n) ≤ mx l := mx_le_of_sublist (List.drop_sublist _ _)

/-- the pieces of a well-bounded characteristic node -/
theorem ct_node_facts {U : ℕ} {S : Finset ℕ} {y : List ℕ} {ks : List CT}
    (hU : sz (CT.node S y ks) ≤ U) (hM : mx (CT.node S y ks) ≤ U) :
    S.card ≤ U ∧ y.length ≤ U ∧ sz ks + 1 ≤ U ∧ mx S ≤ U ∧ mx y ≤ U ∧ mx ks ≤ U ∧ sz S ≤ U ∧ sz y ≤ U := by
  rw [sz_ct_node] at hU
  rw [mx_ct_node] at hM
  have h1 := sz_finset S
  have h2 := sz_list_nat y
  have h3 := sz_pos ks
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem foldCost_le {α β : Type} (g : β → α → β) (cf : β → α → ℕ) (P : β → Prop) (c : ℕ) :
    ∀ (l : List α) (b : β), P b → (∀ b' a, P b' → a ∈ l → P (g b' a)) →
      (∀ b' a, P b' → a ∈ l → cf b' a ≤ c) → Lib1.foldCost g cf b l ≤ l.length * c := by
  intro l
  induction l with
  | nil => intro b _ _ _; simp [Lib1.foldCost]
  | cons a l ih =>
    intro b hb hstep hcf
    have h1 := hcf b a hb (List.mem_cons_self ..)
    have h2 := ih (g b a) (hstep b a hb (List.mem_cons_self ..))
      (fun b' x hb' hx => hstep b' x hb' (List.mem_cons_of_mem _ hx))
      (fun b' x hb' hx => hcf b' x hb' (List.mem_cons_of_mem _ hx))
    simp only [Lib1.foldCost, List.length_cons]
    nlinarith

theorem sum_map_le {α : Type} (f : α → ℕ) (c : ℕ) (l : List α) (h : ∀ a ∈ l, f a ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

/-- the arithmetic of one step of `kidChoices` -/
theorem kc_arith (m n a K Q : ℕ) (hK : 1 ≤ K) (hQ : 1000 ≤ Q) :
    60 + Q * m * (a + 1) + 32 * a + Q * n * (K + 1) + (a + 1) * (33 * K + 32) + 20 ≤
      Q * (m + n + 1) * ((a + 1) * K + 1) := by
  have hAK : a + 1 ≤ (a + 1) * K := Nat.le_mul_of_pos_right _ hK
  have s1 : Q * m * (a + 1) ≤ Q * m * ((a + 1) * K + 1) := Nat.mul_le_mul_left _ (by omega)
  have s2 : Q * n * (K + 1) ≤ Q * n * ((a + 1) * K + 1) := Nat.mul_le_mul_left _ (by nlinarith)
  have s3 : 32 * a + (a + 1) * (33 * K + 32) + 80 ≤ Q * ((a + 1) * K + 1) := by
    have : (a + 1) * (33 * K + 32) ≤ 65 * ((a + 1) * K) := by nlinarith
    nlinarith
  have e : Q * (m + n + 1) * ((a + 1) * K + 1) =
      Q * m * ((a + 1) * K + 1) + Q * n * ((a + 1) * K + 1) + Q * ((a + 1) * K + 1) := by ring
  omega

theorem flatMap_sum_le {α β : Type} (g : α → List β) (cf : α → ℕ) (C : ℕ) :
    ∀ (l : List α), (∀ a ∈ l, cf a + 10 * (g a).length + 20 ≤ C * (g a).length) →
      (l.map (fun a => cf a + 10 * (g a).length + 20)).sum ≤ C * (l.flatMap g).length
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a (List.mem_cons_self ..)
    have h2 := flatMap_sum_le g cf C l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
    nlinarith

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3MathA` -/

section

/-!
# E3: facts about `winPlans` / `kidChoices` used by the cost analysis

* every vertex set in the output is contained in `verts` of the input (so its cardinality is `≤ sz`);
* `card_verts_le_sz`;
* every combination has one entry per kid, and `kidChoices` is never empty;
* the `whole` part of `winPlans` is at least as long as `kidChoices`.
-/

namespace Lax689794Proofs.Fun

open ToVal Lax689794Proofs.Chars CT

theorem card_vertsL_le_sz : ∀ (ks : List CT), (∀ k ∈ ks, (verts k).card ≤ sz k) → (vertsL ks).card ≤ sz ks
  | [], _ => by simp [vertsL, sz_nil]
  | k :: ks, h => by
    have h1 := h k (by simp)
    have h2 := card_vertsL_le_sz ks (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    have := Finset.card_union_le (verts k) (vertsL ks)
    rw [sz_cons]; simp only [vertsL]; omega

theorem card_verts_le_sz (t : CT) : (verts t).card ≤ sz t := by
  induction t using CT.ind with
  | h S y ks ih =>
    have h1 := card_vertsL_le_sz ks ih
    have h2 := Finset.card_union_le S (vertsL ks)
    rw [sz_ct_node, sz_finset, verts_node]
    have := sz_pos y
    omega

theorem foldl_union_sub (V : Finset ℕ) :
    ∀ (combo : List (Option WPlan × CT × Finset ℕ)) (S : Finset ℕ), S ⊆ V → (∀ c ∈ combo, c.2.2 ⊆ V) →
      combo.foldl (fun a c => a ∪ c.2.2) S ⊆ V
  | [], S, hS, _ => by simpa using hS
  | c :: combo, S, hS, h => by
    simp only [List.foldl_cons]
    exact foldl_union_sub V combo _ (Finset.union_subset hS (h c (by simp)))
      (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

mutual
theorem winPlans_sub (v : ℕ) : ∀ (lo : ℕ) (t : CT), ∀ x ∈ winPlans v lo t, x.2.2 ⊆ t.verts
  | lo, node S y ks, x, hx => by
    simp only [winPlans, List.mem_append, List.mem_map] at hx
    have hS : S ⊆ (node S y ks).verts := subset_verts (node S y ks)
    rcases hx with (⟨f, _, rfl⟩ | ⟨f, _, rfl⟩) | ⟨combo, hcombo, rfl⟩
    · exact hS
    · exact hS
    · have := kidChoices_sub v ks combo hcombo
      refine foldl_union_sub _ combo S hS (fun c hc => ?_)
      exact fun w hw => mem_verts_node.2 (Or.inr (by
        have := (mem_vertsL.1 (this c hc hw)); exact this))
theorem kidChoices_sub (v : ℕ) : ∀ (ks : List CT), ∀ combo ∈ kidChoices v ks, ∀ c ∈ combo, c.2.2 ⊆ vertsL ks
  | [], combo, h, c, hc => by
    simp only [kidChoices, List.mem_singleton] at h; subst h; simp at hc
  | k :: ks, combo, h, c, hc => by
    simp only [kidChoices, List.mem_flatMap, List.mem_map] at h
    obtain ⟨o, ho, combo', hcombo', rfl⟩ := h
    have ih := kidChoices_sub v ks combo' hcombo'
    rcases List.mem_cons.1 hc with rfl | hc
    · rcases List.mem_cons.1 ho with rfl | ho
      · intro w hw; simp at hw
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho
        have := winPlans_sub v 0 k p hp
        intro w hw
        simp only [vertsL, Finset.mem_union]
        exact Or.inl (this hw)
    · intro w hw
      simp only [vertsL, Finset.mem_union]
      exact Or.inr (ih c hc hw)
end

theorem kidChoices_combo_length (v : ℕ) : ∀ (ks : List CT), ∀ combo ∈ kidChoices v ks, combo.length = ks.length
  | [], combo, h => by simp only [kidChoices, List.mem_singleton] at h; subst h; simp
  | k :: ks, combo, h => by
    simp only [kidChoices, List.mem_flatMap, List.mem_map] at h
    obtain ⟨o, ho, combo', hcombo', rfl⟩ := h
    simp [kidChoices_combo_length v ks combo' hcombo']

theorem kidChoices_length_pos (v : ℕ) : ∀ (ks : List CT), 1 ≤ (kidChoices v ks).length
  | [] => by simp [kidChoices]
  | k :: ks => by
    have := kidChoices_length_pos v ks
    simp only [kidChoices, List.length_flatMap]
    have h1 : (kidChoices v ks).length ≤ (List.map (fun o => (List.map (fun x => o :: x) (kidChoices v ks)).length) ((none, k, (∅ : Finset ℕ)) :: List.map (fun p => (some p.1, p.2.1, p.2.2)) (winPlans v 0 k))).sum := by
      simp only [List.map_cons, List.sum_cons, List.length_map]; omega
    omega

theorem kidChoices_le_winPlans (v lo : ℕ) (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    (kidChoices v ks).length ≤ (winPlans v lo (node S y ks)).length := by
  simp only [winPlans, List.length_append, List.length_map]; omega

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3A1` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E3A

open ToVal Lib1 Lax689794Proofs.Chars

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem plus1_runs : ∀ (y : List ℕ), mx y + 2 < B →
    Runs Δ' B fPlus1 [toVal y] (toVal (CT.plus1 y)) (12 * y.length + 6) := by
  intro y
  induction y with
  | nil =>
    intro _
    refine Runs.mk (hΔ _ _ Δ_plus1) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp [CT.plus1]
  | cons a l ih =>
    intro hB
    have hm : mx l + 2 < B := by simp only [mx_cons, mx_nat] at hB; omega
    have ha : a + 1 < B := by simp only [mx_cons, mx_nat] at hB; omega
    have ih := ih hm
    refine Runs.mk (hΔ _ _ Δ_plus1) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply EvLe.add; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
       (on_goal 9 => apply Runs.evle ?hargs36587_11 ?hrun36587_11);
       (on_goal 12 => apply EvLL.cons); (on_goal 10 => apply EvLe.snd);
       (on_goal 10 => apply EvLe.var); (on_goal 12 => exact EvLL.nil); (on_goal 10 => rfl);
       (on_goal 10 => assumption); rfl; omega; rfl; omega; rfl)
    · simp [CT.plus1]; omega

theorem rangeP_runs : ∀ (n lo : ℕ), lo + n + 2 < B →
    Runs Δ' B fRangeP [toVal lo, toVal n] (toVal (List.range' lo n)) (14 * n + 6) := by
  intro n
  induction n with
  | zero =>
    intro lo _
    refine Runs.mk (hΔ _ _ Δ_rangeP) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl;
       rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | succ n ih =>
    intro lo hB
    have ih := ih (lo + 1) (by omega)
    refine Runs.mk (hΔ _ _ Δ_rangeP) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl;
       rfl; rfl; apply EvLe.cons; apply EvLe.var;
       (on_goal 2 => apply Runs.evle ?hargs37043_11 ?hrun37043_11);
       (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.add);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.lit);
       (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.sub);
       (on_goal 10 => apply EvLe.var); (on_goal 11 => apply EvLe.lit);
       (on_goal 16 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => omega);
       (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => rfl);
       (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption);
       rfl)
    · simp; omega

theorem x1 : Lib1.Δ ⊑ Δ' := Ext.trans Lib.ext1 (Ext.trans extLib hΔ)

theorem x3 : Lib3.Δ ⊑ Δ' := Ext.trans Lib.ext3 (Ext.trans extLib hΔ)

theorem ends1_runs (U v lo f : ℕ) (S : Finset ℕ) (y : List ℕ) (ks : List CT)
    (hU : sz (CT.node S y ks) ≤ U) (hM : mx (CT.node S y ks) ≤ U) (hv : v ≤ U) (hlo : lo ≤ U) (hf : f ≤ U)
    (hB : 4 * U + 400 < B) :
    Runs Δ' B fEnds1 [toVal (v, lo, CT.node S y ks), toVal f]
      (toVal (CT.WPlan.endAt (CT.Cut.t1 f), CT.node (insert v S) (CT.plus1 ((y.take (f + 1)).drop lo)) [CT.node S (y.drop f) ks], S))
      (400 * (U + 1)) := by
  have h1 := Lib3.insert_runs (x3 hΔ) B v S
  have h2 := take_runs (x1 hΔ) B (f + 1) y (by omega)
  have h3 := drop_runs (x1 hΔ) B lo (y.take (f + 1)) (by omega)
  have h4 := drop_runs (x1 hΔ) B f y (by omega)
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩ := ct_node_facts hU hM
  have h5 := plus1_runs hΔ B ((y.take (f + 1)).drop lo)
    (by have := mx_drop_le lo (y.take (f + 1)); have := mx_take_le (f + 1) y; omega)
  have h6 : ((y.take (f + 1)).drop lo).length ≤ U := by simp only [List.length_drop, List.length_take]; omega
  have h7 : min lo (y.take (f + 1)).length ≤ U := by omega
  have h8 : min f y.length ≤ U := by omega
  have h9 : min (f + 1) y.length ≤ U := by omega
  refine Runs.mk (hΔ _ _ Δ_ends1) ?_
  simp only [toVal_pair, CT.WPlan.endAt, toVal_wp_endAt, toVal_cut_t1, toVal_ct, toVal_cons, toVal_nil]
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
     (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLe.var); (on_goal 6 => apply EvLe.cons);
     (on_goal 6 => apply EvLe.cons); (on_goal 6 => apply Runs.evle ?hargs38534_8 ?hrun38534_8);
     (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.fst); (on_goal 7 => apply EvLe.var);
     (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.fst); (on_goal 9 => apply EvLe.snd);
     (on_goal 9 => apply EvLe.snd); (on_goal 9 => apply EvLe.var); (on_goal 13 => exact EvLL.nil);
     (on_goal 7 => rfl); (on_goal 7 => rfl); (on_goal 7 => assumption);
     (on_goal 6 => apply EvLe.cons); (on_goal 6 => apply Runs.evle ?hargs38534_22 ?hrun38534_22);
     (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply Runs.evle ?hargs38534_24 ?hrun38534_24);
     (on_goal 11 => apply EvLL.cons); (on_goal 9 => apply EvLe.fst);
     (on_goal 9 => apply EvLe.snd); (on_goal 9 => apply EvLe.var);
     (on_goal 12 => apply EvLL.cons);
     (on_goal 12 => apply Runs.evle ?hargs38534_30 ?hrun38534_30);
     (on_goal 16 => apply EvLL.cons); (on_goal 14 => apply EvLe.add);
     (on_goal 14 => apply EvLe.var); (on_goal 15 => apply EvLe.lit);
     (on_goal 21 => apply EvLL.cons); (on_goal 21 => apply EvLe.fst);
     (on_goal 21 => apply EvLe.snd); (on_goal 21 => apply EvLe.snd);
     (on_goal 21 => apply EvLe.snd); (on_goal 21 => apply EvLe.var);
     (on_goal 26 => exact EvLL.nil); (on_goal 14 => rfl); (on_goal 14 => omega);
     (on_goal 14 => rfl); (on_goal 14 => omega); (on_goal 14 => rfl); (on_goal 14 => rfl);
     (on_goal 14 => assumption); (on_goal 12 => exact EvLL.nil); (on_goal 9 => rfl);
     (on_goal 9 => assumption); (on_goal 7 => exact EvLL.nil); (on_goal 7 => assumption);
     (on_goal 6 => apply EvLe.cons); (on_goal 6 => apply EvLe.cons);
     (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.snd);
     (on_goal 6 => apply EvLe.var); (on_goal 10 => apply EvLe.cons);
     (on_goal 10 => apply Runs.evle ?hargs38534_61 ?hrun38534_61);
     (on_goal 13 => apply EvLL.cons); (on_goal 11 => apply EvLe.var);
     (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.fst);
     (on_goal 12 => apply EvLe.snd); (on_goal 12 => apply EvLe.snd);
     (on_goal 12 => apply EvLe.snd); (on_goal 12 => apply EvLe.var);
     (on_goal 17 => exact EvLL.nil); (on_goal 11 => rfl); (on_goal 11 => rfl);
     (on_goal 11 => assumption); (on_goal 10 => apply EvLe.snd); (on_goal 10 => apply EvLe.snd);
     (on_goal 10 => apply EvLe.snd); (on_goal 10 => apply EvLe.snd);
     (on_goal 10 => apply EvLe.var); (on_goal 15 => apply EvLe.lit);
     (on_goal 17 => apply EvLe.fst); (on_goal 17 => apply EvLe.snd);
     (on_goal 17 => apply EvLe.snd); (on_goal 17 => apply EvLe.var); omega; rfl; omega; rfl; rfl;
     rfl; rfl; omega; rfl; rfl)
  · omega

theorem ends2_runs (U v lo f : ℕ) (S : Finset ℕ) (y : List ℕ) (ks : List CT)
    (hU : sz (CT.node S y ks) ≤ U) (hM : mx (CT.node S y ks) ≤ U) (hv : v ≤ U) (hlo : lo ≤ U) (hf : f ≤ U)
    (hB : 4 * U + 400 < B) :
    Runs Δ' B fEnds2 [toVal (v, lo, CT.node S y ks), toVal f]
      (toVal (CT.WPlan.endAt (CT.Cut.t2 f), CT.node (insert v S) (CT.plus1 ((y.take (f + 1)).drop lo)) [CT.node S (y.drop (f + 1)) ks], S))
      (400 * (U + 1)) := by
  have h1 := Lib3.insert_runs (x3 hΔ) B v S
  have h2 := take_runs (x1 hΔ) B (f + 1) y (by omega)
  have h3 := drop_runs (x1 hΔ) B lo (y.take (f + 1)) (by omega)
  have h4 := drop_runs (x1 hΔ) B (f + 1) y (by omega)
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩ := ct_node_facts hU hM
  have h5 := plus1_runs hΔ B ((y.take (f + 1)).drop lo)
    (by have := mx_drop_le lo (y.take (f + 1)); have := mx_take_le (f + 1) y; omega)
  have h6 : ((y.take (f + 1)).drop lo).length ≤ U := by simp only [List.length_drop, List.length_take]; omega
  have h7 : min lo (y.take (f + 1)).length ≤ U := by omega
  have h8 : min (f + 1) y.length ≤ U := by omega
  refine Runs.mk (hΔ _ _ Δ_ends2) ?_
  simp only [toVal_pair, CT.WPlan.endAt, toVal_wp_endAt, toVal_cut_t2, toVal_ct, toVal_cons, toVal_nil]
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
     (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLe.var); (on_goal 6 => apply EvLe.cons);
     (on_goal 6 => apply EvLe.cons); (on_goal 6 => apply Runs.evle ?hargs39835_8 ?hrun39835_8);
     (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.fst); (on_goal 7 => apply EvLe.var);
     (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.fst); (on_goal 9 => apply EvLe.snd);
     (on_goal 9 => apply EvLe.snd); (on_goal 9 => apply EvLe.var); (on_goal 13 => exact EvLL.nil);
     (on_goal 7 => rfl); (on_goal 7 => rfl); (on_goal 7 => assumption);
     (on_goal 6 => apply EvLe.cons); (on_goal 6 => apply Runs.evle ?hargs39835_22 ?hrun39835_22);
     (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply Runs.evle ?hargs39835_24 ?hrun39835_24);
     (on_goal 11 => apply EvLL.cons); (on_goal 9 => apply EvLe.fst);
     (on_goal 9 => apply EvLe.snd); (on_goal 9 => apply EvLe.var);
     (on_goal 12 => apply EvLL.cons);
     (on_goal 12 => apply Runs.evle ?hargs39835_30 ?hrun39835_30);
     (on_goal 16 => apply EvLL.cons); (on_goal 14 => apply EvLe.add);
     (on_goal 14 => apply EvLe.var); (on_goal 15 => apply EvLe.lit);
     (on_goal 21 => apply EvLL.cons); (on_goal 21 => apply EvLe.fst);
     (on_goal 21 => apply EvLe.snd); (on_goal 21 => apply EvLe.snd);
     (on_goal 21 => apply EvLe.snd); (on_goal 21 => apply EvLe.var);
     (on_goal 26 => exact EvLL.nil); (on_goal 14 => rfl); (on_goal 14 => omega);
     (on_goal 14 => rfl); (on_goal 14 => omega); (on_goal 14 => rfl); (on_goal 14 => rfl);
     (on_goal 14 => assumption); (on_goal 12 => exact EvLL.nil); (on_goal 9 => rfl);
     (on_goal 9 => assumption); (on_goal 7 => exact EvLL.nil); (on_goal 7 => assumption);
     (on_goal 6 => apply EvLe.cons); (on_goal 6 => apply EvLe.cons);
     (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.snd);
     (on_goal 6 => apply EvLe.var); (on_goal 10 => apply EvLe.cons);
     (on_goal 10 => apply Runs.evle ?hargs39835_61 ?hrun39835_61);
     (on_goal 13 => apply EvLL.cons); (on_goal 11 => apply EvLe.add);
     (on_goal 11 => apply EvLe.var); (on_goal 12 => apply EvLe.lit);
     (on_goal 18 => apply EvLL.cons); (on_goal 18 => apply EvLe.fst);
     (on_goal 18 => apply EvLe.snd); (on_goal 18 => apply EvLe.snd);
     (on_goal 18 => apply EvLe.snd); (on_goal 18 => apply EvLe.var);
     (on_goal 23 => exact EvLL.nil); (on_goal 11 => rfl); (on_goal 11 => omega);
     (on_goal 11 => rfl); (on_goal 11 => omega); (on_goal 11 => rfl); (on_goal 11 => rfl);
     (on_goal 11 => assumption); (on_goal 10 => apply EvLe.snd); (on_goal 10 => apply EvLe.snd);
     (on_goal 10 => apply EvLe.snd); (on_goal 10 => apply EvLe.snd);
     (on_goal 10 => apply EvLe.var); (on_goal 15 => apply EvLe.lit);
     (on_goal 17 => apply EvLe.fst); (on_goal 17 => apply EvLe.snd);
     (on_goal 17 => apply EvLe.snd); (on_goal 17 => apply EvLe.var); omega; rfl; omega; rfl; rfl;
     rfl; rfl; omega; rfl; rfl)
  · omega

theorem fstF_runs (o : Option CT.WPlan) (c : CT) (s : Finset ℕ) :
    Runs Δ' B fFstF [Val.nat 0, toVal (o, c, s)] (toVal o) 2 := by
  refine Runs.mk (hΔ _ _ Δ_fstF) ?_
  simp only [toVal_pair]
  apply EvLe.mono
  · (apply EvLe.fst; apply EvLe.var; rfl)
  · omega

theorem sndFstF_runs (o : Option CT.WPlan) (c : CT) (s : Finset ℕ) :
    Runs Δ' B fSndFstF [Val.nat 0, toVal (o, c, s)] (toVal c) 3 := by
  refine Runs.mk (hΔ _ _ Δ_sndFstF) ?_
  simp only [toVal_pair]
  apply EvLe.mono
  · (apply EvLe.fst; apply EvLe.snd; apply EvLe.var; rfl)
  · omega

theorem unionStep_runs (acc : Finset ℕ) (o : Option CT.WPlan) (c : CT) (s : Finset ℕ) :
    Runs Δ' B fUnionStep [Val.nat 0, toVal acc, toVal (o, c, s)] (toVal (acc ∪ s)) (60 * (acc.card + s.card) + 40) := by
  have h1 := Lib3.union_runs (x3 hΔ) B acc s
  refine Runs.mk (hΔ _ _ Δ_unionStep) ?_
  simp only [toVal_pair]
  apply EvLe.mono
  · (apply Runs.evle ?hargs40677_0 ?hrun40677_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.snd);
     (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var); (on_goal 6 => exact EvLL.nil);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · omega

theorem whole_runs (U v lo : ℕ) (S : Finset ℕ) (y : List ℕ) (ks : List CT) (V : Finset ℕ)
    (combo : List (Option CT.WPlan × CT × Finset ℕ))
    (hU : sz (CT.node S y ks) ≤ U) (hM : mx (CT.node S y ks) ≤ U) (hv : v ≤ U) (hlo : lo ≤ U)
    (hV : V.card ≤ U) (hSV : S ⊆ V) (hc : ∀ c ∈ combo, c.2.2 ⊆ V) (hlen : combo.length ≤ U)
    (hB : 4 * U + 400 < B) :
    Runs Δ' B fWhole [toVal (v, lo, CT.node S y ks), toVal combo]
      (toVal (CT.WPlan.whole (combo.map (·.1)), CT.node (insert v S) (CT.plus1 (y.drop lo)) (combo.map (·.2.1)),
        combo.foldl (fun a c => a ∪ c.2.2) S))
      (400 * (U + 1) * (U + 1)) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩ := ct_node_facts hU hM
  have h1 := Lib3.insert_runs (x3 hΔ) B v S
  have h3 := drop_runs (x1 hΔ) B lo y (by omega)
  have h5 := plus1_runs hΔ B (y.drop lo) (by have := mx_drop_le lo y; omega)
  have h6 : (y.drop lo).length ≤ U := by simp only [List.length_drop]; omega
  have h7 : min lo y.length ≤ U := by omega
  have hm1 := map_runs (x1 hΔ) B fFstF (Val.nat 0) (fun x : Option CT.WPlan × CT × Finset ℕ => x.1) (fun _ => 2)
    combo (fun a _ => by obtain ⟨o, c, s⟩ := a; exact fstF_runs hΔ B o c s)
  have hm2 := map_runs (x1 hΔ) B fSndFstF (Val.nat 0) (fun x : Option CT.WPlan × CT × Finset ℕ => x.2.1) (fun _ => 3)
    combo (fun a _ => by obtain ⟨o, c, s⟩ := a; exact sndFstF_runs hΔ B o c s)
  have hfold := foldl_runs (x1 hΔ) B fUnionStep (Val.nat 0)
    (fun (a : Finset ℕ) (c : Option CT.WPlan × CT × Finset ℕ) => a ∪ c.2.2)
    (fun (a : Finset ℕ) (c : Option CT.WPlan × CT × Finset ℕ) => 60 * (a.card + c.2.2.card) + 40)
    (fun b => b ⊆ V) S combo hSV
    (fun b' a hb ha => Finset.union_subset hb (hc a ha))
    (fun b' a hb ha => by obtain ⟨o, c, s⟩ := a; exact unionStep_runs hΔ B b' o c s)
  have hfc := foldCost_le (fun (a : Finset ℕ) (c : Option CT.WPlan × CT × Finset ℕ) => a ∪ c.2.2)
    (fun (a : Finset ℕ) (c : Option CT.WPlan × CT × Finset ℕ) => 60 * (a.card + c.2.2.card) + 40)
    (fun b => b ⊆ V) (120 * U + 40) combo S hSV
    (fun b' a hb ha => Finset.union_subset hb (hc a ha))
    (fun b' a hb ha => by
      have h1 := Finset.card_le_card hb
      have h2 := Finset.card_le_card (hc a ha)
      show 60 * (b'.card + a.2.2.card) + 40 ≤ 120 * U + 40
      omega)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hm1 hm2
  have hid := ids_lt (B := B) (by omega)
  refine Runs.mk (hΔ _ _ Δ_whole) ?_
  simp only [toVal_pair, CT.WPlan.whole, toVal_wp_whole, toVal_ct, toVal_cons, toVal_nil]
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.cons; apply EvLe.lit;
     (on_goal 3 => apply Runs.evle ?hargs43331_3 ?hrun43331_3); (on_goal 6 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.lit); (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.lit);
     (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.var); (on_goal 9 => exact EvLL.nil);
     (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => omega); (on_goal 4 => rfl);
     (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 3 => apply EvLe.cons);
     (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply Runs.evle ?hargs43331_19 ?hrun43331_19);
     (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
     (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.snd);
     (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var); (on_goal 10 => exact EvLL.nil);
     (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption);
     (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply Runs.evle ?hargs43331_33 ?hrun43331_33);
     (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply Runs.evle ?hargs43331_35 ?hrun43331_35);
     (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.snd);
     (on_goal 6 => apply EvLe.var); (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.fst);
     (on_goal 9 => apply EvLe.snd); (on_goal 9 => apply EvLe.snd); (on_goal 9 => apply EvLe.snd);
     (on_goal 9 => apply EvLe.var); (on_goal 14 => exact EvLL.nil); (on_goal 6 => rfl);
     (on_goal 6 => rfl); (on_goal 6 => assumption); (on_goal 4 => exact EvLL.nil);
     (on_goal 4 => assumption); (on_goal 3 => apply Runs.evle ?hargs43331_52 ?hrun43331_52);
     (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.lit);
     (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.lit);
     (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.var); (on_goal 9 => exact EvLL.nil);
     (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => omega); (on_goal 4 => rfl);
     (on_goal 4 => rfl); (on_goal 4 => assumption);
     (on_goal 3 => apply Runs.evle ?hargs43331_66 ?hrun43331_66); (on_goal 6 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.lit); (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.lit);
     (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.fst); (on_goal 8 => apply EvLe.snd);
     (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.var);
     (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.var);
     (on_goal 13 => exact EvLL.nil); (on_goal 4 => omega); (on_goal 4 => rfl);
     (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => rfl);
     (on_goal 4 => assumption); omega; rfl)
  · have e1 : combo.length * (120 * U + 40) ≤ U * (120 * U + 40) := Nat.mul_le_mul_right _ hlen
    have e2 : U * (120 * U + 40) + 900 * U + 500 ≤ 400 * (U + 1) * (U + 1) := by nlinarith
    omega

theorem someF_runs (c : CT) (s : Finset ℕ) (p : CT.WPlan) (hB : 1 < B) :
    Runs Δ' B fSomeF [Val.nat 0, toVal (p, c, s)] (toVal ((some p, c, s) : Option CT.WPlan × CT × Finset ℕ)) 12 := by
  refine Runs.mk (hΔ _ _ Δ_someF) ?_
  simp only [toVal_pair, toVal_some]
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.fst);
     (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLe.cons); (on_goal 5 => apply EvLe.fst);
     (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.var); (on_goal 8 => apply EvLe.snd);
     (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.var); omega; rfl; rfl; rfl; rfl)
  · omega

theorem consF_runs {α : Type} [ToVal α] (o : α) (x : List α) :
    Runs Δ' B fConsF [toVal o, toVal x] (toVal (o :: x)) 3 := by
  refine Runs.mk (hΔ _ _ Δ_consF) ?_
  simp only [toVal_cons]
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl)
  · omega

theorem kcLam_runs {α : Type} [ToVal α] (o : α) (kc : List (List α)) (hB : 300 < B) :
    Runs Δ' B fKcLam [toVal kc, toVal o] (toVal (kc.map (o :: ·))) (23 * kc.length + 12) := by
  have hm := map_runs (x1 hΔ) B fConsF (toVal o) (fun x : List α => o :: x) (fun _ => 3) kc
    (fun a _ => consF_runs hΔ B o a)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hm
  have hid := ids_lt (B := B) (by omega)
  refine Runs.mk (hΔ _ _ Δ_kcLam) ?_
  apply EvLe.mono
  · (apply Runs.evle ?hargs44566_0 ?hrun44566_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var); (on_goal 6 => exact EvLL.nil);
     (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · omega

end proofs

end E3A

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3A2` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E3A

open ToVal Lib1 Lax689794Proofs.Chars CT

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

mutual
theorem winPlans_runs_rec (U Q : ℕ) (hQ : 1000 * (U + 1) * (U + 1) ≤ Q) (v lo : ℕ) (hv : v ≤ U) (hlo : lo ≤ U) :
    ∀ (t : CT), sz t ≤ U → mx t ≤ U → 10 * U + 400 < B →
      Runs Δ' B fWinPlans [toVal v, toVal lo, toVal t] (toVal (winPlans v lo t))
        (Q * (3 * CT.count t - 1) * ((winPlans v lo t).length + 1))
  | CT.node S y ks, hU, hM, hB => by
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩ := ct_node_facts hU hM
    have hkc := kidChoices_runs_rec U Q hQ v hv ks (by omega) (by omega) hB
    have hQ1 : 1000 ≤ Q := by nlinarith
    have hid := ids_lt (B := B) (by omega)
    have hlen := length_runs (x1 hΔ) B y (by omega)
    have hr1 := rangeP_runs hΔ B (y.length - lo) lo (by omega)
    have hr2 := rangeP_runs hΔ B (y.length - 1 - lo) lo (by omega)
    have hm1 := map_runs (x1 hΔ) B fEnds1 (toVal (v, lo, CT.node S y ks))
      (fun f : ℕ => ((CT.WPlan.endAt (CT.Cut.t1 f), CT.node (insert v S) (CT.plus1 ((y.take (f + 1)).drop lo)) [CT.node S (y.drop f) ks], S) : CT.WPlan × CT × Finset ℕ))
      (fun _ => 400 * (U + 1)) (List.range' lo (y.length - lo))
      (fun f hf => by
        rw [List.mem_range'_1] at hf
        exact ends1_runs hΔ B U v lo f S y ks hU hM hv hlo (by omega) (by omega))
    have hm2 := map_runs (x1 hΔ) B fEnds2 (toVal (v, lo, CT.node S y ks))
      (fun f : ℕ => ((CT.WPlan.endAt (CT.Cut.t2 f), CT.node (insert v S) (CT.plus1 ((y.take (f + 1)).drop lo)) [CT.node S (y.drop (f + 1)) ks], S) : CT.WPlan × CT × Finset ℕ))
      (fun _ => 400 * (U + 1)) (List.range' lo (y.length - 1 - lo))
      (fun f hf => by
        rw [List.mem_range'_1] at hf
        exact ends2_runs hΔ B U v lo f S y ks hU hM hv hlo (by omega) (by omega))
    have hV : (CT.node S y ks).verts.card ≤ U := le_trans (card_verts_le_sz _) hU
    have hSV : S ⊆ (CT.node S y ks).verts := CT.subset_verts (CT.node S y ks)
    have hm3 := map_runs (x1 hΔ) B fWhole (toVal (v, lo, CT.node S y ks))
      (fun combo : List (Option CT.WPlan × CT × Finset ℕ) => ((CT.WPlan.whole (combo.map (·.1)), CT.node (insert v S) (CT.plus1 (y.drop lo)) (combo.map (·.2.1)),
        combo.foldl (fun a c => a ∪ c.2.2) S) : CT.WPlan × CT × Finset ℕ))
      (fun _ => 400 * (U + 1) * (U + 1)) (kidChoices v ks)
      (fun combo hc => whole_runs hΔ B U v lo S y ks (CT.node S y ks).verts combo hU hM hv hlo hV hSV
        (fun c hc' w hw => CT.mem_verts_node.2 (Or.inr (CT.mem_vertsL.1 (kidChoices_sub v ks combo hc c hc' hw))))
        (by rw [kidChoices_combo_length v ks combo hc]; exact le_trans (length_le_sz ks) (by omega)) (by omega))
    simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hm1 hm2 hm3
    have ha1 := append_runs (x1 hΔ) B
      (List.map (fun f : ℕ => ((CT.WPlan.endAt (CT.Cut.t1 f), CT.node (insert v S) (CT.plus1 ((y.take (f + 1)).drop lo)) [CT.node S (y.drop f) ks], S) : CT.WPlan × CT × Finset ℕ)) (List.range' lo (y.length - lo)))
      (List.map (fun f : ℕ => ((CT.WPlan.endAt (CT.Cut.t2 f), CT.node (insert v S) (CT.plus1 ((y.take (f + 1)).drop lo)) [CT.node S (y.drop (f + 1)) ks], S) : CT.WPlan × CT × Finset ℕ)) (List.range' lo (y.length - 1 - lo)))
    have ha2 := append_runs (x1 hΔ) B
      (List.map (fun f : ℕ => ((CT.WPlan.endAt (CT.Cut.t1 f), CT.node (insert v S) (CT.plus1 ((y.take (f + 1)).drop lo)) [CT.node S (y.drop f) ks], S) : CT.WPlan × CT × Finset ℕ)) (List.range' lo (y.length - lo)) ++
       List.map (fun f : ℕ => ((CT.WPlan.endAt (CT.Cut.t2 f), CT.node (insert v S) (CT.plus1 ((y.take (f + 1)).drop lo)) [CT.node S (y.drop (f + 1)) ks], S) : CT.WPlan × CT × Finset ℕ)) (List.range' lo (y.length - 1 - lo)))
      (List.map (fun combo : List (Option CT.WPlan × CT × Finset ℕ) => ((CT.WPlan.whole (combo.map (·.1)), CT.node (insert v S) (CT.plus1 (y.drop lo)) (combo.map (·.2.1)),
        combo.foldl (fun a c => a ∪ c.2.2) S) : CT.WPlan × CT × Finset ℕ)) (kidChoices v ks))
    have hshow : winPlans v lo (CT.node S y ks) =
        List.map (fun f : ℕ => ((CT.WPlan.endAt (CT.Cut.t1 f), CT.node (insert v S) (CT.plus1 ((y.take (f + 1)).drop lo)) [CT.node S (y.drop f) ks], S) : CT.WPlan × CT × Finset ℕ)) (List.range' lo (y.length - lo)) ++
        List.map (fun f : ℕ => ((CT.WPlan.endAt (CT.Cut.t2 f), CT.node (insert v S) (CT.plus1 ((y.take (f + 1)).drop lo)) [CT.node S (y.drop (f + 1)) ks], S) : CT.WPlan × CT × Finset ℕ)) (List.range' lo (y.length - 1 - lo)) ++
        List.map (fun combo : List (Option CT.WPlan × CT × Finset ℕ) => ((CT.WPlan.whole (combo.map (·.1)), CT.node (insert v S) (CT.plus1 (y.drop lo)) (combo.map (·.2.1)),
          combo.foldl (fun a c => a ∪ c.2.2) S) : CT.WPlan × CT × Finset ℕ)) (kidChoices v ks) := rfl
    rw [hshow]
    simp only [toVal_pair, toVal_ct] at hm1 hm2 hm3
    refine Runs.mk (hΔ _ _ Δ_winPlans) ?_
    simp only [toVal_ct]
    apply EvLe.mono
    · apply EvLe.letE
      · (apply EvLe.cons; apply EvLe.var; (on_goal 2 => apply EvLe.cons);
         (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLe.var); rfl; rfl; rfl)
      · (apply Runs.evle ?hargs49923_0 ?hrun49923_0; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply Runs.evle ?hargs49923_2 ?hrun49923_2);
         (on_goal 6 => apply EvLL.cons);
         (on_goal 4 => apply Runs.evle ?hargs49923_4 ?hrun49923_4);
         (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.lit);
         (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
         (on_goal 9 => apply EvLL.cons);
         (on_goal 9 => apply Runs.evle ?hargs49923_10 ?hrun49923_10);
         (on_goal 13 => apply EvLL.cons); (on_goal 11 => apply EvLe.var);
         (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.sub);
         (on_goal 12 => apply Runs.evle ?hargs49923_15 ?hrun49923_15);
         (on_goal 16 => apply EvLL.cons); (on_goal 14 => apply EvLe.fst);
         (on_goal 14 => apply EvLe.snd); (on_goal 14 => apply EvLe.var);
         (on_goal 17 => exact EvLL.nil); (on_goal 14 => rfl); (on_goal 14 => assumption);
         (on_goal 12 => apply EvLe.var); (on_goal 15 => exact EvLL.nil); (on_goal 11 => rfl);
         (on_goal 11 => rfl); (on_goal 11 => rfl); (on_goal 11 => assumption);
         (on_goal 9 => exact EvLL.nil); (on_goal 6 => omega); (on_goal 6 => rfl);
         (on_goal 6 => rfl); (on_goal 6 => assumption); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply Runs.evle ?hargs49923_35 ?hrun49923_35);
         (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.lit);
         (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
         (on_goal 9 => apply EvLL.cons);
         (on_goal 9 => apply Runs.evle ?hargs49923_41 ?hrun49923_41);
         (on_goal 13 => apply EvLL.cons); (on_goal 11 => apply EvLe.var);
         (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.sub);
         (on_goal 12 => apply EvLe.sub);
         (on_goal 12 => apply Runs.evle ?hargs49923_47 ?hrun49923_47);
         (on_goal 16 => apply EvLL.cons); (on_goal 14 => apply EvLe.fst);
         (on_goal 14 => apply EvLe.snd); (on_goal 14 => apply EvLe.var);
         (on_goal 17 => exact EvLL.nil); (on_goal 14 => rfl); (on_goal 14 => assumption);
         (on_goal 12 => apply EvLe.lit); (on_goal 16 => apply EvLe.var);
         (on_goal 20 => exact EvLL.nil); (on_goal 11 => rfl); (on_goal 11 => omega);
         (on_goal 11 => rfl); (on_goal 11 => rfl); (on_goal 11 => rfl); (on_goal 11 => rfl);
         (on_goal 11 => assumption); (on_goal 9 => exact EvLL.nil); (on_goal 6 => omega);
         (on_goal 6 => rfl); (on_goal 6 => rfl); (on_goal 6 => assumption);
         (on_goal 4 => exact EvLL.nil); (on_goal 4 => assumption);
         (on_goal 2 => apply EvLL.cons);
         (on_goal 2 => apply Runs.evle ?hargs49923_73 ?hrun49923_73);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.lit);
         (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
         (on_goal 7 => apply EvLL.cons);
         (on_goal 7 => apply Runs.evle ?hargs49923_79 ?hrun49923_79);
         (on_goal 11 => apply EvLL.cons); (on_goal 9 => apply EvLe.var);
         (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.snd);
         (on_goal 10 => apply EvLe.snd); (on_goal 10 => apply EvLe.var);
         (on_goal 13 => exact EvLL.nil); (on_goal 9 => rfl); (on_goal 9 => rfl);
         (on_goal 9 => assumption); (on_goal 7 => exact EvLL.nil); (on_goal 4 => omega);
         (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption);
         (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
    · simp only [List.length_append, List.length_map, List.length_range']
      have hcnt : CT.count (CT.node S y ks) = 1 + countL ks := rfl
      have q1 : 400 * (U + 1) + 64 ≤ Q := by nlinarith
      have q2 : 400 * (U + 1) * (U + 1) + 32 ≤ Q := by nlinarith
      have q3 : 16 * U + 300 ≤ Q := by nlinarith
      have p1 : (y.length - lo) * (400 * (U + 1) + 64) ≤ (y.length - lo) * Q := Nat.mul_le_mul_left _ q1
      have p2 : (y.length - 1 - lo) * (400 * (U + 1) + 64) ≤ (y.length - 1 - lo) * Q := Nat.mul_le_mul_left _ q1
      have p3 : (kidChoices v ks).length * (400 * (U + 1) * (U + 1) + 32) ≤ (kidChoices v ks).length * Q :=
        Nat.mul_le_mul_left _ q2
      have hKL : (kidChoices v ks).length ≤ (y.length - lo) + (y.length - 1 - lo) + (kidChoices v ks).length := by omega
      have eP : Q * (3 * countL ks + 1) * ((kidChoices v ks).length + 1) ≤
          Q * (3 * countL ks + 1) * ((y.length - lo) + (y.length - 1 - lo) + (kidChoices v ks).length + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have eR : Q * (3 * CT.count (CT.node S y ks) - 1) * ((y.length - lo) + (y.length - 1 - lo) + (kidChoices v ks).length + 1) =
          Q * (3 * countL ks + 1) * ((y.length - lo) + (y.length - 1 - lo) + (kidChoices v ks).length + 1) +
          (Q * (y.length - lo) + Q * (y.length - 1 - lo) + Q * (kidChoices v ks).length + Q) := by
        rw [hcnt]
        have : 3 * (1 + countL ks) - 1 = (3 * countL ks + 1) + 1 := by omega
        rw [this]; ring
      have m1 : (y.length - lo) * Q = Q * (y.length - lo) := Nat.mul_comm _ _
      have m2 : (y.length - 1 - lo) * Q = Q * (y.length - 1 - lo) := Nat.mul_comm _ _
      have m3 : (kidChoices v ks).length * Q = Q * (kidChoices v ks).length := Nat.mul_comm _ _
      have m4 : ∀ a b : ℕ, a * (400 * (U + 1) + 64) = a * (400 * (U + 1)) + 64 * a := fun a b => by ring
      have m5 : ∀ a : ℕ, a * (400 * (U + 1) * (U + 1) + 32) = a * (400 * (U + 1) * (U + 1)) + 32 * a := fun a => by ring
      have := m4 (y.length - lo) 0
      have := m4 (y.length - 1 - lo) 0
      have := m5 (kidChoices v ks).length
      omega
theorem kidChoices_runs_rec (U Q : ℕ) (hQ : 1000 * (U + 1) * (U + 1) ≤ Q) (v : ℕ) (hv : v ≤ U) :
    ∀ (ks : List CT), sz ks ≤ U → mx ks ≤ U → 10 * U + 400 < B →
      Runs Δ' B fKidChoices [toVal v, toVal ks] (toVal (kidChoices v ks))
        (Q * (3 * CT.countL ks + 1) * ((kidChoices v ks).length + 1))
  | [], hU, hM, hB => by
    have hQ1 : 1000 ≤ Q := by nlinarith
    have hid := ids_lt (B := B) (by omega)
    refine Runs.mk (hΔ _ _ Δ_kidChoices) ?_
    simp only [kidChoices, toVal_cons, toVal_nil]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.cons;
       apply EvLe.lit; (on_goal 3 => apply EvLe.lit); omega; rfl; omega; rfl)
    · simp [CT.countL]; omega
  | k :: ks, hU, hM, hB => by
    have hQ1 : 1000 ≤ Q := by nlinarith
    have hid := ids_lt (B := B) (by omega)
    have hU' : sz k ≤ U ∧ sz ks ≤ U := by rw [sz_cons] at hU; omega
    have hM' : mx k ≤ U ∧ mx ks ≤ U := by rw [mx_cons] at hM; omega
    have hw := winPlans_runs_rec U Q hQ v 0 hv (Nat.zero_le _) k hU'.1 hM'.1 hB
    have hkc := kidChoices_runs_rec U Q hQ v hv ks hU'.2 hM'.2 hB
    have hmap := map_runs (x1 hΔ) B fSomeF (Val.nat 0)
      (fun p : CT.WPlan × CT × Finset ℕ => ((some p.1, p.2.1, p.2.2) : Option CT.WPlan × CT × Finset ℕ))
      (fun _ => 12) (winPlans v 0 k)
      (fun p _ => by obtain ⟨w, c, s⟩ := p; exact someF_runs hΔ B c s w (by omega))
    simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hmap
    have hfm := flatMap_runs (x1 hΔ) B fKcLam (toVal (kidChoices v ks))
      (fun o : Option CT.WPlan × CT × Finset ℕ => (kidChoices v ks).map (o :: ·))
      (fun _ => 23 * (kidChoices v ks).length + 12)
      ((none, k, ∅) :: (winPlans v 0 k).map (fun p : CT.WPlan × CT × Finset ℕ => ((some p.1, p.2.1, p.2.2) : Option CT.WPlan × CT × Finset ℕ)))
      (fun o _ => kcLam_runs hΔ B o (kidChoices v ks) (by omega))
    have hsum := sum_map_le (fun (a : Option CT.WPlan × CT × Finset ℕ) => (23 * (kidChoices v ks).length + 12) + 10 * ((kidChoices v ks).map (a :: ·)).length + 20) (33 * (kidChoices v ks).length + 32)
      ((none, k, ∅) :: (winPlans v 0 k).map (fun p : CT.WPlan × CT × Finset ℕ => ((some p.1, p.2.1, p.2.2) : Option CT.WPlan × CT × Finset ℕ)))
      (fun a _ => by simp only [List.length_map]; omega)
    have hlen := kidChoices_length_pos v ks
    have hshow : kidChoices v (k :: ks) = ((none, k, ∅) :: (winPlans v 0 k).map (fun p : CT.WPlan × CT × Finset ℕ => ((some p.1, p.2.1, p.2.2) : Option CT.WPlan × CT × Finset ℕ))).flatMap (fun o : Option CT.WPlan × CT × Finset ℕ => (kidChoices v ks).map (o :: ·)) := rfl
    rw [hshow]
    refine Runs.mk (hΔ _ _ Δ_kidChoices) ?_
    simp only [toVal_cons, toVal_pair, toVal_none, toVal_empty_finset]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.letE;
       apply Runs.evle ?hargs54744_7 ?hrun54744_7; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.lit); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.var);
       (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => omega);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.letE;
       apply EvLe.cons; apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
       (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => apply EvLe.lit);
       (on_goal 10 => apply Runs.evle ?hargs54744_29 ?hrun54744_29);
       (on_goal 14 => apply EvLL.cons); (on_goal 12 => apply EvLe.lit);
       (on_goal 14 => apply EvLL.cons); (on_goal 14 => apply EvLe.lit);
       (on_goal 16 => apply EvLL.cons); (on_goal 16 => apply EvLe.var);
       (on_goal 17 => exact EvLL.nil); (on_goal 12 => omega); (on_goal 12 => rfl);
       (on_goal 12 => omega); (on_goal 12 => rfl); (on_goal 12 => rfl);
       (on_goal 12 => assumption); (on_goal 10 => apply EvLe.letE);
       (on_goal 10 => apply Runs.evle ?hargs54744_44 ?hrun54744_44);
       (on_goal 17 => apply EvLL.cons); (on_goal 15 => apply EvLe.var);
       (on_goal 16 => apply EvLL.cons); (on_goal 16 => apply EvLe.snd);
       (on_goal 16 => apply EvLe.var); (on_goal 18 => exact EvLL.nil); (on_goal 15 => rfl);
       (on_goal 15 => rfl); (on_goal 15 => assumption);
       (on_goal 13 => apply Runs.evle ?hargs54744_54 ?hrun54744_54);
       (on_goal 19 => apply EvLL.cons); (on_goal 17 => apply EvLe.lit);
       (on_goal 19 => apply EvLL.cons); (on_goal 19 => apply EvLe.var);
       (on_goal 20 => apply EvLL.cons); (on_goal 20 => apply EvLe.var);
       (on_goal 21 => exact EvLL.nil); (on_goal 17 => omega); (on_goal 17 => rfl);
       (on_goal 17 => rfl); (on_goal 17 => rfl); (on_goal 17 => assumption); omega; rfl; rfl;
       omega; simp)
    · have hpos := count_pos k
      have hlo : ((none, k, (∅ : Finset ℕ)) :: (winPlans v 0 k).map (fun p : CT.WPlan × CT × Finset ℕ => ((some p.1, p.2.1, p.2.2) : Option CT.WPlan × CT × Finset ℕ))).length = (winPlans v 0 k).length + 1 := by simp
      have hlenout : List.length (List.flatMap (fun o : Option CT.WPlan × CT × Finset ℕ => (kidChoices v ks).map (o :: ·))
          ((none, k, (∅ : Finset ℕ)) :: (winPlans v 0 k).map (fun p : CT.WPlan × CT × Finset ℕ => ((some p.1, p.2.1, p.2.2) : Option CT.WPlan × CT × Finset ℕ))))
          = ((winPlans v 0 k).length + 1) * (kidChoices v ks).length := by
        rw [length_flatMap_eq (n := (kidChoices v ks).length)]
        · rw [hlo]
        · intro o _; simp
      rw [hlo] at hsum
      rw [hlenout]
      have key := kc_arith (3 * count k - 1) (3 * countL ks + 1) (winPlans v 0 k).length
        (kidChoices v ks).length Q hlen hQ1
      have e : 3 * countL (k :: ks) + 1 = (3 * count k - 1) + (3 * countL ks + 1) + 1 := by
        simp only [countL]; omega
      rw [e]
      omega
end

end proofs

theorem winPlans_runs_pair : (type_of% @winPlans_runs_rec) ∧ (type_of% @kidChoices_runs_rec) :=
  ⟨@winPlans_runs_rec, @kidChoices_runs_rec⟩

theorem winPlans_runs : type_of% @winPlans_runs_rec := winPlans_runs_pair.1

end E3A

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3B1` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E3B

open ToVal Lib1 Lax689794Proofs.Chars CT

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem xA : E3A.Δ ⊑ Δ' := Ext.trans extA hΔ

theorem y1 : Lib1.Δ ⊑ Δ' := Ext.trans Lib.ext1 (Ext.trans E3A.extLib (xA hΔ))

theorem topDirect_runs (w : CT.WPlan) (c : CT) (s : Finset ℕ) (hB : 2 < B) :
    Runs Δ' B fTopDirect [Val.nat 0, toVal (w, c, s)]
      (toVal ((CT.Plan.top none w, c, s) : CT.Plan × CT × Finset ℕ)) 14 := by
  refine Runs.mk (hΔ _ _ Δ_topDirect) ?_
  simp only [toVal_pair, toVal_plan_top, toVal_none]
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
     (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
     (on_goal 7 => apply EvLe.cons); (on_goal 7 => apply EvLe.fst); (on_goal 7 => apply EvLe.snd);
     (on_goal 7 => apply EvLe.var); (on_goal 10 => apply EvLe.snd);
     (on_goal 10 => apply EvLe.snd); (on_goal 10 => apply EvLe.var); omega; rfl; omega; rfl; rfl;
     rfl; rfl)
  · omega

theorem pre1In_runs (U f v : ℕ) (S : Finset ℕ) (y : List ℕ) (ks : List CT) (w : CT.WPlan) (c : CT) (s : Finset ℕ)
    (hU : sz (CT.node S y ks) ≤ U) (hM : mx (CT.node S y ks) ≤ U) (hf : f ≤ U) (hB : 10 * U + 400 < B) :
    Runs Δ' B fPre1In [toVal (f, v, CT.node S y ks), toVal (w, c, s)]
      (toVal ((CT.Plan.top (some (CT.Cut.t1 f)) w, CT.node S (y.take (f + 1)) [c], s) : CT.Plan × CT × Finset ℕ))
      (30 * U + 100) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩ := ct_node_facts hU hM
  have h1 := take_runs (y1 hΔ) B (f + 1) y (by omega)
  have h2 : min (f + 1) y.length ≤ U := by omega
  refine Runs.mk (hΔ _ _ Δ_pre1In) ?_
  simp only [toVal_pair, toVal_plan_top, toVal_some, toVal_cut_t1, toVal_ct, toVal_cons, toVal_nil]
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
     (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.lit);
     (on_goal 5 => apply EvLe.cons); (on_goal 5 => apply EvLe.lit); (on_goal 7 => apply EvLe.fst);
     (on_goal 7 => apply EvLe.var); (on_goal 9 => apply EvLe.fst); (on_goal 9 => apply EvLe.var);
     (on_goal 11 => apply EvLe.cons); (on_goal 11 => apply EvLe.cons);
     (on_goal 11 => apply EvLe.fst); (on_goal 11 => apply EvLe.snd);
     (on_goal 11 => apply EvLe.snd); (on_goal 11 => apply EvLe.var);
     (on_goal 15 => apply EvLe.cons);
     (on_goal 15 => apply Runs.evle ?hargs57970_19 ?hrun57970_19);
     (on_goal 18 => apply EvLL.cons); (on_goal 16 => apply EvLe.add);
     (on_goal 16 => apply EvLe.fst); (on_goal 16 => apply EvLe.var);
     (on_goal 18 => apply EvLe.lit); (on_goal 24 => apply EvLL.cons);
     (on_goal 24 => apply EvLe.fst); (on_goal 24 => apply EvLe.snd);
     (on_goal 24 => apply EvLe.snd); (on_goal 24 => apply EvLe.snd);
     (on_goal 24 => apply EvLe.var); (on_goal 29 => exact EvLL.nil); (on_goal 16 => rfl);
     (on_goal 16 => omega); (on_goal 16 => rfl); (on_goal 16 => omega); (on_goal 16 => rfl);
     (on_goal 16 => rfl); (on_goal 16 => assumption); (on_goal 15 => apply EvLe.cons);
     (on_goal 15 => apply EvLe.fst); (on_goal 15 => apply EvLe.snd);
     (on_goal 15 => apply EvLe.var); (on_goal 18 => apply EvLe.lit);
     (on_goal 20 => apply EvLe.snd); (on_goal 20 => apply EvLe.snd);
     (on_goal 20 => apply EvLe.var); omega; rfl; omega; rfl; omega; rfl; rfl; rfl; rfl; rfl;
     omega; rfl; rfl)
  · omega

theorem pre2In_runs (U f v : ℕ) (S : Finset ℕ) (y : List ℕ) (ks : List CT) (w : CT.WPlan) (c : CT) (s : Finset ℕ)
    (hU : sz (CT.node S y ks) ≤ U) (hM : mx (CT.node S y ks) ≤ U) (hf : f ≤ U) (hB : 10 * U + 400 < B) :
    Runs Δ' B fPre2In [toVal (f, v, CT.node S y ks), toVal (w, c, s)]
      (toVal ((CT.Plan.top (some (CT.Cut.t2 f)) w, CT.node S (y.take (f + 1)) [c], s) : CT.Plan × CT × Finset ℕ))
      (30 * U + 100) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩ := ct_node_facts hU hM
  have h1 := take_runs (y1 hΔ) B (f + 1) y (by omega)
  have h2 : min (f + 1) y.length ≤ U := by omega
  refine Runs.mk (hΔ _ _ Δ_pre2In) ?_
  simp only [toVal_pair, toVal_plan_top, toVal_some, toVal_cut_t2, toVal_ct, toVal_cons, toVal_nil]
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
     (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.lit);
     (on_goal 5 => apply EvLe.cons); (on_goal 5 => apply EvLe.lit); (on_goal 7 => apply EvLe.fst);
     (on_goal 7 => apply EvLe.var); (on_goal 9 => apply EvLe.fst); (on_goal 9 => apply EvLe.var);
     (on_goal 11 => apply EvLe.cons); (on_goal 11 => apply EvLe.cons);
     (on_goal 11 => apply EvLe.fst); (on_goal 11 => apply EvLe.snd);
     (on_goal 11 => apply EvLe.snd); (on_goal 11 => apply EvLe.var);
     (on_goal 15 => apply EvLe.cons);
     (on_goal 15 => apply Runs.evle ?hargs58777_19 ?hrun58777_19);
     (on_goal 18 => apply EvLL.cons); (on_goal 16 => apply EvLe.add);
     (on_goal 16 => apply EvLe.fst); (on_goal 16 => apply EvLe.var);
     (on_goal 18 => apply EvLe.lit); (on_goal 24 => apply EvLL.cons);
     (on_goal 24 => apply EvLe.fst); (on_goal 24 => apply EvLe.snd);
     (on_goal 24 => apply EvLe.snd); (on_goal 24 => apply EvLe.snd);
     (on_goal 24 => apply EvLe.var); (on_goal 29 => exact EvLL.nil); (on_goal 16 => rfl);
     (on_goal 16 => omega); (on_goal 16 => rfl); (on_goal 16 => omega); (on_goal 16 => rfl);
     (on_goal 16 => rfl); (on_goal 16 => assumption); (on_goal 15 => apply EvLe.cons);
     (on_goal 15 => apply EvLe.fst); (on_goal 15 => apply EvLe.snd);
     (on_goal 15 => apply EvLe.var); (on_goal 18 => apply EvLe.lit);
     (on_goal 20 => apply EvLe.snd); (on_goal 20 => apply EvLe.snd);
     (on_goal 20 => apply EvLe.var); omega; rfl; omega; rfl; omega; rfl; rfl; rfl; rfl; rfl;
     omega; rfl; rfl)
  · omega

omit hΔ in
theorem winPlans_length_pos (v lo : ℕ) (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    1 ≤ (winPlans v lo (CT.node S y ks)).length :=
  le_trans (kidChoices_length_pos v ks) (kidChoices_le_winPlans v lo S y ks)

theorem pre1_runs (U Q : ℕ) (hQ : 1000 * (U + 1) * (U + 1) ≤ Q) (P v f : ℕ) (S : Finset ℕ) (y : List ℕ)
    (ks : List CT) (hU : sz (CT.node S y ks) ≤ U) (hM : mx (CT.node S y ks) ≤ U) (hv : v ≤ U) (hf : f ≤ U)
    (hB : 10 * U + 400 < B) (hP : Q * (3 * CT.count (CT.node S y ks) - 1) ≤ P) :
    Runs Δ' B fPre1 [toVal (v, CT.node S y ks), toVal f]
      (toVal ((winPlans v f (CT.node S y ks)).map (fun p : CT.WPlan × CT × Finset ℕ =>
        ((CT.Plan.top (some (CT.Cut.t1 f)) p.1, CT.node S (y.take (f + 1)) [p.2.1], p.2.2) : CT.Plan × CT × Finset ℕ))))
      (8 * (P * (winPlans v f (CT.node S y ks)).length)) := by
  have hcnt := count_pos (CT.node S y ks)
  have hL := winPlans_length_pos v f S y ks
  have hw := (E3A.winPlans_runs (xA hΔ) B U Q hQ v f hv hf (CT.node S y ks) hU hM hB).mono
    (Nat.mul_le_mul_right _ hP)
  have hmap := map_runs (y1 hΔ) B fPre1In (toVal (f, v, CT.node S y ks))
    (fun p : CT.WPlan × CT × Finset ℕ =>
        ((CT.Plan.top (some (CT.Cut.t1 f)) p.1, CT.node S (y.take (f + 1)) [p.2.1], p.2.2) : CT.Plan × CT × Finset ℕ))
    (fun _ => 30 * U + 100) (winPlans v f (CT.node S y ks))
    (fun p _ => by obtain ⟨w, c, s⟩ := p; exact pre1In_runs hΔ B U f v S y ks w c s hU hM hf hB)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hmap
  have hid := ids_lt (B := B) (by omega)
  have hid' := E3A.ids_lt (B := B) (by omega)
  refine Runs.mk (hΔ _ _ Δ_pre1) ?_
  simp only [toVal_pair] at hmap ⊢
  apply EvLe.mono
  · (apply Runs.evle ?hargs60541_0 ?hrun60541_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.cons); (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLe.var);
     (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply Runs.evle ?hargs60541_8 ?hrun60541_8);
     (on_goal 12 => apply EvLL.cons); (on_goal 10 => apply EvLe.fst);
     (on_goal 10 => apply EvLe.var); (on_goal 12 => apply EvLL.cons);
     (on_goal 12 => apply EvLe.var); (on_goal 13 => apply EvLL.cons);
     (on_goal 13 => apply EvLe.snd); (on_goal 13 => apply EvLe.var);
     (on_goal 15 => exact EvLL.nil); (on_goal 10 => rfl); (on_goal 10 => rfl);
     (on_goal 10 => rfl); (on_goal 10 => assumption); (on_goal 8 => exact EvLL.nil);
     (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · have hq1 : 1000 * (U + 1) ≤ Q := by nlinarith
    have hq2 : Q * 2 ≤ Q * (3 * CT.count (CT.node S y ks) - 1) := Nat.mul_le_mul_left _ (by omega)
    have hq : 30 * U + 120 ≤ P := by omega
    have e1 : (winPlans v f (CT.node S y ks)).length * (30 * U + 100) ≤
        (winPlans v f (CT.node S y ks)).length * P := Nat.mul_le_mul_left _ (by omega)
    have e2 : P * ((winPlans v f (CT.node S y ks)).length + 1) = P * (winPlans v f (CT.node S y ks)).length + P := by ring
    have e3 : (winPlans v f (CT.node S y ks)).length * P = P * (winPlans v f (CT.node S y ks)).length := Nat.mul_comm _ _
    have e4 : P ≤ P * (winPlans v f (CT.node S y ks)).length := Nat.le_mul_of_pos_right _ hL
    have e5 := Nat.mul_le_mul_left (winPlans v f (CT.node S y ks)).length (show 20 ≤ P by omega)
    omega

theorem pre2_runs (U Q : ℕ) (hQ : 1000 * (U + 1) * (U + 1) ≤ Q) (P v f : ℕ) (S : Finset ℕ) (y : List ℕ)
    (ks : List CT) (hU : sz (CT.node S y ks) ≤ U) (hM : mx (CT.node S y ks) ≤ U) (hv : v ≤ U) (hf : f + 1 ≤ U)
    (hB : 10 * U + 400 < B) (hP : Q * (3 * CT.count (CT.node S y ks) - 1) ≤ P) :
    Runs Δ' B fPre2 [toVal (v, CT.node S y ks), toVal f]
      (toVal ((winPlans v (f + 1) (CT.node S y ks)).map (fun p : CT.WPlan × CT × Finset ℕ =>
        ((CT.Plan.top (some (CT.Cut.t2 f)) p.1, CT.node S (y.take (f + 1)) [p.2.1], p.2.2) : CT.Plan × CT × Finset ℕ))))
      (8 * (P * (winPlans v (f + 1) (CT.node S y ks)).length)) := by
  have hcnt := count_pos (CT.node S y ks)
  have hL := winPlans_length_pos v (f + 1) S y ks
  have hw := (E3A.winPlans_runs (xA hΔ) B U Q hQ v (f + 1) hv hf (CT.node S y ks) hU hM hB).mono
    (Nat.mul_le_mul_right _ hP)
  have hmap := map_runs (y1 hΔ) B fPre2In (toVal (f, v, CT.node S y ks))
    (fun p : CT.WPlan × CT × Finset ℕ =>
        ((CT.Plan.top (some (CT.Cut.t2 f)) p.1, CT.node S (y.take (f + 1)) [p.2.1], p.2.2) : CT.Plan × CT × Finset ℕ))
    (fun _ => 30 * U + 100) (winPlans v (f + 1) (CT.node S y ks))
    (fun p _ => by obtain ⟨w, c, s⟩ := p; exact pre2In_runs hΔ B U f v S y ks w c s hU hM (by omega) hB)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hmap
  have hid := ids_lt (B := B) (by omega)
  have hid' := E3A.ids_lt (B := B) (by omega)
  refine Runs.mk (hΔ _ _ Δ_pre2) ?_
  simp only [toVal_pair] at hmap ⊢
  apply EvLe.mono
  · (apply Runs.evle ?hargs62912_0 ?hrun62912_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.cons); (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLe.var);
     (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply Runs.evle ?hargs62912_8 ?hrun62912_8);
     (on_goal 12 => apply EvLL.cons); (on_goal 10 => apply EvLe.fst);
     (on_goal 10 => apply EvLe.var); (on_goal 12 => apply EvLL.cons);
     (on_goal 12 => apply EvLe.add); (on_goal 12 => apply EvLe.var);
     (on_goal 13 => apply EvLe.lit); (on_goal 19 => apply EvLL.cons);
     (on_goal 19 => apply EvLe.snd); (on_goal 19 => apply EvLe.var);
     (on_goal 21 => exact EvLL.nil); (on_goal 10 => rfl); (on_goal 10 => rfl);
     (on_goal 10 => omega); (on_goal 10 => rfl); (on_goal 10 => omega); (on_goal 10 => rfl);
     (on_goal 10 => rfl); (on_goal 10 => assumption); (on_goal 8 => exact EvLL.nil);
     (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · have hq1 : 1000 * (U + 1) ≤ Q := by nlinarith
    have hq2 : Q * 2 ≤ Q * (3 * CT.count (CT.node S y ks) - 1) := Nat.mul_le_mul_left _ (by omega)
    have hq : 30 * U + 120 ≤ P := by omega
    have e1 : (winPlans v (f + 1) (CT.node S y ks)).length * (30 * U + 100) ≤
        (winPlans v (f + 1) (CT.node S y ks)).length * P := Nat.mul_le_mul_left _ (by omega)
    have e2 : P * ((winPlans v (f + 1) (CT.node S y ks)).length + 1) = P * (winPlans v (f + 1) (CT.node S y ks)).length + P := by ring
    have e3 : (winPlans v (f + 1) (CT.node S y ks)).length * P = P * (winPlans v (f + 1) (CT.node S y ks)).length := Nat.mul_comm _ _
    have e4 : P ≤ P * (winPlans v (f + 1) (CT.node S y ks)).length := Nat.le_mul_of_pos_right _ hL
    have e5 := Nat.mul_le_mul_left (winPlans v (f + 1) (CT.node S y ks)).length (show 20 ≤ P by omega)
    omega

theorem verified_wtopPlans_runs (U Q : ℕ) (hQ : 1000 * (U + 1) * (U + 1) ≤ Q) (P v : ℕ) (S : Finset ℕ) (y : List ℕ)
    (ks : List CT) (hU : sz (CT.node S y ks) ≤ U) (hM : mx (CT.node S y ks) ≤ U) (hv : v ≤ U)
    (hB : 10 * U + 400 < B) (hP : Q * (3 * CT.count (CT.node S y ks) - 1) ≤ P) :
    Runs Δ' B fWtopPlans [toVal v, toVal (CT.node S y ks)] (toVal (wtopPlans v (CT.node S y ks)))
      (100 * (P * ((wtopPlans v (CT.node S y ks)).length + 1))) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩ := ct_node_facts hU hM
  have hcnt := count_pos (CT.node S y ks)
  have hL0 := winPlans_length_pos v 0 S y ks
  have hq1 : 1000 * (U + 1) ≤ Q := by nlinarith
  have hq2 : Q * 2 ≤ Q * (3 * CT.count (CT.node S y ks) - 1) := Nat.mul_le_mul_left _ (by omega)
  have hq : 1000 * (U + 1) ≤ P := le_trans hq1 (le_trans (Nat.le_mul_of_pos_right Q (by norm_num)) (le_trans hq2 hP))
  have hw0 := (E3A.winPlans_runs (xA hΔ) B U Q hQ v 0 hv (Nat.zero_le _) (CT.node S y ks) hU hM hB).mono
    (Nat.mul_le_mul_right _ hP)
  have hmap0 := map_runs (y1 hΔ) B fTopDirect (Val.nat 0)
    (fun p : CT.WPlan × CT × Finset ℕ => ((CT.Plan.top none p.1, p.2.1, p.2.2) : CT.Plan × CT × Finset ℕ))
    (fun _ => 14) (winPlans v 0 (CT.node S y ks))
    (fun p _ => by obtain ⟨w, c, s⟩ := p; exact topDirect_runs hΔ B w c s (by omega))
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hmap0
  have hlen := length_runs (y1 hΔ) B y (by omega)
  have hr1 := range_runs (y1 hΔ) B y.length (by omega)
  have hr2 := range_runs (y1 hΔ) B (y.length - 1) (by omega)
  have hf1 := flatMap_runs (y1 hΔ) B fPre1 (toVal (v, CT.node S y ks))
    (fun f : ℕ => (winPlans v f (CT.node S y ks)).map (fun p : CT.WPlan × CT × Finset ℕ =>
        ((CT.Plan.top (some (CT.Cut.t1 f)) p.1, CT.node S (y.take (f + 1)) [p.2.1], p.2.2) : CT.Plan × CT × Finset ℕ)))
    (fun f => 8 * (P * (winPlans v f (CT.node S y ks)).length)) (List.range y.length)
    (fun f hf => pre1_runs hΔ B U Q hQ P v f S y ks hU hM hv (by rw [List.mem_range] at hf; omega) hB hP)
  have hs1 := flatMap_sum_le
    (fun f : ℕ => (winPlans v f (CT.node S y ks)).map (fun p : CT.WPlan × CT × Finset ℕ =>
        ((CT.Plan.top (some (CT.Cut.t1 f)) p.1, CT.node S (y.take (f + 1)) [p.2.1], p.2.2) : CT.Plan × CT × Finset ℕ)))
    (fun f => 8 * (P * (winPlans v f (CT.node S y ks)).length)) (9 * P) (List.range y.length)
    (fun f _ => by
      have hL := winPlans_length_pos v f S y ks
      simp only [List.length_map]
      have := Nat.mul_le_mul_left (winPlans v f (CT.node S y ks)).length (show 30 ≤ P by omega)
      have e : P * (winPlans v f (CT.node S y ks)).length = (winPlans v f (CT.node S y ks)).length * P := Nat.mul_comm _ _
      have e2 : 9 * P * (winPlans v f (CT.node S y ks)).length = 9 * ((winPlans v f (CT.node S y ks)).length * P) := by ring
      omega)
  have hf2 := flatMap_runs (y1 hΔ) B fPre2 (toVal (v, CT.node S y ks))
    (fun f : ℕ => (winPlans v (f + 1) (CT.node S y ks)).map (fun p : CT.WPlan × CT × Finset ℕ =>
        ((CT.Plan.top (some (CT.Cut.t2 f)) p.1, CT.node S (y.take (f + 1)) [p.2.1], p.2.2) : CT.Plan × CT × Finset ℕ)))
    (fun f => 8 * (P * (winPlans v (f + 1) (CT.node S y ks)).length)) (List.range (y.length - 1))
    (fun f hf => pre2_runs hΔ B U Q hQ P v f S y ks hU hM hv (by rw [List.mem_range] at hf; omega) hB hP)
  have hs2 := flatMap_sum_le
    (fun f : ℕ => (winPlans v (f + 1) (CT.node S y ks)).map (fun p : CT.WPlan × CT × Finset ℕ =>
        ((CT.Plan.top (some (CT.Cut.t2 f)) p.1, CT.node S (y.take (f + 1)) [p.2.1], p.2.2) : CT.Plan × CT × Finset ℕ)))
    (fun f => 8 * (P * (winPlans v (f + 1) (CT.node S y ks)).length)) (9 * P) (List.range (y.length - 1))
    (fun f _ => by
      have hL := winPlans_length_pos v (f + 1) S y ks
      simp only [List.length_map]
      have := Nat.mul_le_mul_left (winPlans v (f + 1) (CT.node S y ks)).length (show 30 ≤ P by omega)
      have e : P * (winPlans v (f + 1) (CT.node S y ks)).length = (winPlans v (f + 1) (CT.node S y ks)).length * P := Nat.mul_comm _ _
      have e2 : 9 * P * (winPlans v (f + 1) (CT.node S y ks)).length = 9 * ((winPlans v (f + 1) (CT.node S y ks)).length * P) := by ring
      omega)
  have ha1 := append_runs (y1 hΔ) B
    ((winPlans v 0 (CT.node S y ks)).map (fun p : CT.WPlan × CT × Finset ℕ => ((CT.Plan.top none p.1, p.2.1, p.2.2) : CT.Plan × CT × Finset ℕ)))
    ((List.range y.length).flatMap (fun f : ℕ => (winPlans v f (CT.node S y ks)).map (fun p : CT.WPlan × CT × Finset ℕ =>
        ((CT.Plan.top (some (CT.Cut.t1 f)) p.1, CT.node S (y.take (f + 1)) [p.2.1], p.2.2) : CT.Plan × CT × Finset ℕ))))
  have ha2 := append_runs (y1 hΔ) B
    ((winPlans v 0 (CT.node S y ks)).map (fun p : CT.WPlan × CT × Finset ℕ => ((CT.Plan.top none p.1, p.2.1, p.2.2) : CT.Plan × CT × Finset ℕ)) ++
    (List.range y.length).flatMap (fun f : ℕ => (winPlans v f (CT.node S y ks)).map (fun p : CT.WPlan × CT × Finset ℕ =>
        ((CT.Plan.top (some (CT.Cut.t1 f)) p.1, CT.node S (y.take (f + 1)) [p.2.1], p.2.2) : CT.Plan × CT × Finset ℕ))))
    ((List.range (y.length - 1)).flatMap (fun f : ℕ => (winPlans v (f + 1) (CT.node S y ks)).map (fun p : CT.WPlan × CT × Finset ℕ =>
        ((CT.Plan.top (some (CT.Cut.t2 f)) p.1, CT.node S (y.take (f + 1)) [p.2.1], p.2.2) : CT.Plan × CT × Finset ℕ))))
  have hshow : wtopPlans v (CT.node S y ks) =
      (winPlans v 0 (CT.node S y ks)).map (fun p : CT.WPlan × CT × Finset ℕ => ((CT.Plan.top none p.1, p.2.1, p.2.2) : CT.Plan × CT × Finset ℕ)) ++
      (List.range y.length).flatMap (fun f : ℕ => (winPlans v f (CT.node S y ks)).map (fun p : CT.WPlan × CT × Finset ℕ =>
        ((CT.Plan.top (some (CT.Cut.t1 f)) p.1, CT.node S (y.take (f + 1)) [p.2.1], p.2.2) : CT.Plan × CT × Finset ℕ))) ++
      (List.range (y.length - 1)).flatMap (fun f : ℕ => (winPlans v (f + 1) (CT.node S y ks)).map (fun p : CT.WPlan × CT × Finset ℕ =>
        ((CT.Plan.top (some (CT.Cut.t2 f)) p.1, CT.node S (y.take (f + 1)) [p.2.1], p.2.2) : CT.Plan × CT × Finset ℕ))) := rfl
  have hid := ids_lt (B := B) (by omega)
  have hid' := E3A.ids_lt (B := B) (by omega)
  rw [hshow]
  refine Runs.mk (hΔ _ _ Δ_wtopPlans) ?_
  simp only [toVal_pair, toVal_ct] at hf1 hf2 hw0 ⊢
  apply EvLe.mono
  · apply EvLe.letE
    · (apply EvLe.cons; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl)
    · (apply Runs.evle ?hargs70157_0 ?hrun70157_0; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?hargs70157_2 ?hrun70157_2);
       (on_goal 6 => apply EvLL.cons);
       (on_goal 4 => apply Runs.evle ?hargs70157_4 ?hrun70157_4);
       (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.lit);
       (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.lit);
       (on_goal 10 => apply EvLL.cons);
       (on_goal 10 => apply Runs.evle ?hargs70157_10 ?hrun70157_10);
       (on_goal 14 => apply EvLL.cons); (on_goal 12 => apply EvLe.var);
       (on_goal 13 => apply EvLL.cons); (on_goal 13 => apply EvLe.lit);
       (on_goal 15 => apply EvLL.cons); (on_goal 15 => apply EvLe.var);
       (on_goal 16 => exact EvLL.nil); (on_goal 12 => rfl); (on_goal 12 => omega);
       (on_goal 12 => rfl); (on_goal 12 => rfl); (on_goal 12 => assumption);
       (on_goal 10 => exact EvLL.nil); (on_goal 6 => omega); (on_goal 6 => rfl);
       (on_goal 6 => omega); (on_goal 6 => rfl); (on_goal 6 => assumption);
       (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply Runs.evle ?hargs70157_30 ?hrun70157_30);
       (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.lit);
       (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
       (on_goal 9 => apply EvLL.cons);
       (on_goal 9 => apply Runs.evle ?hargs70157_36 ?hrun70157_36);
       (on_goal 13 => apply EvLL.cons);
       (on_goal 11 => apply Runs.evle ?hargs70157_38 ?hrun70157_38);
       (on_goal 15 => apply EvLL.cons); (on_goal 13 => apply EvLe.fst);
       (on_goal 13 => apply EvLe.snd); (on_goal 13 => apply EvLe.var);
       (on_goal 16 => exact EvLL.nil); (on_goal 13 => rfl); (on_goal 13 => assumption);
       (on_goal 11 => exact EvLL.nil); (on_goal 11 => assumption);
       (on_goal 9 => exact EvLL.nil); (on_goal 6 => omega); (on_goal 6 => rfl);
       (on_goal 6 => rfl); (on_goal 6 => assumption); (on_goal 4 => exact EvLL.nil);
       (on_goal 4 => assumption); (on_goal 2 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?hargs70157_56 ?hrun70157_56);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.lit);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
       (on_goal 7 => apply EvLL.cons);
       (on_goal 7 => apply Runs.evle ?hargs70157_62 ?hrun70157_62);
       (on_goal 11 => apply EvLL.cons); (on_goal 9 => apply EvLe.sub);
       (on_goal 9 => apply Runs.evle ?hargs70157_65 ?hrun70157_65);
       (on_goal 13 => apply EvLL.cons); (on_goal 11 => apply EvLe.fst);
       (on_goal 11 => apply EvLe.snd); (on_goal 11 => apply EvLe.var);
       (on_goal 14 => exact EvLL.nil); (on_goal 11 => rfl); (on_goal 11 => assumption);
       (on_goal 9 => apply EvLe.lit); (on_goal 13 => exact EvLL.nil); (on_goal 9 => omega);
       (on_goal 9 => rfl); (on_goal 9 => rfl); (on_goal 9 => assumption);
       (on_goal 7 => exact EvLL.nil); (on_goal 4 => omega); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 2 => exact EvLL.nil);
       (on_goal 2 => assumption))
  · simp only [List.length_append, List.length_map] at hs1 hs2 ⊢
    set X0 := (winPlans v 0 (CT.node S y ks)).length with hX0
    set X1 := (List.flatMap (fun f : ℕ => (winPlans v f (CT.node S y ks)).map (fun p : CT.WPlan × CT × Finset ℕ =>
        ((CT.Plan.top (some (CT.Cut.t1 f)) p.1, CT.node S (y.take (f + 1)) [p.2.1], p.2.2) : CT.Plan × CT × Finset ℕ)))
        (List.range y.length)).length with hX1
    set X2 := (List.flatMap (fun f : ℕ => (winPlans v (f + 1) (CT.node S y ks)).map (fun p : CT.WPlan × CT × Finset ℕ =>
        ((CT.Plan.top (some (CT.Cut.t2 f)) p.1, CT.node S (y.take (f + 1)) [p.2.1], p.2.2) : CT.Plan × CT × Finset ℕ)))
        (List.range (y.length - 1))).length with hX2
    have e0 : P * (X0 + 1) = P * X0 + P := by ring
    have e1 : 9 * P * X1 = 9 * (P * X1) := by ring
    have e2 : 9 * P * X2 = 9 * (P * X2) := by ring
    have e3 : P * (X0 + X1 + X2 + 1) = P * X0 + P * X1 + P * X2 + P := by ring
    have f0 : X0 * 100 ≤ X0 * P := Nat.mul_le_mul_left _ (by omega)
    have f1 : X1 * 100 ≤ X1 * P := Nat.mul_le_mul_left _ (by omega)
    have g0 : X0 * P = P * X0 := Nat.mul_comm _ _
    have g1 : X1 * P = P * X1 := Nat.mul_comm _ _
    have hmul : ∀ a b : ℕ, 100 * (a * b) = 100 * (a * b) := fun _ _ => rfl
    have hy1 : y.length * 100 ≤ P := by omega
    have hp1 : P * X0 ≥ P := Nat.le_mul_of_pos_right _ (by omega)
    omega

end proofs

end E3B

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3B2` -/

/-! ### `Lax689794Proofs.Fun.E3MathC` -/

/-!
# E3: facts about `wtopPlans` used by the cost analysis of `introPlans`
-/

/-! ### `Lax689794Proofs.Fun.E3C1` -/

/-! ### `maxEntry` -/

/-! ### `Lax689794Proofs.Fun.E3C2` -/

/-! ### `Lax689794Proofs.Fun.E3C3` -/

/-! ### `Lax689794Proofs.Fun.E3D` -/

/-!
# E3 (assembly, part 1): discharging the length hypotheses of `introPlans_runs` with the bounds of P1

For a well-formed characteristic `t` (`Wf Bs kmax t`), with `b = |Bs|` and `M = runBound b`:

* `AM = (4·kmax+3)·(4·kmax+4)^(2M) + (2^b+1)^(b+2)·(4·kmax+3)`,
* `G = M·AM + 1`, `Ω = 2^b + 1`,

and every sub-run-tree `ν` (`Good Bs ν`, `maxEntry ν ≤ kmax`, `count ν ≤ M`) satisfies the hypotheses `hG`, `hΩ` of
`introPlans_runs` (`wtopPlans`, `allChains`, `attachPlans`, `introPlans` have fewer than `G` elements,
`chainCands` fewer than `Ω`).
-/

/-! ### `Lax689794Proofs.Fun.E3Arith` -/

/-!
# E3 (assembly, part 2): the pure arithmetic of the final cost bound
-/

/-! ### `Lax689794Proofs.Fun.E3Final` -/

/-!
# E3 (assembly, part 3): the `Runs` theorem for `CT.introC` with the closed-form cost

`introCCost W s = 10^16 · W^15 · 2^(128 s³)` with `W = U + 1` (`U ≥` all sizes and naturals of the input) and
`s = |B| + kmax + 2`: polynomial in the size times `2^{O((|B|+kmax+2)^3)}`.
-/

/-! ### `Lax689794Proofs.Fun.E3` -/

/-!
# E3: the assembled interface — table `e3Tbl` (ids `256 … 332`), `Runs` / `Embeds` for `CT.introC`

The table is `e3Tbl = orElseΔ E3A.tbl (orElseΔ E3B.tbl E3C.tbl)`; `E3C.Δ` is the layered table used in the proofs and
`ext_e3 : E3C.Δ ⊑ layerΔ Lib.Δ 128 e3Tbl`.  **How the assembler uses this.**  Let `Δ'` be a table with
`hΔ : layerΔ Lib.Δ 128 e3Tbl ⊑ Δ'` (for the assembly `layerΔ Lib.Δ 128 (orElseΔ e1Tbl (orElseΔ e2Tbl e3Tbl))` obtain `hΔ` by
`Ext.layer_mono (Ext.orElse_right …)` from the disjointness fact `e3Tbl_lt : e3Tbl f = some _ → 256 ≤ f ∧ f < 333`);
then `Ext.trans ext_e3 hΔ : E3C.Δ ⊑ Δ'` is the hypothesis of every theorem of the `E3A/E3B/E3C` layers.
The function `norm` is *not* part of this table: its id is `E3C.fNormId = 166` (= `E2.fNorm`); the theorems take its
behaviour as a hypothesis (`hnorm`), discharged by `E2.norm_runs_e12` (cost `6200 (s+1)^5`), and `hnsz` by `E2.sz_norm_le`.

| Lean function | id | arguments | theorem | cost |
|---|---|---|---|---|
| `plus1`, `List.range'` | 256, 257 | `[y]`, `[lo, n]` | `E3A.plus1_runs`, `rangeP_runs` | `12|y|+6`, `14 n+6` |
| `CT.winPlans` | 264 | `[v, lo, t]` | `E3A.winPlans_runs` | `Q (3 count t - 1) (|out|+1)`, `Q ≥ 1000 (U+1)^2` (output-sensitive) |
| `CT.kidChoices` | 268 | `[v, ks]` | `E3A.kidChoices_runs` | `Q (3 countL ks + 1) (|out|+1)` |
| `CT.wtopPlans` | 293 | `[v, t]` | `E3B.wtopPlans_runs` | `100 P (|out|+1)`, `P ≥ Q (3 count t - 1)` |
| `CT.chainCands` | 295 | `[S, N]` | `E3B.chainCands_runs` | `500 (U+1)^2 · 2^{|S \ N|}` |
| `CT.chainsGo` | 300 | `[cands, fuel, bound, chain]` | `E3B.chainsGo_runs` | `Qc (fuel+1)(2|out|+1)`, `Qc ≥ 1000 (U+1)(|cands|+1)` |
| `CT.allChains` | 301 | `[S, N]` | `E3B.allChains_runs` | `Qc (U+1)(2|out|+2)` |
| `CT.pathSubtree` | 303 | `[v, chain, M]` | `E3B.pathSubtree_runs` | `300 (U+1)^2` |
| `CT.attachPlans` | 307 | `[v, N, t]` | `E3B.attachPlans_runs` | `2 Qc (U+1) (2|allChains|+2)` |
| `CT.introKids` | 324 | `[v, N, S, y, pre, ks]` | `E3C.introKids_runs` | `Q₀ (3 countL ks + 1)` |
| `CT.introPlans` | 325 | `[v, N, t]` | `E3C.introPlans_runs` | `Q₀ (3 count t - 1)` |
| `CT.maxEntry` | 328 | `[c]` | `E3C.maxEntry_runs` | `40 sz c` |
| `CT.introC` | 331 | `[kmax, v, N, t]` | `E3C.introC_runs`, **`E3C.introC_runs_wf`** | `introCCost (U+1) (|B|+kmax+2) = 10^16 (U+1)^15 2^{128 (|B|+kmax+2)^3}` |
| `CT.introC` (packed) | 332 | `[(kmax, v, N, t)]` | `introCUn_runs`, **`introC_embeds`** | `introCCost (sz p + mx p + 1) (|verts t|+kmax+2) + 20` |
-/

end SourceModule69


theorem solution : type_of% @Lax689794Proofs.Fun.E3B.verified_wtopPlans_runs := @Lax689794Proofs.Fun.E3B.verified_wtopPlans_runs

/-
Source attribution
The treewidth algorithm and its correctness proof are from yuvalyitz/treewidth-lax, commit b6743cf02087f552d8f023581f4718e68c42e444. The word-RAM semantics are from lax-archive/lax-submissions, commit 9394e531cc51cb67a0214bca3f9264dfe97ba5c7, word-ram/. The local streaming header and uniform output bounds extend these sources. Project-local proof tactics have been expanded into ordinary Lean proof steps.


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
