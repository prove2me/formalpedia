-- Prove2me | solution 1 for MinDegST.Red.reduce_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T17:34:18.649408+00:00
-- url     : https://prove2.me/submissions/e1205ef5-d004-420b-84fc-62c75220a36d

import Mathlib.Tactic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5c.hex_df.Def_MinDegST_RegionProgram
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_23.hex_9b.Def_MinDegST_ReductionProgram
set_option maxHeartbeats 2000000

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

section rules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_mono {s : Stmt} {Q' : ℕ → Regs → Prop} (h : Runs V s σ Q)
    (hQ : ∀ k σ', Q k σ' → Q' k σ') : Runs V s σ Q' := by
  obtain ⟨k, σ', h1, h2⟩ := h
  exact ⟨k, σ', h1, hQ _ _ h2⟩

theorem r_seq {a b : Stmt}
    (h : Runs V a σ (fun k1 σ1 => Runs V b σ1 (fun k2 σ2 => Q (k1 + k2) σ2))) :
    Runs V (.seq a b) σ Q := by
  obtain ⟨k1, σ1, h1, k2, σ2, h2, hQ⟩ := h
  exact ⟨k1 + k2, σ2, .seq _ _ _ _ _ _ _ h1 h2, hQ⟩

theorem r_skip (h : Q 0 σ) : Runs V .skip σ Q := ⟨0, _, .skip σ, h⟩

theorem r_const {d : ℕ} {c : ℤ} (hv : c.natAbs ≤ V) (h : Q 1 (update σ d c)) :
    Runs V (.const d c) σ Q := ⟨1, _, .const d c σ hv, h⟩

theorem r_add {d a b : ℕ} (hv : (σ a + σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a + σ b))) :
    Runs V (.add d a b) σ Q := ⟨1, _, .add d a b σ hv, h⟩

theorem r_load {d a : ℕ} (h : Q 1 (update σ d (σ (σ a).toNat))) : Runs V (.load d a) σ Q :=
  ⟨1, _, .load d a σ, h⟩

theorem r_store {a s : ℕ} (h : Q 1 (update σ (σ a).toNat (σ s))) : Runs V (.store a s) σ Q :=
  ⟨1, _, .store a s σ, h⟩

theorem r_ifle {x y : ℕ} {a b : Stmt}
    (ht : σ x ≤ σ y → Runs V a σ (fun k σ' => Q (k + 1) σ'))
    (hf : ¬ σ x ≤ σ y → Runs V b σ (fun k σ' => Q (k + 2) σ')) : Runs V (.ifle x y a b) σ Q := by
  by_cases h : σ x ≤ σ y
  · obtain ⟨k, σ', h1, h2⟩ := ht h
    exact ⟨k + 1, σ', .ifle_t _ _ _ _ _ _ _ h h1, h2⟩
  · obtain ⟨k, σ', h1, h2⟩ := hf h
    exact ⟨k + 2, σ', .ifle_f _ _ _ _ _ _ _ h h1, h2⟩

end rules

/-- **While rule with an indexed invariant**: `I p σ` says that the invariant holds with
remaining potential `p` (for potentials that are not a function of the registers). -/
theorem r_whileP {V x y : ℕ} {body : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (I : ℕ → Regs → Prop) (p0 : ℕ) (h0 : I p0 σ)
    (hstep : ∀ p σ, I p σ → σ x < σ y →
      Runs V body σ (fun k σ' => ∃ p', I p' σ' ∧ k + 2 + p' ≤ p))
    (hQ : ∀ k p σ', I p σ' → ¬ σ' x < σ' y → k + p ≤ p0 + 1 → Q k σ') :
    Runs V (.whilelt x y body) σ Q := by
  have key : ∀ p σ, I p σ → ∃ k σ' p', Exec V (.whilelt x y body) σ k σ' ∧
      I p' σ' ∧ ¬ σ' x < σ' y ∧ k + p' ≤ p + 1 := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro σ hI
      by_cases hc : σ x < σ y
      · obtain ⟨k1, σ1, h1, p1, hI1, hk1⟩ := hstep p σ hI hc
        obtain ⟨k2, σ2, p2, h2, hI2, hc2, hk2⟩ := ih p1 (by omega) σ1 hI1
        exact ⟨k1 + k2 + 2, σ2, p2, .while_step _ _ _ _ _ _ _ _ hc h1 h2, hI2, hc2, by omega⟩
      · exact ⟨1, σ, p, .while_done _ _ _ _ hc, hI, hc, by omega⟩
  obtain ⟨k, σ', p', h1, h2, h3, h4⟩ := key p0 σ h0
  exact ⟨k, σ', h1, hQ k p' σ' h2 h3 h4⟩

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_addN {d a b : ℕ} (x y : ℕ) (ha : σ a = x) (hb : σ b = y) (hV : x + y ≤ V)
    (h : Q 1 (update σ d ((x + y : ℕ) : ℤ))) : Runs V (.add d a b) σ Q := by
  have e : σ a + σ b = ((x + y : ℕ) : ℤ) := by rw [ha, hb, Nat.cast_add]
  exact r_add (by rw [e, Int.natAbs_natCast]; exact hV) (by rw [e]; exact h)

/-- Load from the (natural) address held in register `a`. -/
theorem r_loadN {d a : ℕ} (x : ℕ) (v : ℤ) (ha : σ a = x) (hv : σ x = v)
    (h : Q 1 (update σ d v)) : Runs V (.load d a) σ Q := by
  refine r_load ?_
  rw [ha, Int.toNat_natCast, hv]
  exact h

/-- Store register `s` at the (natural) address held in register `a`. -/
theorem r_storeN {a s : ℕ} (x : ℕ) (v : ℤ) (ha : σ a = x) (hv : σ s = v)
    (h : Q 1 (update σ x v)) : Runs V (.store a s) σ Q := by
  refine r_store ?_
  rw [ha, Int.toNat_natCast, hv]
  exact h

end natRules

end MinDegST.RAM
end

section
/-! The abstract model of the region procedure on a rooted tree: connected node sets, the merge
step, and the union-find state with union by size. -/

set_option autoImplicit false

namespace MinDegST.Reg

open Function

/-! ## Rooted trees -/

/-! ## The merge step -/

/-! ## The family of classes -/

/-! ## The union-find state -/

section uf
variable {T cov : Finset ℕ} {pr up rep sz top : ℕ → ℕ}

end uf

/-! ## Ancestors, and the parent of the deeper top -/

section anc
variable {T S : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}

end anc

/-! ## One merge step from the invariant of the merge loop -/

end MinDegST.Reg
end

section
/-! The union-find part of the program: `find`, `cover`, `union`, `merge`. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

/-! ## Memory layout -/

/-! ## `find` -/

section findsec
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {cov : Finset ℕ} {up rep sz top : ℕ → ℕ} {qc : List ℕ} {σ : Regs}

end findsec

/-! ## `cover` and `union` -/

section uops
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {cov : Finset ℕ} {up rep sz top : ℕ → ℕ} {qc : List ℕ} {σ : Regs}

end uops

/-! ## `merge` -/

section msec
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj : ℕ → List ℕ} {path : ℕ → ℕ → Finset ℕ}

end msec

end MinDegST.Reg
end

section
/-! The region procedure on one molecule: breadth-first search, initial regions, the queue of
covered nodes, and the output of the regions. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

/-! ## Linked lists -/

section
variable {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}

/-! ## Breadth-first search -/

end
end MinDegST.Reg
end

section
/-! The rest of the region procedure on one molecule: initial regions, the queue of covered
nodes, the member lists and the output; and the statement about the whole procedure. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

section
variable {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}

/-! ## The frame of the whole procedure -/

/-! ## Initial regions -/

/-! ## The queue of covered nodes -/

/-! ## Member lists -/

end
end MinDegST.Reg
end

section
/-! The output of the regions of one molecule, and the specification of the whole procedure. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

theorem Seg.congr {σ σ' : Regs} {a : ℕ} {l : List ℕ} (h : Seg σ a l)
    (e : ∀ b, a ≤ b → b < a + l.length → σ' b = σ b) : Seg σ' a l := fun i hi => by
  rw [e _ (by omega) (by omega)]; exact h i hi

section
variable {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}

/-! ## Member lists -/

/-! ## Output -/

/-! ## The whole procedure -/

end
end MinDegST.Reg
end

section
/-! Building the adjacency lists from the input, and the final output block. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

/-! ## Adjacency lists of an edge list -/

theorem pairs_length (es : List (ℕ × ℕ)) : (pairs es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e t ih =>
    simp only [pairs, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      at ih ⊢
    omega

theorem pairs_append (a b : List (ℕ × ℕ)) : pairs (a ++ b) = pairs a ++ pairs b := by
  simp [pairs]

/-! ## Pushing onto a list -/

/-! ## Reading edges -/

/-! ## Set-up and output -/

end MinDegST.Reg
end

section
/-! Specification of the program for one molecule given by its local data. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

/-! ## The input -/

section
variable {V n H0 B Len : ℕ}

/-! ## Node records -/

/-! ## The forest edges -/

/-! ## All node records -/

/-! ## Parsing -/

end

/-! ## The program for one molecule -/

end MinDegST.Reg
end

section
/-! Specification of the program for the whole graph and a list of molecules. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

/-! ## The input -/

section
variable {V n H0 B Len : ℕ}

/-! ## Reading the two edge lists -/

end

/-! ## The molecule loop -/

section
variable {V n H0 B Len k free N off : ℕ} {es fs : List (ℕ × ℕ)} {ms : List (ℕ × ℕ × ℕ)}
variable {T : ℕ → Finset ℕ} {pr dep : ℕ → ℕ → ℕ} {path : ℕ → ℕ → ℕ → Finset ℕ}

end

/-! ## The whole program -/

end MinDegST.Reg
end

section
/-! The edge loops do not write above the heap. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

variable {V n H0 B Len : ℕ}

end MinDegST.Red
end

section
/-! Parsing the input of Lemma 14.4. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

variable {V n H0 B Len : ℕ}

end MinDegST.Red
end

section
/-! The reduction work list and the output of the kept forest edges. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

theorem rtree_ne {slk : ℕ → Prop} {X Y : ℕ → ℕ} {w : ℕ} {Z : List ℕ} (h : RTree slk X Y w Z) :
    ∃ tl, Z = w :: tl := by
  cases h with
  | leaf => exact ⟨[], rfl⟩
  | node _ Zx Zy => exact ⟨Zx ++ Zy, rfl⟩

theorem len_flat {slk : ℕ → Prop} {X Y : ℕ → ℕ} {p : List ℕ} {Ts : List (List ℕ)}
    (h : List.Forall₂ (RTree slk X Y) p Ts) : p.length ≤ Ts.flatten.length := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨tl, e⟩ := rtree_ne h
    rw [List.flatten_cons, e]
    simp only [List.length_cons, List.length_append]
    omega

theorem Seg.snoc2 {σ σ' : Regs} {a x y : ℕ} {l : List ℕ} (h : Seg σ a l)
    (e : ∀ b, a ≤ b → b < a + l.length → σ' b = σ b) (hx : σ' (a + l.length) = (x : ℤ))
    (hy : σ' (a + l.length + 1) = (y : ℤ)) : Seg σ' a (l ++ [x, y]) := by
  intro i hi
  simp only [List.length_append, List.length_cons, List.length_nil] at hi
  by_cases h1 : i < l.length
  · rw [List.getElem_append_left h1, e _ (by omega) (by omega)]
    exact h i h1
  · rw [List.getElem_append_right (by omega)]
    by_cases h2 : i = l.length
    · subst h2
      simpa using hx
    · have h3 : i = l.length + 1 := by omega
      subst h3
      simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [← Nat.add_assoc]
      exact hy

theorem RedPre.keep {n H0 V W k u : ℕ} {σ σ' : Regs} (h : RedPre n H0 V W k u σ)
    (e : RedKeep n W σ σ') : RedPre n H0 V W k u σ' := by
  have hH := h.base
  have hlo := h.lo
  have f : ∀ a, a ≠ 22 → a < 120 → σ' a = σ a := fun a h1 h2 => e a h1 (Or.inl h2) (by omega)
  refine ⟨h.base, h.lo, h.hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f 3 (by omega) (by omega)]; exact h.r3
  · rw [f 7 (by omega) (by omega)]; exact h.r7
  · rw [f 24 (by omega) (by omega)]; exact h.r24
  · rw [f 100 (by omega) (by omega)]; exact h.r100
  · rw [f 101 (by omega) (by omega)]; exact h.r101
  · rw [f 102 (by omega) (by omega)]; exact h.r102
  · rw [f 104 (by omega) (by omega)]; exact h.r104
  · rw [f 105 (by omega) (by omega)]; exact h.r105
  · rw [f 106 (by omega) (by omega)]; exact h.r106
  · rw [f 110 (by omega) (by omega)]; exact h.r110

/-- The state of the work list: `done` processed, `pend` waiting. -/
structure LS (n W : ℕ) (X Y A dF : ℕ → ℕ) (k : ℕ) (σ : Regs) (done pend : List ℕ) : Prop where
  head : σ 120 = (done.length : ℤ)
  tail : σ 121 = ((done.length + pend.length : ℕ) : ℤ)
  q : Seg σ (W + 4 * n) (done ++ pend)
  wp : σ 22 = ((W + 5 * n + 1 + (pairs (adds (fun v => dF v ≤ k) X Y done)).length : ℕ) : ℤ)
  out : Seg σ (W + 5 * n + 1) (pairs (adds (fun v => dF v ≤ k) X Y done))
  del : ∀ v < n, σ (W + 3 * n + v) =
    if v ∈ done ∧ ¬ dF v ≤ k then ((A v + 1 : ℕ) : ℤ) else 0

theorem adds_snoc (slk : ℕ → Prop) [DecidablePred slk] (X Y : ℕ → ℕ) (D : List ℕ) (w : ℕ) :
    adds slk X Y (D ++ [w]) = adds slk X Y D ++ if slk w then [] else [(X w, Y w)] := by
  unfold adds
  by_cases h : slk w <;> simp [h]

theorem pairs_adds_le (slk : ℕ → Prop) [DecidablePred slk] (X Y : ℕ → ℕ) (D : List ℕ) :
    (pairs (adds slk X Y D)).length ≤ 2 * D.length := by
  rw [pairs_length, adds, List.length_map]
  exact Nat.mul_le_mul_left 2 (List.length_filter_le _ _)

section
variable {n H0 V W k u : ℕ} {X Y A dF : ℕ → ℕ}

theorem node_spec {σ : Regs} {done rest : List ℕ} {w m : ℕ}
    (P : RedPre n H0 V W k u σ) (S : LS n W X Y A dF k σ done (w :: rest))
    (hw : w < n) (hnd : w ∉ done) (hm : m ≤ n) (hlen : done.length + 1 + rest.length ≤ m)
    (hlen2 : ¬ dF w ≤ k → done.length + 1 + rest.length + 2 ≤ m)
    (hdF : σ (H0 + 2 * n + w) = (dF w : ℤ)) (hdFV : dF w ≤ V)
    (hrec : ¬ dF w ≤ k → σ (W + w) = (X w : ℤ) ∧ σ (W + n + w) = (Y w : ℤ) ∧
      σ (W + 2 * n + w) = (A w : ℤ) ∧ X w < n ∧ Y w < n ∧ A w < n) :
    Runs V redNode σ (fun t σ' => t ≤ 30 ∧ RedKeep n W σ σ' ∧
      LS n W X Y A dF k σ' (done ++ [w]) (rest ++ if dF w ≤ k then [] else [X w, Y w])) := by
  have hH := P.base
  have hlo := P.lo
  have hhi := P.hi
  have h3 := P.r3
  have h7 := P.r7
  have h24 := P.r24
  have h120 := S.head
  have h121 := S.tail
  have h22 := S.wp
  have hol := pairs_adds_le (fun v => dF v ≤ k) X Y done
  have hdn : done.length < n := by omega
  have eq : σ (W + 4 * n + done.length) = (w : ℤ) := by
    have := S.q done.length (by simp)
    simpa using this
  unfold redNode
  refine r_seq (r_addN (W + 4 * n) done.length P.r105 h120 (by omega) ?_)
  refine r_seq (r_loadN (W + 4 * n + done.length) (w : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, eq]) ?_)
  refine r_seq (r_addN (H0 + 2 * n) w (by simp (disch := omega) only [update_of_ne, h7])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_loadN (H0 + 2 * n + w) (dF w : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, hdF]) ?_)
  obtain ⟨σ1, hσ1⟩ : ∃ σ1 : Regs, σ1 = update (update (update (update σ 123
      ((W + 4 * n + done.length : ℕ) : ℤ)) 122 (w : ℤ)) 123 ((H0 + 2 * n + w : ℕ) : ℤ)) 124
      (dF w : ℤ) := ⟨_, rfl⟩
  rw [← hσ1]
  have k1 : ∀ a, a ≠ 122 → a ≠ 123 → a ≠ 124 → σ1 a = σ a := by
    intro a a1 a2 a3
    rw [hσ1]
    simp only [update_of_ne a1, update_of_ne a2, update_of_ne a3]
  have q122 : σ1 122 = (w : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have q124 : σ1 124 = (dF w : ℤ) := by rw [hσ1, update_self]
  have q24 : σ1 24 = (k : ℤ) := by rw [k1 24 (by omega) (by omega) (by omega)]; exact h24
  -- the optional swap
  have hif : Runs V (.ifle 124 24 .skip redSwap) σ1 (fun t σ' => t ≤ 23 ∧ RedKeep n W σ σ' ∧
      σ' 120 = (done.length : ℤ) ∧
      σ' 121 = ((done.length + 1 + (rest ++ if dF w ≤ k then [] else [X w, Y w]).length : ℕ) : ℤ) ∧
      Seg σ' (W + 4 * n) (done ++ w :: (rest ++ if dF w ≤ k then [] else [X w, Y w])) ∧
      σ' 22 = ((W + 5 * n + 1 +
        (pairs (adds (fun v => dF v ≤ k) X Y (done ++ [w]))).length : ℕ) : ℤ) ∧
      Seg σ' (W + 5 * n + 1) (pairs (adds (fun v => dF v ≤ k) X Y (done ++ [w]))) ∧
      ∀ v < n, σ' (W + 3 * n + v) =
        if v ∈ done ++ [w] ∧ ¬ dF v ≤ k then ((A v + 1 : ℕ) : ℤ) else 0) := by
    refine r_ifle (fun hle => ?_) (fun hle => ?_)
    · have hs : dF w ≤ k := by
        rw [q124, q24] at hle; exact_mod_cast hle
      refine r_skip ?_
      have ead : adds (fun v => dF v ≤ k) X Y (done ++ [w])
          = adds (fun v => dF v ≤ k) X Y done := by
        rw [adds_snoc, if_pos hs, List.append_nil]
      rw [if_pos hs, List.append_nil, ead]
      refine ⟨by omega, fun a a1 a2 _ => k1 a (by omega) (by omega) (by omega), ?_, ?_, ?_, ?_, ?_,
        fun v hv => ?_⟩
      · rw [k1 120 (by omega) (by omega) (by omega)]; exact h120
      · rw [k1 121 (by omega) (by omega) (by omega), h121, List.length_cons]
        congr 1; omega
      · exact S.q.congr (fun b h1 _ => k1 b (by omega) (by omega) (by omega))
      · rw [k1 22 (by omega) (by omega) (by omega)]; exact h22
      · exact S.out.congr (fun b h1 _ => k1 b (by omega) (by omega) (by omega))
      · rw [k1 _ (by omega) (by omega) (by omega), S.del v hv]
        refine if_congr ?_ rfl rfl
        constructor
        · exact fun h => ⟨List.mem_append_left _ h.1, h.2⟩
        · rintro ⟨h1, h2⟩
          rcases List.mem_append.1 h1 with h1 | h1
          · exact ⟨h1, h2⟩
          · rw [List.mem_singleton] at h1
            exact absurd (h1 ▸ hs) h2
    · have hs : ¬ dF w ≤ k := by
        rw [q124, q24] at hle
        exact fun h => hle (by exact_mod_cast h)
      obtain ⟨hX, hY, hA, hXn, hYn, hAn⟩ := hrec hs
      have hlen3 := hlen2 hs
      obtain ⟨O, hO⟩ : ∃ O, O = W + 5 * n + 1 +
          (pairs (adds (fun v => dF v ≤ k) X Y done)).length := ⟨_, rfl⟩
      rw [← hO] at h22
      have hOV : O + 2 ≤ V := by omega
      have hOlo : W + 5 * n + 1 ≤ O := by omega
      obtain ⟨tl, htl⟩ : ∃ tl, tl = done.length + (rest.length + 1) := ⟨_, rfl⟩
      have h121' : σ 121 = (tl : ℤ) := by rw [h121, htl, List.length_cons]
      have htlm : tl + 2 ≤ n := by omega
      unfold redSwap
      have s100 : σ1 100 = (W : ℤ) := by
        rw [k1 100 (by omega) (by omega) (by omega)]; exact P.r100
      have s101 : σ1 101 = ((W + n : ℕ) : ℤ) := by
        rw [k1 101 (by omega) (by omega) (by omega)]; exact P.r101
      have s102 : σ1 102 = ((W + 2 * n : ℕ) : ℤ) := by
        rw [k1 102 (by omega) (by omega) (by omega)]; exact P.r102
      have s104 : σ1 104 = ((W + 3 * n : ℕ) : ℤ) := by
        rw [k1 104 (by omega) (by omega) (by omega)]; exact P.r104
      have s105 : σ1 105 = ((W + 4 * n : ℕ) : ℤ) := by
        rw [k1 105 (by omega) (by omega) (by omega)]; exact P.r105
      have s3 : σ1 3 = ((1 : ℕ) : ℤ) := by rw [k1 3 (by omega) (by omega) (by omega)]; exact h3
      have s22 : σ1 22 = (O : ℤ) := by rw [k1 22 (by omega) (by omega) (by omega)]; exact h22
      have s121 : σ1 121 = (tl : ℤ) := by
        rw [k1 121 (by omega) (by omega) (by omega)]; exact h121'
      have sX : σ1 (W + w) = (X w : ℤ) := by
        rw [k1 _ (by omega) (by omega) (by omega)]; exact hX
      have sY : σ1 (W + n + w) = (Y w : ℤ) := by
        rw [k1 _ (by omega) (by omega) (by omega)]; exact hY
      have sA : σ1 (W + 2 * n + w) = (A w : ℤ) := by
        rw [k1 _ (by omega) (by omega) (by omega)]; exact hA
      refine r_seq (r_addN W w s100 q122 (by omega) ?_)
      refine r_seq (r_loadN (W + w) (X w : ℤ) (update_self ..)
        (by simp (disch := omega) only [update_of_ne, sX]) ?_)
      refine r_seq (r_addN (W + n) w (by simp (disch := omega) only [update_of_ne, s101])
        (by simp (disch := omega) only [update_of_ne, q122]) (by omega) ?_)
      refine r_seq (r_loadN (W + n + w) (Y w : ℤ) (update_self ..)
        (by simp (disch := omega) only [update_of_ne, sY]) ?_)
      refine r_seq (r_addN (W + 2 * n) w (by simp (disch := omega) only [update_of_ne, s102])
        (by simp (disch := omega) only [update_of_ne, q122]) (by omega) ?_)
      refine r_seq (r_loadN (W + 2 * n + w) (A w : ℤ) (update_self ..)
        (by simp (disch := omega) only [update_of_ne, sA]) ?_)
      refine r_seq (r_addN (W + 3 * n) w (by simp (disch := omega) only [update_of_ne, s104])
        (by simp (disch := omega) only [update_of_ne, q122]) (by omega) ?_)
      refine r_seq (r_addN (A w) 1 (by simp (disch := omega) only [update_of_ne, update_self])
        (by simp (disch := omega) only [update_of_ne, s3]) (by omega) ?_)
      refine r_seq (r_storeN (W + 3 * n + w) ((A w + 1 : ℕ) : ℤ)
        (by simp (disch := omega) only [update_of_ne, update_self])
        (by simp (disch := omega) only [update_self]) ?_)
      refine r_seq (r_storeN O (X w : ℤ) (by simp (disch := omega) only [update_of_ne, s22])
        (by simp (disch := omega) only [update_of_ne, update_self]) ?_)
      refine r_seq (r_addN O 1 (by simp (disch := omega) only [update_of_ne, s22])
        (by simp (disch := omega) only [update_of_ne, s3]) (by omega) ?_)
      refine r_seq (r_storeN (O + 1) (Y w : ℤ) (by simp (disch := omega) only [update_self])
        (by simp (disch := omega) only [update_of_ne, update_self]) ?_)
      refine r_seq (r_addN (O + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
        (by simp (disch := omega) only [update_of_ne, s3]) (by omega) ?_)
      refine r_seq (r_addN (W + 4 * n) tl (by simp (disch := omega) only [update_of_ne, s105])
        (by simp (disch := omega) only [update_of_ne, s121]) (by omega) ?_)
      refine r_seq (r_storeN (W + 4 * n + tl) (X w : ℤ)
        (by simp (disch := omega) only [update_self])
        (by simp (disch := omega) only [update_of_ne, update_self]) ?_)
      refine r_seq (r_addN tl 1 (by simp (disch := omega) only [update_of_ne, s121])
        (by simp (disch := omega) only [update_of_ne, s3]) (by omega) ?_)
      refine r_seq (r_addN (W + 4 * n) (tl + 1)
        (by simp (disch := omega) only [update_of_ne, s105])
        (by simp (disch := omega) only [update_self]) (by omega) ?_)
      refine r_seq (r_storeN (W + 4 * n + (tl + 1)) (Y w : ℤ)
        (by simp (disch := omega) only [update_self])
        (by simp (disch := omega) only [update_of_ne, update_self]) ?_)
      refine r_addN (tl + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
        (by simp (disch := omega) only [update_of_ne, s3]) (by omega) ?_
      refine ⟨by omega, ?_⟩
      have key : ∀ τ : Regs, (∀ a, a ≠ 22 → (a < 123 ∨ 128 ≤ a ∨ a = 124) → a ≠ 121 →
            a ≠ W + 3 * n + w → a ≠ O → a ≠ O + 1 → a ≠ W + 4 * n + tl →
            a ≠ W + 4 * n + (tl + 1) → τ a = σ1 a) →
          τ (W + 3 * n + w) = ((A w + 1 : ℕ) : ℤ) → τ O = (X w : ℤ) → τ (O + 1) = (Y w : ℤ) →
          τ (W + 4 * n + tl) = (X w : ℤ) → τ (W + 4 * n + (tl + 1)) = (Y w : ℤ) →
          τ 22 = ((O + 1 + 1 : ℕ) : ℤ) → τ 121 = ((tl + 1 + 1 : ℕ) : ℤ) →
          RedKeep n W σ τ ∧ τ 120 = (done.length : ℤ) ∧
          τ 121 = ((done.length + 1 +
            (rest ++ if dF w ≤ k then [] else [X w, Y w]).length : ℕ) : ℤ) ∧
          Seg τ (W + 4 * n) (done ++ w :: (rest ++ if dF w ≤ k then [] else [X w, Y w])) ∧
          τ 22 = ((W + 5 * n + 1 +
            (pairs (adds (fun v => dF v ≤ k) X Y (done ++ [w]))).length : ℕ) : ℤ) ∧
          Seg τ (W + 5 * n + 1) (pairs (adds (fun v => dF v ≤ k) X Y (done ++ [w]))) ∧
          ∀ v < n, τ (W + 3 * n + v) =
            if v ∈ done ++ [w] ∧ ¬ dF v ≤ k then ((A v + 1 : ℕ) : ℤ) else 0 := by
        intro τ kτ vdel vo0 vo1 vq0 vq1 v22 v121
        have ead : pairs (adds (fun v => dF v ≤ k) X Y (done ++ [w]))
            = pairs (adds (fun v => dF v ≤ k) X Y done) ++ [X w, Y w] := by
          rw [adds_snoc, if_neg hs, pairs_append]
          rfl
        rw [if_neg hs, ead]
        have kk : ∀ a, a ≠ 22 → (a < 120 ∨ 128 ≤ a) → a < W + 3 * n → τ a = σ a := by
          intro a a1 a2 a3
          rw [kτ a a1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
          exact k1 a (by omega) (by omega) (by omega)
        refine ⟨kk, ?_, ?_, ?_, ?_, ?_, fun v hv => ?_⟩
        · rw [kτ 120 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega), k1 120 (by omega) (by omega) (by omega)]
          exact h120
        · rw [v121, htl]
          congr 1
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        · have e : done ++ w :: (rest ++ [X w, Y w]) = (done ++ w :: rest) ++ [X w, Y w] := by
            simp
          have el : (done ++ w :: rest).length = tl := by
            rw [htl]; simp
          rw [e]
          refine Seg.snoc2 S.q (fun b h1 h2 => ?_) (by rw [el]; exact vq0)
            (by rw [el, Nat.add_assoc]; exact vq1)
          rw [el] at h2
          rw [kτ b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)]
          exact k1 b (by omega) (by omega) (by omega)
        · rw [v22, hO]
          congr 1
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        · refine Seg.snoc2 S.out (fun b h1 h2 => ?_) (by rw [← hO]; exact vo0)
            (by rw [← hO]; exact vo1)
          rw [← hO] at h2
          rw [kτ b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)]
          exact k1 b (by omega) (by omega) (by omega)
        · by_cases hvw : v = w
          · rw [hvw, if_pos ⟨by simp, hs⟩]; exact vdel
          · rw [kτ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega), k1 _ (by omega) (by omega) (by omega), S.del v hv]
            refine if_congr ?_ rfl rfl
            simp [hvw]
      refine key _ (fun a a1 a2 a3 a4 a5 a6 a7 a8 => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · have b : a ≠ 123 ∧ a ≠ 125 ∧ a ≠ 126 ∧ a ≠ 127 := by
          clear * - a2
          omega
        obtain ⟨b1, b2, b3, b4⟩ := b
        simp only [update_of_ne a1, update_of_ne a3, update_of_ne a4, update_of_ne a5,
          update_of_ne a6, update_of_ne a7, update_of_ne a8, update_of_ne b1, update_of_ne b2,
          update_of_ne b3, update_of_ne b4]
      all_goals simp (disch := omega) only [update_of_ne, update_self]
  refine r_seq (r_mono hif ?_)
  rintro t σ2 ⟨ht, kk, e120, e121, eq2, e22, eout, edel⟩
  have e3 : σ2 3 = ((1 : ℕ) : ℤ) := by
    rw [kk 3 (by omega) (by omega) (by omega)]; exact h3
  refine r_addN done.length 1 e120 e3 (by omega) ?_
  obtain ⟨σ3, hσ3⟩ : ∃ σ3 : Regs, σ3 = update σ2 120 ((done.length + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hσ3]
  have k3 : ∀ a, a ≠ 120 → σ3 a = σ2 a := fun a ha => by rw [hσ3, update_of_ne ha]
  refine ⟨by clear * - ht; omega, ?_, ?_⟩
  · intro a a1 a2 a3
    rw [k3 a (by omega)]
    exact kk a a1 a2 a3
  · refine ⟨?_, ?_, ?_, ?_, ?_, fun v hv => ?_⟩
    · rw [hσ3, update_self, List.length_append, List.length_singleton]
    · rw [k3 121 (by omega), e121]; simp
    · rw [List.append_assoc, List.singleton_append]
      exact eq2.congr (fun b h1 _ => k3 b (by omega))
    · rw [k3 22 (by omega)]; exact e22
    · exact eout.congr (fun b h1 _ => k3 b (by omega))
    · rw [k3 _ (by omega)]; exact edel v hv

theorem chk_reduce_spec {σ : Regs} (P : RedPre n H0 V W k u σ) {Z : List ℕ}
    (hZ : RTree (fun v => dF v ≤ k) X Y u Z) (hZnd : Z.Nodup) (hZn : ∀ z ∈ Z, z < n)
    (hdel : ∀ v < n, σ (W + 3 * n + v) = 0)
    (hdF : ∀ z ∈ Z, σ (H0 + 2 * n + z) = (dF z : ℤ) ∧ dF z ≤ V)
    (hrec : ∀ z ∈ Z, ¬ dF z ≤ k → σ (W + z) = (X z : ℤ) ∧ σ (W + n + z) = (Y z : ℤ) ∧
      σ (W + 2 * n + z) = (A z : ℤ) ∧ X z < n ∧ Y z < n ∧ A z < n) :
    Runs V reduce σ (fun t σ' => t ≤ 32 * Z.length + 10 ∧ RedKeep n W σ σ' ∧
      ∃ D : List ℕ, D.Perm Z ∧
        σ' 22 = ((W + 5 * n + 1 +
          (pairs (adds (fun v => dF v ≤ k) X Y D)).length : ℕ) : ℤ) ∧
        Seg σ' (W + 5 * n + 1) (pairs (adds (fun v => dF v ≤ k) X Y D)) ∧
        ∀ v < n, σ' (W + 3 * n + v) =
          if v ∈ D ∧ ¬ dF v ≤ k then ((A v + 1 : ℕ) : ℤ) else 0) := by
  have hH := P.base
  have hlo := P.lo
  have hhi := P.hi
  have h3 := P.r3
  have hZlen : Z.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hZnd]
    have : Z.toFinset ⊆ Finset.range n := fun v hv =>
      Finset.mem_range.2 (hZn v (List.mem_toFinset.1 hv))
    simpa using Finset.card_le_card this
  have huZ : u ∈ Z := by
    obtain ⟨tl, e⟩ := rtree_ne hZ
    rw [e]; simp
  have hun := hZn u huZ
  unfold reduce redInit
  refine r_seq ?_
  refine r_seq (r_storeN (W + 4 * n) (u : ℤ) P.r105 P.r110 ?_)
  refine r_seq (r_const (by simp) ?_)
  refine r_seq (r_const (by simp; omega) ?_)
  refine r_addN (W + 5 * n) 1 (by simp (disch := omega) only [update_of_ne, P.r106])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_
  obtain ⟨σ1, hσ1⟩ : ∃ σ1 : Regs, σ1 = update (update (update (update σ (W + 4 * n) (u : ℤ))
      120 0) 121 1) 22 ((W + 5 * n + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hσ1]
  have k1 : ∀ a, a ≠ 22 → a ≠ 120 → a ≠ 121 → a ≠ W + 4 * n → σ1 a = σ a := by
    intro a a1 a2 a3 a4
    rw [hσ1]
    simp only [update_of_ne a1, update_of_ne a2, update_of_ne a3, update_of_ne a4]
  have keep1 : RedKeep n W σ σ1 := fun a a1 a2 a3 => k1 a a1 (by omega) (by omega) (by omega)
  have S1 : LS n W X Y A dF k σ1 [] [u] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun v hv => ?_⟩
    · rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]; simp
    · rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]; simp
    · intro i hi
      have : i = 0 := by simpa using hi
      subst this
      rw [hσ1]
      simp (disch := omega) only [update_of_ne, Nat.add_zero, List.nil_append,
        List.getElem_cons_zero, update_self]
    · rw [hσ1, update_self]; simp [adds, pairs]
    · simp [adds, pairs, Seg]
    · rw [k1 _ (by omega) (by omega) (by omega) (by omega), hdel v hv]
      simp
  refine r_mono (r_whileP (fun p τ => RedKeep n W σ τ ∧ ∃ (done pend : List ℕ)
      (Ts : List (List ℕ)), List.Forall₂ (RTree (fun v => dF v ≤ k) X Y) pend Ts ∧
      (done ++ Ts.flatten).Perm Z ∧ LS n W X Y A dF k τ done pend ∧
      32 * (Z.length - done.length) ≤ p)
    (32 * Z.length)
    (Q := fun t σ' => t ≤ 32 * Z.length + 1 ∧ RedKeep n W σ σ' ∧
      ∃ D : List ℕ, D.Perm Z ∧
        σ' 22 = ((W + 5 * n + 1 +
          (pairs (adds (fun v => dF v ≤ k) X Y D)).length : ℕ) : ℤ) ∧
        Seg σ' (W + 5 * n + 1) (pairs (adds (fun v => dF v ≤ k) X Y D)) ∧
        ∀ v < n, σ' (W + 3 * n + v) =
          if v ∈ D ∧ ¬ dF v ≤ k then ((A v + 1 : ℕ) : ℤ) else 0)
    ?_ ?_ ?_) (fun t σ' h => ⟨by have := h.1; omega, h.2⟩)
  · exact ⟨keep1, [], [u], [Z], .cons hZ .nil, by simp, S1, by simp⟩
  · rintro p τ ⟨kτ, done, pend, Ts, hf, hperm, S, hp⟩ hlt
    have hne : pend ≠ [] := by
      intro e
      rw [S.head, S.tail, e] at hlt
      simp at hlt
    cases hf with
    | nil => exact absurd rfl hne
    | @cons w T rest Trest hT hrest =>
      have hwT : w ∈ T := by
        obtain ⟨tl, e⟩ := rtree_ne hT
        rw [e]; simp
      have hmemZ : ∀ z ∈ done ++ (T :: Trest).flatten, z ∈ Z := fun z hz => hperm.mem_iff.1 hz
      have hwZ : w ∈ Z := hmemZ w (List.mem_append_right _ (by
        rw [List.flatten_cons]; exact List.mem_append_left _ hwT))
      have hnd : (done ++ (T :: Trest).flatten).Nodup := hperm.nodup_iff.2 hZnd
      have hwd : w ∉ done := by
        intro h
        rw [List.nodup_append] at hnd
        exact hnd.2.2 w h w (by rw [List.flatten_cons]; exact List.mem_append_left _ hwT) rfl
      have hlenZ := hperm.length_eq
      rw [List.length_append, List.flatten_cons, List.length_append] at hlenZ
      have hrl := len_flat hrest
      have hTlen : 1 ≤ T.length := by
        obtain ⟨tl, e⟩ := rtree_ne hT
        rw [e]; simp
      have h2 : ¬ dF w ≤ k → done.length + 1 + rest.length + 2 ≤ Z.length := by
        intro hs
        cases hT with
        | leaf _ h => exact absurd h hs
        | node _ Zx Zy _ hx hy =>
          obtain ⟨tx, ex⟩ := rtree_ne hx
          obtain ⟨ty, ey⟩ := rtree_ne hy
          rw [ex, ey] at hlenZ
          simp only [List.length_cons, List.length_append] at hlenZ
          omega
      have Pτ := P.keep kτ
      have hwn := hZn w hwZ
      have hdFτ : τ (H0 + 2 * n + w) = (dF w : ℤ) := by
        rw [kτ _ (by omega) (by omega) (by omega)]; exact (hdF w hwZ).1
      refine r_mono (node_spec (m := Z.length) Pτ S hwn hwd hZlen (by omega) h2 hdFτ
        (hdF w hwZ).2 (fun hs => ?_)) ?_
      · obtain ⟨a, b, c, d, e, f⟩ := hrec w hwZ hs
        refine ⟨?_, ?_, ?_, d, e, f⟩
        · rw [kτ _ (by omega) (by omega) (by omega)]; exact a
        · rw [kτ _ (by omega) (by omega) (by omega)]; exact b
        · rw [kτ _ (by omega) (by omega) (by omega)]; exact c
      rintro t τ' ⟨ht, kk, S'⟩
      have hkk : RedKeep n W σ τ' := fun a a1 a2 a3 => (kk a a1 a2 a3).trans (kτ a a1 a2 a3)
      refine ⟨32 * (Z.length - (done ++ [w]).length), ⟨hkk, done ++ [w], rest ++ if dF w ≤ k then [] else [X w, Y w], ?_⟩, ?_⟩
      swap
      · rw [List.length_append, List.length_singleton]
        omega
      by_cases hs : dF w ≤ k
      · rw [if_pos hs, List.append_nil] at S'
        rw [if_pos hs, List.append_nil]
        refine ⟨Trest, hrest, ?_, S', le_rfl⟩
        have e : T = [w] := by
          cases hT with
          | leaf => rfl
          | node _ _ _ h => exact absurd hs h
        rw [e] at hperm
        simpa using hperm
      · rw [if_neg hs] at S'
        rw [if_neg hs]
        cases hT with
        | leaf _ h => exact absurd h hs
        | node _ Zx Zy _ hx hy =>
          refine ⟨Trest ++ [Zx, Zy], List.rel_append hrest (.cons hx (.cons hy .nil)), ?_, S',
            le_rfl⟩
          refine List.Perm.trans ?_ hperm
          simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
            List.append_assoc, List.cons_append, List.nil_append]
          refine List.Perm.append_left _ (List.Perm.cons _ ?_)
          rw [← List.append_assoc Zx]
          exact List.perm_append_comm
  · rintro t p τ ⟨kτ, done, pend, Ts, hf, hperm, S, hp⟩ hnlt ht
    have he : pend = [] := by
      rw [S.head, S.tail] at hnlt
      have h : ¬ done.length < done.length + pend.length := by exact_mod_cast hnlt
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst he
    cases hf
    rw [List.flatten_nil, List.append_nil] at hperm
    exact ⟨by omega, kτ, done, hperm, S.wp, S.out, S.del⟩

end

/-! ## The kept forest edges -/

/-! ## The length cell -/

end MinDegST.Red
end

theorem solution : type_of% @MinDegST.Red.chk_reduce_spec := @MinDegST.Red.chk_reduce_spec
