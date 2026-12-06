-- Prove2me | solution 1 for ErdosHajnal.prime_six_leaffree_classification
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-06T02:00:54.341999+00:00
-- url     : https://prove2.me/submissions/27a0b79b-79f6-4851-86ce-ed35519f698b

import Mathlib
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime
import Definitions.hex_f6.hex_41.Def_ErdosHajnal_SixGraphs

set_option autoImplicit false

open SimpleGraph

namespace PrimeSixProof

private def bit6 (m : Nat) (i : Fin 6) : Bool :=
  (m >>> i.val) % 2 == 1

private def countBits6 (m : Nat) : Nat :=
  (List.finRange 6).countP (bit6 m)

private def adj6Raw (mask : Fin 128) (a b : Nat) : Bool :=
  match a, b with
  | 0, 1 => true
  | 0, 2 => true
  | 0, 3 => false
  | 0, 4 => false
  | 0, 5 => false
  | 1, 2 => mask.val % 2 == 1
  | 1, 3 => true
  | 1, 4 => (mask.val >>> 1) % 2 == 1
  | 1, 5 => (mask.val >>> 2) % 2 == 1
  | 2, 3 => false
  | 2, 4 => (mask.val >>> 3) % 2 == 1
  | 2, 5 => (mask.val >>> 4) % 2 == 1
  | 3, 4 => true
  | 3, 5 => (mask.val >>> 5) % 2 == 1
  | 4, 5 => (mask.val >>> 6) % 2 == 1
  | _, _ => false

private def adj6 (mask : Fin 128) (i j : Fin 6) : Bool :=
  if i.val < j.val then adj6Raw mask i.val j.val
  else if j.val < i.val then adj6Raw mask j.val i.val
  else false

private def degBool6 (mask : Fin 128) (v : Fin 6) : Nat :=
  (List.finRange 6).countP (fun u => adj6 mask v u)

private def sixAdjBool (k : Fin 6) (i j : Fin 6) : Bool :=
  decide ((ErdosHajnal.sixGraph k).Adj i j)

private inductive Witness6 where
  | badDeg (v : Fin 6) : Witness6
  | mod (m : Nat) : Witness6
  | iso (k : Fin 6) (p0 p1 p2 p3 p4 p5 : Fin 6) : Witness6

private def witness6 (mask : Fin 128) : Witness6 :=
  match mask.val with
  | 0 => Witness6.badDeg 2
  | 1 => Witness6.badDeg 4
  | 2 => Witness6.badDeg 2
  | 3 => Witness6.badDeg 1
  | 4 => Witness6.badDeg 2
  | 5 => Witness6.badDeg 1
  | 6 => Witness6.badDeg 1
  | 7 => Witness6.badDeg 1
  | 8 => Witness6.badDeg 5
  | 9 => Witness6.badDeg 5
  | 10 => Witness6.badDeg 5
  | 11 => Witness6.badDeg 1
  | 12 => Witness6.badDeg 5
  | 13 => Witness6.badDeg 1
  | 14 => Witness6.badDeg 1
  | 15 => Witness6.badDeg 1
  | 16 => Witness6.badDeg 4
  | 17 => Witness6.badDeg 4
  | 18 => Witness6.badDeg 5
  | 19 => Witness6.badDeg 1
  | 20 => Witness6.badDeg 4
  | 21 => Witness6.badDeg 1
  | 22 => Witness6.badDeg 1
  | 23 => Witness6.badDeg 1
  | 24 => Witness6.badDeg 5
  | 25 => Witness6.badDeg 2
  | 26 => Witness6.badDeg 5
  | 27 => Witness6.badDeg 1
  | 28 => Witness6.mod 33
  | 29 => Witness6.badDeg 1
  | 30 => Witness6.badDeg 1
  | 31 => Witness6.badDeg 1
  | 32 => Witness6.badDeg 2
  | 33 => Witness6.badDeg 4
  | 34 => Witness6.badDeg 2
  | 35 => Witness6.badDeg 1
  | 36 => Witness6.badDeg 2
  | 37 => Witness6.badDeg 1
  | 38 => Witness6.badDeg 1
  | 39 => Witness6.badDeg 1
  | 40 => Witness6.badDeg 5
  | 41 => Witness6.badDeg 5
  | 42 => Witness6.badDeg 5
  | 43 => Witness6.badDeg 1
  | 44 => Witness6.iso 2 3 1 2 0 4 5
  | 45 => Witness6.badDeg 1
  | 46 => Witness6.badDeg 1
  | 47 => Witness6.badDeg 1
  | 48 => Witness6.badDeg 4
  | 49 => Witness6.badDeg 4
  | 50 => Witness6.iso 2 3 1 2 0 5 4
  | 51 => Witness6.badDeg 1
  | 52 => Witness6.badDeg 4
  | 53 => Witness6.badDeg 1
  | 54 => Witness6.badDeg 1
  | 55 => Witness6.badDeg 1
  | 56 => Witness6.mod 48
  | 57 => Witness6.badDeg 2
  | 58 => Witness6.iso 4 4 2 0 1 3 5
  | 59 => Witness6.badDeg 1
  | 60 => Witness6.iso 4 4 2 0 1 5 3
  | 61 => Witness6.badDeg 1
  | 62 => Witness6.badDeg 1
  | 63 => Witness6.badDeg 1
  | 64 => Witness6.badDeg 2
  | 65 => Witness6.badDeg 5
  | 66 => Witness6.badDeg 2
  | 67 => Witness6.badDeg 1
  | 68 => Witness6.badDeg 2
  | 69 => Witness6.badDeg 1
  | 70 => Witness6.badDeg 1
  | 71 => Witness6.badDeg 1
  | 72 => Witness6.badDeg 5
  | 73 => Witness6.badDeg 5
  | 74 => Witness6.badDeg 4
  | 75 => Witness6.badDeg 1
  | 76 => Witness6.mod 40
  | 77 => Witness6.badDeg 1
  | 78 => Witness6.badDeg 1
  | 79 => Witness6.badDeg 1
  | 80 => Witness6.iso 0 0 4 5 2 3 1
  | 81 => Witness6.iso 2 5 0 1 4 2 3
  | 82 => Witness6.iso 2 3 1 2 5 0 4
  | 83 => Witness6.badDeg 1
  | 84 => Witness6.iso 1 1 3 5 2 4 0
  | 85 => Witness6.badDeg 1
  | 86 => Witness6.badDeg 1
  | 87 => Witness6.badDeg 1
  | 88 => Witness6.iso 2 3 2 1 4 0 5
  | 89 => Witness6.badDeg 2
  | 90 => Witness6.badDeg 4
  | 91 => Witness6.badDeg 1
  | 92 => Witness6.iso 4 4 0 2 5 1 3
  | 93 => Witness6.badDeg 1
  | 94 => Witness6.badDeg 1
  | 95 => Witness6.badDeg 1
  | 96 => Witness6.badDeg 2
  | 97 => Witness6.mod 5
  | 98 => Witness6.badDeg 2
  | 99 => Witness6.badDeg 1
  | 100 => Witness6.badDeg 2
  | 101 => Witness6.badDeg 1
  | 102 => Witness6.badDeg 1
  | 103 => Witness6.badDeg 1
  | 104 => Witness6.iso 2 2 3 4 1 0 5
  | 105 => Witness6.iso 3 4 2 3 1 0 5
  | 106 => Witness6.badDeg 4
  | 107 => Witness6.badDeg 1
  | 108 => Witness6.mod 40
  | 109 => Witness6.badDeg 1
  | 110 => Witness6.badDeg 1
  | 111 => Witness6.badDeg 1
  | 112 => Witness6.iso 2 2 3 4 1 5 0
  | 113 => Witness6.iso 3 4 2 3 1 5 0
  | 114 => Witness6.mod 24
  | 115 => Witness6.badDeg 1
  | 116 => Witness6.badDeg 5
  | 117 => Witness6.badDeg 1
  | 118 => Witness6.badDeg 1
  | 119 => Witness6.badDeg 1
  | 120 => Witness6.mod 48
  | 121 => Witness6.badDeg 2
  | 122 => Witness6.badDeg 4
  | 123 => Witness6.badDeg 1
  | 124 => Witness6.badDeg 5
  | 125 => Witness6.badDeg 1
  | 126 => Witness6.badDeg 1
  | 127 => Witness6.badDeg 1
  | _ => Witness6.badDeg 0

private def isModuleBool6 (mask : Fin 128) (m : Nat) : Bool :=
  decide (2 ≤ countBits6 m ∧ countBits6 m ≤ 5) &&
  (List.finRange 6).all fun x =>
    bit6 m x ||
    (List.finRange 6).all (fun y => !bit6 m y || adj6 mask x y) ||
    (List.finRange 6).all (fun y => !bit6 m y || !adj6 mask x y)

private def isIsoBool6 (mask : Fin 128) (k : Fin 6) (f : Fin 6 → Fin 6) : Bool :=
  (List.finRange 6).all (fun a => (List.finRange 6).all (fun b => decide (f a = f b → a = b))) &&
  (List.finRange 6).all (fun a => (List.finRange 6).all (fun b => adj6 mask a b == sixAdjBool k (f a) (f b)))

private def checkWitness6 (mask : Fin 128) : Bool :=
  match witness6 mask with
  | .badDeg v => decide (degBool6 mask v ≠ 2 ∧ degBool6 mask v ≠ 3)
  | .mod m => isModuleBool6 mask m
  | .iso k p0 p1 p2 p3 p4 p5 => isIsoBool6 mask k ![p0, p1, p2, p3, p4, p5]

private theorem all_witness6_ok : ∀ mask : Fin 128, checkWitness6 mask = true := by
  decide

private def pack7 (p0 p1 p2 p3 p4 p5 p6 : Bool) : Nat :=
  (if p0 then 1 else 0) + (if p1 then 2 else 0) + (if p2 then 4 else 0) +
  (if p3 then 8 else 0) + (if p4 then 16 else 0) + (if p5 then 32 else 0) +
  (if p6 then 64 else 0)

private theorem pack7_spec (p0 p1 p2 p3 p4 p5 p6 : Bool) :
    pack7 p0 p1 p2 p3 p4 p5 p6 < 128 ∧
    (pack7 p0 p1 p2 p3 p4 p5 p6 % 2 == 1) = p0 ∧
    ((pack7 p0 p1 p2 p3 p4 p5 p6 >>> 1) % 2 == 1) = p1 ∧
    ((pack7 p0 p1 p2 p3 p4 p5 p6 >>> 2) % 2 == 1) = p2 ∧
    ((pack7 p0 p1 p2 p3 p4 p5 p6 >>> 3) % 2 == 1) = p3 ∧
    ((pack7 p0 p1 p2 p3 p4 p5 p6 >>> 4) % 2 == 1) = p4 ∧
    ((pack7 p0 p1 p2 p3 p4 p5 p6 >>> 5) % 2 == 1) = p5 ∧
    ((pack7 p0 p1 p2 p3 p4 p5 p6 >>> 6) % 2 == 1) = p6 := by
  cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;> cases p6 <;> decide

private def sixComplTarget : Fin 6 → Fin 6
  | ⟨0, _⟩ => 5
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 0

private def sixComplPerm : Fin 6 → Fin 6 → Fin 6
  | ⟨0, _⟩ => ![0, 3, 4, 5, 2, 1]
  | ⟨1, _⟩ => ![4, 2, 3, 5, 1, 0]
  | ⟨2, _⟩ => ![4, 5, 0, 2, 1, 3]
  | ⟨3, _⟩ => ![1, 2, 5, 4, 3, 0]
  | ⟨4, _⟩ => ![2, 3, 4, 5, 1, 0]
  | ⟨5, _⟩ => ![0, 4, 5, 2, 1, 3]

private theorem sixCompl_ok :
    ∀ k : Fin 6,
      (∀ a b : Fin 6, sixComplPerm k a = sixComplPerm k b → a = b) ∧
      (∀ a b : Fin 6, (ErdosHajnal.sixGraph k)ᶜ.Adj a b ↔
        (ErdosHajnal.sixGraph (sixComplTarget k)).Adj (sixComplPerm k a) (sixComplPerm k b)) := by
  decide

private lemma sixGraph_compl_iso (k : Fin 6) :
    Nonempty ((ErdosHajnal.sixGraph k)ᶜ ≃g ErdosHajnal.sixGraph (sixComplTarget k)) := by
  rcases sixCompl_ok k with ⟨hinj, hmap⟩
  let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective (sixComplPerm k) (Finite.injective_iff_bijective.mp hinj)
  exact ⟨{
    toEquiv := e
    map_rel_iff' := fun {a b} => (hmap a b).symm
  }⟩

private lemma card_filter_fin6 (p : Fin 6 → Bool) :
    (Finset.univ.filter (fun i : Fin 6 => p i = true)).card = (List.finRange 6).countP p := by
  rw [List.countP_eq_length_filter]
  have hnodup : ((List.finRange 6).filter p).Nodup := (List.nodup_finRange 6).filter p
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext x
  simp

private lemma isPrimeGraph_comap {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph W) (e : V ≃ W) (hprime : ErdosHajnal.IsPrimeGraph H) :
    ErdosHajnal.IsPrimeGraph (H.comap e) := by
  intro M hM
  let M' : Finset W := M.map e.toEmbedding
  have hM' : ErdosHajnal.IsModule H M' := by
    intro x hx
    have hx' : e.symm x ∉ M := by
      intro hmem
      apply hx
      exact Finset.mem_map.mpr ⟨e.symm x, hmem, e.apply_symm_apply x⟩
    rcases hM (e.symm x) hx' with hAll | hNone
    · left
      intro y hy
      rcases Finset.mem_map.mp hy with ⟨z, hz, rfl⟩
      simpa using hAll z hz
    · right
      intro y hy
      rcases Finset.mem_map.mp hy with ⟨z, hz, rfl⟩
      simpa using hNone z hz
  rcases hprime M' hM' with hEmpty | hUniv | hCard
  · left
    ext v
    have : e v ∉ M' := by simp [hEmpty]
    simpa [M'] using this
  · right; left
    ext v
    have : e v ∈ M' := by simp [hUniv]
    simpa [M'] using this
  · right; right
    simpa [M'] using hCard

private lemma isModule_compl {V : Type*} (G : SimpleGraph V) (M : Finset V) :
    ErdosHajnal.IsModule Gᶜ M ↔ ErdosHajnal.IsModule G M := by
  constructor
  · intro hM x hx
    rcases hM x hx with hAll | hNone
    · right
      intro y hy
      exact (hAll y hy).2
    · left
      intro y hy
      have hne : x ≠ y := fun h => hx (h ▸ hy)
      have hnot := hNone y hy
      rw [SimpleGraph.compl_adj] at hnot
      push Not at hnot
      exact hnot hne
  · intro hM x hx
    rcases hM x hx with hAll | hNone
    · right
      intro y hy h
      exact h.2 (hAll y hy)
    · left
      intro y hy
      have hne : x ≠ y := fun h => hx (h ▸ hy)
      exact ⟨hne, hNone y hy⟩

private lemma isPrimeGraph_compl {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hprime : ErdosHajnal.IsPrimeGraph G) : ErdosHajnal.IsPrimeGraph Gᶜ := by
  intro M hM
  exact hprime M ((isModule_compl G M).mp hM)

private lemma deg_add_compl_deg (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] (v : Fin 6) :
    (Finset.univ.filter (G.Adj v)).card + (Finset.univ.filter (Gᶜ.Adj v)).card = 5 := by
  have hdisj : Disjoint (Finset.univ.filter (G.Adj v)) (Finset.univ.filter (Gᶜ.Adj v)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (Finset.mem_filter.mp hu2).2.2 (Finset.mem_filter.mp hu1).2
  have hunion : Finset.univ.filter (G.Adj v) ∪ Finset.univ.filter (Gᶜ.Adj v) = Finset.univ.erase v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
               Finset.mem_erase, SimpleGraph.compl_adj]
    constructor
    · rintro (h | ⟨hne, _⟩)
      · exact h.ne.symm
      · exact hne.symm
    · intro hne
      by_cases h : G.Adj v u
      · exact Or.inl h
      · exact Or.inr ⟨hne.symm, h⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v)]
  simp

private lemma deg_two_or_three (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hprime : ErdosHajnal.IsPrimeGraph G)
    (hl : ¬ ∃ v : Fin 6, ∃ w : Fin 6, G.Adj v w ∧ ∀ u : Fin 6, G.Adj v u → u = w)
    (hlc : ¬ ∃ v : Fin 6, ∃ w : Fin 6, Gᶜ.Adj v w ∧ ∀ u : Fin 6, Gᶜ.Adj v u → u = w)
    (v : Fin 6) :
    (Finset.univ.filter (G.Adj v)).card = 2 ∨ (Finset.univ.filter (G.Adj v)).card = 3 := by
  classical
  have hsum := deg_add_compl_deg G v
  set d := (Finset.univ.filter (G.Adj v)).card
  have hd0 : d ≠ 0 := by
    intro h0
    have hM : ErdosHajnal.IsModule G (Finset.univ.erase v) := by
      intro x hx
      have hxv : x = v := by
        by_contra hne
        exact hx (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩)
      subst hxv
      right
      intro y _ hadj
      have hmem : y ∈ Finset.univ.filter (G.Adj x) := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hadj⟩
      have hpos : 0 < d := Finset.card_pos.mpr ⟨y, hmem⟩
      omega
    rcases hprime (Finset.univ.erase v) hM with hE | hU | h1
    · have hc : (Finset.univ.erase v : Finset (Fin 6)).card = 5 := by simp
      rw [hE] at hc; simp at hc
    · have : v ∈ (Finset.univ.erase v : Finset (Fin 6)) := by rw [hU]; exact Finset.mem_univ v
      exact (Finset.notMem_erase v Finset.univ) this
    · have hc : (Finset.univ.erase v : Finset (Fin 6)).card = 5 := by simp
      omega
  have hd5 : d ≠ 5 := by
    intro h5
    have hc0 : (Finset.univ.filter (Gᶜ.Adj v)).card = 0 := by omega
    have hM : ErdosHajnal.IsModule G (Finset.univ.erase v) := by
      intro x hx
      have hxv : x = v := by
        by_contra hne
        exact hx (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩)
      subst hxv
      left
      intro y hy
      by_contra hnadj
      have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
      have hmem : y ∈ Finset.univ.filter (Gᶜ.Adj x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨hne, hnadj⟩⟩
      have hpos : 0 < (Finset.univ.filter (Gᶜ.Adj x)).card := Finset.card_pos.mpr ⟨y, hmem⟩
      omega
    rcases hprime (Finset.univ.erase v) hM with hE | hU | h1
    · have hc : (Finset.univ.erase v : Finset (Fin 6)).card = 5 := by simp
      rw [hE] at hc; simp at hc
    · have : v ∈ (Finset.univ.erase v : Finset (Fin 6)) := by rw [hU]; exact Finset.mem_univ v
      exact (Finset.notMem_erase v Finset.univ) this
    · have hc : (Finset.univ.erase v : Finset (Fin 6)).card = 5 := by simp
      omega
  have hd1 : d ≠ 1 := by
    intro h1
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    apply hl
    refine ⟨v, w, ?_, ?_⟩
    · have : w ∈ Finset.univ.filter (G.Adj v) := by rw [hw]; simp
      exact (Finset.mem_filter.mp this).2
    · intro u hu
      have : u ∈ Finset.univ.filter (G.Adj v) := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
      rw [hw] at this
      exact Finset.mem_singleton.mp this
  have hd4 : d ≠ 4 := by
    intro h4
    have hc1 : (Finset.univ.filter (Gᶜ.Adj v)).card = 1 := by omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
    apply hlc
    refine ⟨v, w, ?_, ?_⟩
    · have : w ∈ Finset.univ.filter (Gᶜ.Adj v) := by rw [hw]; simp
      exact (Finset.mem_filter.mp this).2
    · intro u hu
      have : u ∈ Finset.univ.filter (Gᶜ.Adj v) := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
      rw [hw] at this
      exact Finset.mem_singleton.mp this
  omega

private lemma normalized_prime6 (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hprime : ErdosHajnal.IsPrimeGraph G)
    (hdeg : ∀ v : Fin 6, (Finset.univ.filter (G.Adj v)).card = 2 ∨ (Finset.univ.filter (G.Adj v)).card = 3)
    (h01 : G.Adj 0 1) (h02 : G.Adj 0 2)
    (h03 : ¬ G.Adj 0 3) (h04 : ¬ G.Adj 0 4) (h05 : ¬ G.Adj 0 5)
    (h13 : G.Adj 1 3) (h23 : ¬ G.Adj 2 3) (h34 : G.Adj 3 4) :
    ∃ i : Fin 6, Nonempty (G ≃g ErdosHajnal.sixGraph i) := by
  let p0 : Bool := decide (G.Adj 1 2)
  let p1 : Bool := decide (G.Adj 1 4)
  let p2 : Bool := decide (G.Adj 1 5)
  let p3 : Bool := decide (G.Adj 2 4)
  let p4 : Bool := decide (G.Adj 2 5)
  let p5 : Bool := decide (G.Adj 3 5)
  let p6 : Bool := decide (G.Adj 4 5)
  obtain ⟨hlt, hb0, hb1, hb2, hb3, hb4, hb5, hb6⟩ := pack7_spec p0 p1 p2 p3 p4 p5 p6
  let mask : Fin 128 := ⟨pack7 p0 p1 p2 p3 p4 p5 p6, hlt⟩
  have hadj : ∀ i j : Fin 6, G.Adj i j ↔ adj6 mask i j = true := by
    have hbit : ∀ i j : Fin 6, (i.val < j.val) → (G.Adj i j ↔ adj6Raw mask i.val j.val = true) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      all_goals simp [adj6Raw, mask, h01, h02, h03, h04, h05, h13, h23, h34,
                      hb0, hb1, hb2, hb3, hb4, hb5, hb6,
                      p0, p1, p2, p3, p4, p5, p6]
    intro i j
    unfold adj6
    split_ifs with h1 h2
    · exact hbit i j h1
    · rw [G.adj_comm]; exact hbit j i h2
    · have heq : i = j := Fin.ext (by omega)
      subst heq
      simp
  have hok := all_witness6_ok mask
  unfold checkWitness6 at hok
  cases hw : witness6 mask with
  | badDeg v =>
    rw [hw] at hok
    simp only [decide_eq_true_eq] at hok
    have hdv : (Finset.univ.filter (G.Adj v)).card = degBool6 mask v := by
      unfold degBool6
      rw [← card_filter_fin6 (fun u => adj6 mask v u)]
      congr 1
      ext u
      simp [hadj v u]
    rcases hdeg v with h2 | h3
    · exact (hok.1 (hdv.symm.trans h2)).elim
    · exact (hok.2 (hdv.symm.trans h3)).elim
  | mod m =>
    rw [hw] at hok
    unfold isModuleBool6 at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
               forall_const, Bool.or_eq_true, Bool.not_eq_true'] at hok
    rcases hok with ⟨⟨hc2, hc5⟩, hmod⟩
    let M : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => bit6 m i = true)
    have hMcard : M.card = countBits6 m := card_filter_fin6 (bit6 m)
    have hMmod : ErdosHajnal.IsModule G M := by
      intro x hx
      have hxf : bit6 m x = false := by
        cases hbx : bit6 m x with
        | false => rfl
        | true => exfalso; exact hx (by simp [M, hbx])
      rcases hmod x with (h1 | hAll) | hNone
      · simp [hxf] at h1
      · left
        intro y hy
        have hby : bit6 m y = true := (Finset.mem_filter.mp hy).2
        rcases hAll y with hnot | htrue
        · simp [hby] at hnot
        · exact (hadj x y).mpr htrue
      · right
        intro y hy
        have hby : bit6 m y = true := (Finset.mem_filter.mp hy).2
        rcases hNone y with hnot | hfalse
        · simp [hby] at hnot
        · intro hxy
          have := (hadj x y).mp hxy
          simp [hfalse] at this
    rcases hprime M hMmod with hE | hU | h1
    · rw [hE] at hMcard; simp at hMcard; omega
    · rw [hU] at hMcard; simp at hMcard; omega
    · omega
  | iso k p0 p1 p2 p3 p4 p5 =>
    rw [hw] at hok
    unfold isIsoBool6 at hok
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
               decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨hinj, hmap⟩
    let f : Fin 6 → Fin 6 := ![p0, p1, p2, p3, p4, p5]
    have hfi : Function.Injective f := fun a b hab => hinj a b hab
    let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
    refine ⟨k, ⟨{
      toEquiv := e
      map_rel_iff' := by
        intro a b
        have := hmap a b
        rw [hadj a b]
        change (ErdosHajnal.sixGraph k).Adj (f a) (f b) ↔ adj6 mask a b = true
        rw [this]
        simp [sixAdjBool, f]
    }⟩⟩

private lemma prime6_has_deg2 (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hprime : ErdosHajnal.IsPrimeGraph G)
    (hdeg : ∀ v : Fin 6, (Finset.univ.filter (G.Adj v)).card = 2 ∨ (Finset.univ.filter (G.Adj v)).card = 3)
    (v0 : Fin 6) (hv0 : (Finset.univ.filter (G.Adj v0)).card = 2) :
    ∃ i : Fin 6, Nonempty (G ≃g ErdosHajnal.sixGraph i) := by
  classical
  obtain ⟨u1, u2, hu12, hN0⟩ := Finset.card_eq_two.mp hv0
  have h0u1 : G.Adj v0 u1 := (Finset.mem_filter.mp (by rw [hN0]; simp)).2
  have h0u2 : G.Adj v0 u2 := (Finset.mem_filter.mp (by rw [hN0]; simp)).2
  have hv0_u1 : v0 ≠ u1 := h0u1.ne
  have hv0_u2 : v0 ≠ u2 := h0u2.ne
  have hnotmod : ¬ ErdosHajnal.IsModule G {u1, u2} := by
    intro hmod
    rcases hprime {u1, u2} hmod with hE | hU | h1
    · have : u1 ∈ ({u1, u2} : Finset (Fin 6)) := by simp
      rw [hE] at this; exact Finset.notMem_empty u1 this
    · have hc : ({u1, u2} : Finset (Fin 6)).card = 2 := Finset.card_pair hu12
      rw [hU] at hc; simp at hc
    · have hc : ({u1, u2} : Finset (Fin 6)).card = 2 := Finset.card_pair hu12
      omega
  unfold ErdosHajnal.IsModule at hnotmod
  push Not at hnotmod
  obtain ⟨v3, hv3_not, ⟨y1, hy1, h3y1⟩, ⟨y2, hy2, h3y2⟩⟩ := hnotmod
  have hv3_v0 : v3 ≠ v0 := by
    rintro rfl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
    rcases hy1 with h1 | h1
    · rw [h1] at h3y1; exact h3y1 h0u1
    · rw [h1] at h3y1; exact h3y1 h0u2
  have hpair : ∃ v1 v2 : Fin 6, v1 ≠ v2 ∧ v0 ≠ v1 ∧ v0 ≠ v2 ∧ v3 ≠ v1 ∧ v3 ≠ v2 ∧
      Finset.univ.filter (G.Adj v0) = {v1, v2} ∧ G.Adj v0 v1 ∧ G.Adj v0 v2 ∧
      G.Adj v1 v3 ∧ ¬ G.Adj v2 v3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
    have h3u1 : v3 ≠ u1 := fun h => hv3_not (by simp [h])
    have h3u2 : v3 ≠ u2 := fun h => hv3_not (by simp [h])
    rcases hy1 with h1 | h1 <;> rcases hy2 with h2 | h2
    · rw [h1] at h3y1; rw [h2] at h3y2; exact (h3y1 h3y2).elim
    · rw [h1] at h3y1; rw [h2] at h3y2
      exact ⟨u2, u1, hu12.symm, hv0_u2, hv0_u1, h3u2, h3u1,
             by rw [hN0, Finset.pair_comm], h0u2, h0u1, h3y2.symm, fun h => h3y1 h.symm⟩
    · rw [h1] at h3y1; rw [h2] at h3y2
      exact ⟨u1, u2, hu12, hv0_u1, hv0_u2, h3u1, h3u2,
             hN0, h0u1, h0u2, h3y2.symm, fun h => h3y1 h.symm⟩
    · rw [h1] at h3y1; rw [h2] at h3y2; exact (h3y1 h3y2).elim
  obtain ⟨v1, v2, hv12, hv01, hv02, hv31, hv32, hN0', h01, h02, h13, hn23⟩ := hpair
  have hn03 : ¬ G.Adj v0 v3 := by
    intro h
    have : v3 ∈ Finset.univ.filter (G.Adj v0) := Finset.mem_filter.mpr ⟨Finset.mem_univ v3, h⟩
    rw [hN0'] at this
    simp [hv31, hv32] at this
  let S : Finset (Fin 6) := {v0, v1, v2, v3}
  have hScard : S.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
    · simp [hv32.symm]
    · simp [hv12, hv31.symm]
    · simp [hv01, hv02, hv3_v0.symm]
  have hRcard : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
  obtain ⟨a, b, hab, hR⟩ := Finset.card_eq_two.mp hRcard
  have ha_not : a ∉ S := (Finset.mem_sdiff.mp (by rw [hR]; simp)).2
  have hb_not : b ∉ S := (Finset.mem_sdiff.mp (by rw [hR]; simp)).2
  have h3ab : G.Adj v3 a ∨ G.Adj v3 b := by
    by_contra hnone
    push Not at hnone
    have hsub : Finset.univ.filter (G.Adj v3) ⊆ {v1} := by
      intro x hx
      have h3x : G.Adj v3 x := (Finset.mem_filter.mp hx).2
      by_cases hxS : x ∈ S
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases hxS with rfl | rfl | rfl | rfl
        · exact (hn03 h3x.symm).elim
        · simp
        · exact (hn23 h3x.symm).elim
        · exact (G.loopless.irrefl _ h3x).elim
      · have hxR : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩
        rw [hR] at hxR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxR
        rcases hxR with rfl | rfl
        · exact (hnone.1 h3x).elim
        · exact (hnone.2 h3x).elim
    have hle := Finset.card_le_card hsub
    simp at hle
    rcases hdeg v3 with h2 | h3 <;> omega
  have h45 : ∃ v4 v5 : Fin 6, v4 ≠ v5 ∧ v4 ∉ S ∧ v5 ∉ S ∧ G.Adj v3 v4 := by
    rcases h3ab with ha | hb
    · exact ⟨a, b, hab, ha_not, hb_not, ha⟩
    · exact ⟨b, a, hab.symm, hb_not, ha_not, hb⟩
  obtain ⟨v4, v5, hv45, hv4_not, hv5_not, h34⟩ := h45
  have hv4_0 : v4 ≠ v0 := fun h => hv4_not (by simp [S, h])
  have hv4_1 : v4 ≠ v1 := fun h => hv4_not (by simp [S, h])
  have hv4_2 : v4 ≠ v2 := fun h => hv4_not (by simp [S, h])
  have hv4_3 : v4 ≠ v3 := fun h => hv4_not (by simp [S, h])
  have hv5_0 : v5 ≠ v0 := fun h => hv5_not (by simp [S, h])
  have hv5_1 : v5 ≠ v1 := fun h => hv5_not (by simp [S, h])
  have hv5_2 : v5 ≠ v2 := fun h => hv5_not (by simp [S, h])
  have hv5_3 : v5 ≠ v3 := fun h => hv5_not (by simp [S, h])
  have hn04 : ¬ G.Adj v0 v4 := by
    intro h
    have : v4 ∈ Finset.univ.filter (G.Adj v0) := Finset.mem_filter.mpr ⟨Finset.mem_univ v4, h⟩
    rw [hN0'] at this
    simp [hv4_1, hv4_2] at this
  have hn05 : ¬ G.Adj v0 v5 := by
    intro h
    have : v5 ∈ Finset.univ.filter (G.Adj v0) := Finset.mem_filter.mpr ⟨Finset.mem_univ v5, h⟩
    rw [hN0'] at this
    simp [hv5_1, hv5_2] at this
  let f : Fin 6 → Fin 6 := ![v0, v1, v2, v3, v4, v5]
  have hfi : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
      first | rfl | exact (hv01 hij).elim | exact (hv02 hij).elim | exact (hv3_v0 hij.symm).elim |
              exact (hv4_0 hij.symm).elim | exact (hv5_0 hij.symm).elim | exact (hv12 hij).elim |
              exact (hv31 hij.symm).elim | exact (hv4_1 hij.symm).elim | exact (hv5_1 hij.symm).elim |
              exact (hv32 hij.symm).elim | exact (hv4_2 hij.symm).elim | exact (hv5_2 hij.symm).elim |
              exact (hv4_3 hij.symm).elim | exact (hv5_3 hij.symm).elim | exact (hv45 hij).elim |
              exact (hv01 hij.symm).elim | exact (hv02 hij.symm).elim | exact (hv3_v0 hij).elim |
              exact (hv4_0 hij).elim | exact (hv5_0 hij).elim | exact (hv12 hij.symm).elim |
              exact (hv31 hij).elim | exact (hv4_1 hij).elim | exact (hv5_1 hij).elim |
              exact (hv32 hij).elim | exact (hv4_2 hij).elim | exact (hv5_2 hij).elim |
              exact (hv4_3 hij).elim | exact (hv5_3 hij).elim | exact (hv45 hij.symm).elim
  let eqv : Fin 6 ≃ Fin 6 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
  let G' : SimpleGraph (Fin 6) := G.comap eqv
  have hiso : G ≃g G' := ({
    toEquiv := eqv
    map_rel_iff' := fun {_ _} => Iff.rfl
  } : G' ≃g G).symm
  have hprime' : ErdosHajnal.IsPrimeGraph G' := isPrimeGraph_comap G eqv hprime
  have hdeg' : ∀ v : Fin 6, (Finset.univ.filter (G'.Adj v)).card = 2 ∨ (Finset.univ.filter (G'.Adj v)).card = 3 := by
    intro v
    have hcard : (Finset.univ.filter (G'.Adj v)).card = (Finset.univ.filter (G.Adj (eqv v))).card := by
      refine Finset.card_bij (fun x _ => eqv x) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro x _ y _ hxy
        exact eqv.injective hxy
      · intro y hy
        refine ⟨eqv.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eqv.apply_symm_apply y⟩
        change G.Adj (eqv v) (eqv (eqv.symm y))
        rw [eqv.apply_symm_apply]
        exact (Finset.mem_filter.mp hy).2
    rw [hcard]
    exact hdeg (eqv v)
  obtain ⟨i, ⟨hi⟩⟩ := normalized_prime6 G' hprime' hdeg' h01 h02 hn03 hn04 hn05 h13 hn23 h34
  exact ⟨i, ⟨hiso.trans hi⟩⟩

private lemma prime6_fin6 (G : SimpleGraph (Fin 6))
    (hprime : ErdosHajnal.IsPrimeGraph G)
    (hl : ¬ ∃ v : Fin 6, ∃ w : Fin 6, G.Adj v w ∧ ∀ u : Fin 6, G.Adj v u → u = w)
    (hlc : ¬ ∃ v : Fin 6, ∃ w : Fin 6, Gᶜ.Adj v w ∧ ∀ u : Fin 6, Gᶜ.Adj v u → u = w) :
    ∃ i : Fin 6, Nonempty (G ≃g ErdosHajnal.sixGraph i) := by
  classical
  have hdeg := deg_two_or_three G hprime hl hlc
  by_cases h2 : ∃ v0 : Fin 6, (Finset.univ.filter (G.Adj v0)).card = 2
  · obtain ⟨v0, hv0⟩ := h2
    exact prime6_has_deg2 G hprime hdeg v0 hv0
  · push Not at h2
    have h0_3 : (Finset.univ.filter (G.Adj 0)).card = 3 := by
      rcases hdeg 0 with h | h
      · exact (h2 0 h).elim
      · exact h
    have hsum := deg_add_compl_deg G 0
    have h0c_2 : (Finset.univ.filter (Gᶜ.Adj 0)).card = 2 := by omega
    have hprimec : ErdosHajnal.IsPrimeGraph Gᶜ := isPrimeGraph_compl G hprime
    have hlcc : ¬ ∃ v : Fin 6, ∃ w : Fin 6, (Gᶜ)ᶜ.Adj v w ∧ ∀ u : Fin 6, (Gᶜ)ᶜ.Adj v u → u = w := by
      simpa using hl
    have hdegc := deg_two_or_three Gᶜ hprimec hlc hlcc
    obtain ⟨i, ⟨hi⟩⟩ := prime6_has_deg2 Gᶜ hprimec hdegc 0 h0c_2
    obtain ⟨hc⟩ := sixGraph_compl_iso i
    let hcomp : G ≃g (ErdosHajnal.sixGraph i)ᶜ := {
      toEquiv := hi.toEquiv
      map_rel_iff' := by
        intro a b
        have hmap := hi.map_rel_iff (a := a) (b := b)
        simp only [SimpleGraph.compl_adj] at hmap ⊢
        constructor
        · rintro ⟨hne, hnadj⟩
          by_contra hnot
          apply hnadj
          exact hmap.mpr ⟨fun heq => hne (hi.toEquiv.congr_arg heq), hnot⟩
        · intro hadj
          refine ⟨fun heq => hadj.ne (hi.toEquiv.injective heq), fun h => ?_⟩
          exact (hmap.mp h).2 hadj
    }
    exact ⟨sixComplTarget i, ⟨hcomp.trans hc⟩⟩

theorem prime_six_checked {V : Type} [Fintype V] (G : SimpleGraph V)
    (h6 : Fintype.card V = 6) (h : ErdosHajnal.IsPrimeGraph G)
    (hl : ¬ ∃ v : V, ∃ w : V, G.Adj v w ∧ ∀ u : V, G.Adj v u → u = w)
    (hlc : ¬ ∃ v : V, ∃ w : V, Gᶜ.Adj v w ∧ ∀ u : V, Gᶜ.Adj v u → u = w) :
    ∃ i : Fin 6, Nonempty (G ≃g ErdosHajnal.sixGraph i) := by
  let e : Fin 6 ≃ V := (Fintype.equivFinOfCardEq h6).symm
  let H : SimpleGraph (Fin 6) := G.comap e
  have hiso : G ≃g H := ({
    toEquiv := e
    map_rel_iff' := fun {_ _} => Iff.rfl
  } : H ≃g G).symm
  have hprimeH : ErdosHajnal.IsPrimeGraph H := isPrimeGraph_comap G e h
  have hlH : ¬ ∃ v : Fin 6, ∃ w : Fin 6, H.Adj v w ∧ ∀ u : Fin 6, H.Adj v u → u = w := by
    rintro ⟨v, w, hvw, huniq⟩
    apply hl
    refine ⟨e v, e w, hvw, fun u hu => ?_⟩
    have := huniq (e.symm u) (by simpa [H] using hu)
    simpa using congrArg e this
  have hlcH : ¬ ∃ v : Fin 6, ∃ w : Fin 6, Hᶜ.Adj v w ∧ ∀ u : Fin 6, Hᶜ.Adj v u → u = w := by
    rintro ⟨v, w, hvw, huniq⟩
    apply hlc
    refine ⟨e v, e w, ⟨fun heq => hvw.1 (e.injective heq), hvw.2⟩, fun u hu => ?_⟩
    have hu' : Hᶜ.Adj v (e.symm u) := ⟨fun heq => hu.1 (by simpa using congrArg e heq), by simpa [H] using hu.2⟩
    have := huniq (e.symm u) hu'
    simpa using congrArg e this
  obtain ⟨i, ⟨hi⟩⟩ := prime6_fin6 H hprimeH hlH hlcH
  exact ⟨i, ⟨hiso.trans hi⟩⟩

end PrimeSixProof

namespace ErdosHajnal

theorem _root_.solution {V : Type} [Fintype V] (G : SimpleGraph V)
    (h6 : Fintype.card V = 6) (h : IsPrimeGraph G)
    (hl : ¬ ∃ v : V, ∃ w : V, G.Adj v w ∧ ∀ u : V, G.Adj v u → u = w)
    (hlc : ¬ ∃ v : V, ∃ w : V, Gᶜ.Adj v w ∧ ∀ u : V, Gᶜ.Adj v u → u = w) :
    ∃ i : Fin 6, Nonempty (G ≃g sixGraph i) :=
  PrimeSixProof.prime_six_checked G h6 h hl hlc

end ErdosHajnal
