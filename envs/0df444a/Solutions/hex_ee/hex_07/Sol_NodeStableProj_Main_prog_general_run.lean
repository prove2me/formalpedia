-- Prove2me | solution 1 for NodeStableProj.Main.prog_general_run
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:52:19.93346+00:00
-- url     : https://prove2.me/submissions/9fbfc261-944c-40b4-9226-fb071d4480f0

import Mathlib
import Theorems.hex_6a.hex_6a.Thm_NodeStableProj_Main_prog_pre_spec
import Theorems.hex_54.hex_ee.Thm_NodeStableProj_Main_prog_main_run

section
/-! A Hoare-style kit for the machine: `To P t k s Q` says that from `s` a state satisfying `Q`
is reached within `k` steps. -/

namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main SmaleNinth

variable {P : Program} {t : ℕ → unitInterval} {Q Q' : State → Prop} {k : ℕ} {s : State}
  {pc : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ} {M : ℤ → ℝ} {I : ℤ → ℤ} {cur : ℕ}

lemma To.done (h : Q s) : To P t k s Q := ⟨0, Nat.zero_le _, h⟩

lemma To.trans {k1 k2 : ℕ} (h : To P t k1 s Q) (h' : ∀ s', Q s' → To P t k2 s' Q')
    (hk : k1 + k2 ≤ k) : To P t k s Q' := by
  obtain ⟨n, hn, hq⟩ := h
  obtain ⟨m, hm, hq'⟩ := h' _ hq
  refine ⟨m + n, by omega, ?_⟩
  rw [Function.iterate_add_apply]; exact hq'

lemma At.left {a b : List Instr} (h : At P pc (a ++ b)) : At P pc a := by
  intro i hi
  rw [h i (by rw [List.length_append]; omega), List.getElem_append_left hi]

lemma At.right {a b : List Instr} (h : At P pc (a ++ b)) {pc' : ℕ} (e : pc' = pc + a.length) :
    At P pc' b := by
  intro i hi
  have := h (a.length + i) (by rw [List.length_append]; omega)
  rw [e, Nat.add_assoc, this, List.getElem_append_right (Nat.le_add_right _ _)]
  simp

section
variable {d a b q i : ℕ} {tg : ℕ}

end

end NodeStableProj.ReleaseProg
end

section
open MeasureTheory

namespace NodeStableProj.Dev.L36
open NodeStableProj.Main PrivLearn.Generic

lemma lexPairs_lt (V : Finset ℕ) (p : ℕ × ℕ) (hp : p ∈ lexPairs V) : p.1 < p.2 ∧ p.1 ∈ V ∧ p.2 ∈ V := by
  simp only [lexPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_sort,
    decide_eq_true_eq] at hp
  obtain ⟨u, hu, v, ⟨hv, huv⟩, rfl⟩ := hp
  exact ⟨huv, hu, hv⟩

lemma lexPairs_nodup (V : Finset ℕ) : (lexPairs V).Nodup := by
  unfold lexPairs
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · apply List.Nodup.map (f := fun v : ℕ => (_, v)) (fun x y h => by simpa using h)
    exact (Finset.sort_nodup _ _).filter _
  · apply (Finset.sort_nodup _ _).pairwise_of_forall_ne
    intro x _ y _ hxy
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro p ⟨v, _, rfl⟩ ⟨w, _, hw⟩
    have := congrArg Prod.fst hw
    simp only at this
    exact hxy this.symm

end NodeStableProj.Dev.L36
end

section
/-! Verification of the program: exact simulation of the abstract algorithm. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main SmaleNinth

/-- Fixed data of a run. -/
structure Par where
  n : ℕ
  D : ℕ
  Dh : ℕ
  ε : ℝ
  τ : ℝ
  B : ℤ
  hB : 0 ≤ B
  I0 : ℤ → ℤ

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {G : Par} {σ : AS}

end NodeStableProj.ReleaseProg
end

section
/-! The greedy fallback loop and the whole run of the program. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main SmaleNinth

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {G : Par} {σ : AS}

/-! ### The whole program -/

lemma at_self (P : Program) : At P 0 P := fun i h => by
  rw [Nat.zero_add]; exact List.getElem?_eq_getElem h

/-! ### The initial state -/

lemma flat_get (l : List (ℕ × ℕ)) : ∀ j (h : j < l.length),
    (l.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]).getD (2 * j) 0 = (l[j]).1 ∧
    (l.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]).getD (2 * j + 1) 0 = (l[j]).2 := by
  induction l with
  | nil => intro j h; simp at h
  | cons p l ih =>
    intro j h
    cases j with
    | zero => simp
    | succ j =>
      have := ih j (by simpa using h)
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
      simpa [List.flatMap_cons] using this

lemma flat_length (l : List (ℕ × ℕ)) :
    (l.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [List.flatMap_cons, ih]; ring

lemma cells_tail (D Dh n : ℕ) (vs : List ℕ) (l : List (ℕ × ℕ)) (hvs : vs.length = n) (k : ℕ) :
    (cells D Dh n vs l).getD (4 + n + k) 0
      = (l.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]).getD k 0 := by
  unfold cells
  rw [← List.append_assoc, ← List.append_assoc, List.getD_append_right]
  · congr 1; simp [hvs]; omega
  · simp [hvs]; omega

end NodeStableProj.ReleaseProg
end

section
/-! The output law: the tape-driven abstract algorithm against Algorithm 5. -/

set_option linter.unusedSimpArgs false

open MeasureTheory Set
open scoped ENNReal

namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main PrivLearn.Generic

/-! ### The probability of a raised flag -/

instance : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩

/-! ### Measurability -/

instance : MeasurableSpace (List (ℕ × ℕ)) := ⊤
instance : DiscreteMeasurableSpace (List (ℕ × ℕ)) := ⟨fun _ => trivial⟩

def AS.tup (σ : AS) := (σ.e, σ.c, σ.f, σ.s, σ.H, σ.a, σ.bad)

instance : MeasurableSpace AS := MeasurableSpace.comap AS.tup inferInstance

variable {α : Type*} [MeasurableSpace α]

/-! ### The noise-driven version of the abstract algorithm -/

variable (D Dh : ℕ) (τ ε : ℝ)

/-! ### Lazy sampling on both sides -/


/-! The noise side. -/

section
variable {V : Finset ℕ} {M : ℕ} (u0 : ↥V) (hM : 0 < M)

end

end NodeStableProj.ReleaseProg
end

section
/-! Lemma B.1 (sorted input): the program has the output law of Algorithm 5 and runs in linear
time. -/

set_option linter.unusedSimpArgs false

open MeasureTheory Set
open scoped ENNReal

namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main PrivLearn.Generic

/-! ### The greedy fallback rule -/

lemma mem_lexPairs (V : Finset ℕ) (p : ℕ × ℕ) :
    p ∈ lexPairs V ↔ p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 < p.2 := by
  constructor
  · intro h
    obtain ⟨a, b, c⟩ := NodeStableProj.Dev.L36.lexPairs_lt V p h
    exact ⟨b, c, a⟩
  · rintro ⟨a, b, c⟩
    unfold lexPairs
    rw [List.mem_flatMap]
    refine ⟨p.1, (Finset.mem_sort _).2 a, ?_⟩
    rw [List.mem_map]
    exact ⟨p.2, List.mem_filter.2 ⟨(Finset.mem_sort _).2 b, by simpa using c⟩, rfl⟩

lemma mem_lexEdges (G : Graph) (p : ℕ × ℕ) :
    p ∈ lexEdges G ↔ (p.1 ∈ G.V ∧ p.2 ∈ G.V ∧ p.1 < p.2) ∧ s(p.1, p.2) ∈ G.E := by
  unfold lexEdges
  rw [List.mem_filter, mem_lexPairs, decide_eq_true_eq]

lemma lexEdges_nodup (G : Graph) : (lexEdges G).Nodup :=
  (NodeStableProj.Dev.L36.lexPairs_nodup G.V).filter _

/-! ### Algorithm 5 against the noise-driven abstract algorithm -/

section corr
variable (D Dh : ℕ) (εt : ℝ) (V : Finset ℕ) (ν : ℕ → ℕ → ℝ × ℝ)

variable (hε : 0 < εt)
include hε

end corr

end NodeStableProj.ReleaseProg
end

section
/-! A reusable bottom-up merge sort of integer pairs on the real RAM.

`sortB pc` sorts, lexicographically, the `m` pairs stored (two cells each) from address
`p[33]`, with `p[31] = 1`, `p[32] = 2`, `p[34] = 2 * m`, `p[35] = 2`.  It uses the memory from
`p[33]` upwards (one fresh buffer per pass), leaves every cell below `p[33]` unchanged, ends at
`pc + 52` with the sorted pairs from the (new) address `p[33]`, takes at most
`47 * m * clog 2 m + 1` steps, and writes only the pointer registers in `used`. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProgG
open NodeStableProj.Main SmaleNinth
open NodeStableProj.ReleaseProg

/-! ### Arrays of pairs -/

lemma Arr_congr {I I' : ℤ → ℤ} (l : List (ℤ × ℤ)) : ∀ a : ℤ,
    (∀ z, a ≤ z → z < a + 2 * l.length → I' z = I z) → Arr I a l → Arr I' a l := by
  induction l with
  | nil => intros; trivial
  | cons x l ih =>
    intro a h ⟨h1, h2, h3⟩
    have hl : ((x :: l).length : ℤ) = l.length + 1 := by simp
    refine ⟨?_, ?_, ih _ (fun z hz hz' => h z (by omega) (by omega)) h3⟩
    · rw [h a le_rfl (by omega), h1]
    · rw [h (a + 1) (by omega) (by omega), h2]

lemma Arr_of_get (I : ℤ → ℤ) (l : List (ℤ × ℤ)) : ∀ a : ℤ,
    (∀ j (h : j < l.length), I (a + 2 * j) = (l[j]).1 ∧ I (a + 2 * j + 1) = (l[j]).2) →
    Arr I a l := by
  induction l with
  | nil => intros; trivial
  | cons x l ih =>
    intro a h
    have h0 := h 0 (by simp)
    simp at h0
    refine ⟨h0.1, h0.2, ih _ (fun j hj => ?_)⟩
    have := h (j + 1) (by simpa using hj)
    have e : a + 2 * ((j + 1 : ℕ) : ℤ) = a + 2 + 2 * j := by push_cast; ring
    rw [e] at this
    simpa using this

lemma Arr_get (I : ℤ → ℤ) (l : List (ℤ × ℤ)) : ∀ a : ℤ, Arr I a l →
    ∀ j (h : j < l.length), I (a + 2 * j) = (l[j]).1 ∧ I (a + 2 * j + 1) = (l[j]).2 := by
  induction l with
  | nil => intro a _ j h; simp at h
  | cons x l ih =>
    intro a ⟨h1, h2, h3⟩ j hj
    cases j with
    | zero => simp [h1, h2]
    | succ j =>
      have := ih _ h3 j (by simpa using hj)
      have e : a + 2 * ((j + 1 : ℕ) : ℤ) = a + 2 + 2 * j := by push_cast; ring
      rw [e]
      simpa using this

/-! ### The order -/

lemma leP_antisymm (a b : ℤ × ℤ) : leP a b = true → leP b a = true → a = b := by
  simp only [leP, decide_eq_true_eq]
  intro h h'
  exact Prod.ext (by omega) (by omega)

/-! ### The code -/

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ}

end NodeStableProj.ReleaseProgG
end

section
/-! Lemma B.1 on an arbitrary encoding: normalise and sort the edge list, then run the program for
the sorted input. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProgG
open NodeStableProj.Main SmaleNinth MeasureTheory
open NodeStableProj.ReleaseProg

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ}

/-! ### The preprocessing -/

lemma preB_length : preB.length = 109 := rfl

theorem pre_spec : type_of% @NodeStableProj.Main.prog_pre_spec := @NodeStableProj.Main.prog_pre_spec

/-! ### The whole program -/

def castZ (p : ℕ × ℕ) : ℤ × ℤ := (p.1, p.2)

def normN (p : ℕ × ℕ) : ℕ × ℕ := (min p.1 p.2, max p.1 p.2)

lemma normZ_cast (p : ℕ × ℕ) : normZ (castZ p) = castZ (normN p) := by
  simp [normZ, castZ, normN, Nat.cast_min, Nat.cast_max]

lemma sym_normN (p : ℕ × ℕ) : s((normN p).1, (normN p).2) = s(p.1, p.2) := by
  unfold normN
  rcases le_total p.1 p.2 with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; exact Sym2.eq_swap

lemma lexPairs_pairwise (V : Finset ℕ) :
    (lexPairs V).Pairwise (fun a b => a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2) := by
  have hs : (V.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((Finset.pairwise_sort V (· ≤ ·)).and (Finset.sort_nodup V (· ≤ ·))).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  unfold lexPairs
  rw [List.pairwise_flatMap]
  refine ⟨fun u _ => ?_, hs.imp (fun {a b} h x hx y hy => ?_)⟩
  · rw [List.pairwise_map]
    exact (hs.filter _).imp (fun h => Or.inr ⟨rfl, h⟩)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
    exact Or.inl h

lemma lex_srt (G : Graph) : Srt ((lexEdges G).map castZ) := by
  unfold Srt
  rw [List.pairwise_map]
  refine ((lexPairs_pairwise G.V).filter _).imp (fun {a b} h => ?_)
  show decide ((a.1 : ℤ) < b.1 ∨ (a.1 : ℤ) = b.1 ∧ (a.2 : ℤ) ≤ b.2) = true
  rw [decide_eq_true_eq]
  omega

lemma facts (n : ℕ) (G : Graph) (vs : List ℕ) (es : List (ℕ × ℕ))
    (hV : G.V = Finset.Icc 1 n) (h : IsEncoding G vs es) :
    vs.length = n ∧ (∀ p ∈ lexEdges G, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) ∧
      es.length = G.E.card ∧ (lexEdges G).length = es.length ∧
      (es.map normN).Perm (lexEdges G) := by
  obtain ⟨nd, hvs, nde, he⟩ := h
  have hcard : es.length = G.E.card := by
    rw [← he, List.toFinset_card_of_nodup nde, List.length_map]
  have hmap : (es.map normN).map (fun p => s(p.1, p.2)) = es.map (fun p => s(p.1, p.2)) := by
    rw [List.map_map]
    exact List.map_congr_left (fun p _ => sym_normN p)
  have ndn : (es.map normN).Nodup := by
    refine List.Nodup.of_map (fun p => s(p.1, p.2)) ?_
    rw [hmap]; exact nde
  have hperm : (es.map normN).Perm (lexEdges G) := by
    rw [List.perm_ext_iff_of_nodup ndn (lexEdges_nodup G)]
    intro q
    rw [mem_lexEdges]
    constructor
    · intro hq
      have hqE : s(q.1, q.2) ∈ G.E := by
        rw [← he, List.mem_toFinset, ← hmap]
        exact List.mem_map.2 ⟨q, hq, rfl⟩
      have h1 := G.edge_subset _ hqE q.1 (Sym2.mem_mk_left _ _)
      have h2 := G.edge_subset _ hqE q.2 (Sym2.mem_mk_right _ _)
      have h3 := G.loopless _ hqE
      rw [Sym2.mk_isDiag_iff] at h3
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hq
      refine ⟨⟨h1, h2, lt_of_le_of_ne ?_ h3⟩, hqE⟩
      exact min_le_max
    · rintro ⟨⟨_, _, hlt⟩, hqE⟩
      rw [← he, List.mem_toFinset, ← hmap] at hqE
      obtain ⟨r, hr, e⟩ := List.mem_map.1 hqE
      have hr' : r.1 ≤ r.2 := by
        obtain ⟨p, _, rfl⟩ := List.mem_map.1 hr
        exact min_le_max
      have : r = q := by
        rcases Sym2.eq_iff.1 e with ⟨a, b⟩ | ⟨a, b⟩
        · exact Prod.ext a b
        · omega
      exact this ▸ hr
  refine ⟨?_, ?_, hcard, ?_, hperm⟩
  · rw [← List.toFinset_card_of_nodup nd, hvs, hV, Nat.card_Icc]; omega
  · intro p hp
    obtain ⟨⟨a, b, c⟩, _⟩ := (mem_lexEdges G p).1 hp
    rw [hV, Finset.mem_Icc] at a b
    omega
  · rw [← hperm.length_eq, List.length_map]

lemma flat_castZ_arr (D Dh n : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) (hvs : vs.length = n) :
    Arr (I0f (cells D Dh n vs es)) (4 + n) (es.map castZ) := by
  refine Arr_of_get _ _ _ (fun j hj => ?_)
  have hj' : j < es.length := by simpa using hj
  have a : (0 : ℤ) ≤ 4 + n + 2 * j := by omega
  have b : (0 : ℤ) ≤ 4 + n + 2 * j + 1 := by omega
  unfold I0f
  rw [if_pos a, if_pos b,
    show (4 + (n : ℤ) + 2 * j).toNat = 4 + n + 2 * j by omega,
    show (4 + (n : ℤ) + 2 * j + 1).toNat = 4 + n + (2 * j + 1) by omega,
    cells_tail D Dh n vs es hvs, cells_tail D Dh n vs es hvs, List.getElem_map]
  exact flat_get es j hj'

/-- The cells before the edge list depend only on its length. -/
lemma cells_head (D Dh n : ℕ) (vs : List ℕ) (es l : List (ℕ × ℕ)) (hvs : vs.length = n)
    (hlen : l.length = es.length) (z : ℤ) (hz : z < 4 + n) :
    I0f (cells D Dh n vs es) z = I0f (cells D Dh n vs l) z := by
  unfold I0f
  by_cases h : 0 ≤ z
  swap
  · rw [if_neg h, if_neg h]
  rw [if_pos h, if_pos h]
  have key : ∀ l' : List (ℕ × ℕ), (cells D Dh n vs l').getD z.toNat 0
      = ([(D : ℤ), (Dh : ℤ), (n : ℤ), (l'.length : ℤ)] ++ vs.map (fun v => (v : ℤ))).getD
        z.toNat 0 := by
    intro l'
    have e : cells D Dh n vs l'
        = ([(D : ℤ), (Dh : ℤ), (n : ℤ), (l'.length : ℤ)] ++ vs.map (fun v => (v : ℤ))) ++
          l'.flatMap (fun p => [(p.1 : ℤ), (p.2 : ℤ)]) := by
      simp [cells]
    rw [e, List.getD_append]
    simp [hvs]; omega
  rw [key, key, hlen]

end NodeStableProj.ReleaseProgG
end

section
/-! The whole relabelling program and its run. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProgE
open NodeStableProj.Main SmaleNinth MeasureTheory
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ}

/-! ### The main program of `ProgG`, with the memory it preserves -/

theorem main_run' : type_of% @NodeStableProj.Main.prog_main_run := @NodeStableProj.Main.prog_main_run


lemma run_progG' (D Dh n : ℕ) (ε : ℝ) (G : Graph) (vs : List ℕ) (es : List (ℕ × ℕ))
    (hV : G.V = Finset.Icc 1 n) (vs0 : List ℕ) (henc : IsEncoding G vs0 es) (hvs : vs.length = n)
    (I : ℤ → ℤ) (hI : Agree D Dh n vs es I) (t : ℕ → unitInterval) :
    To progG t (72 * n + 266 * es.length + 47 * es.length * Nat.clog 2 es.length + 81)
      (mk 0 (fun _ => 0) (fun _ => 0) (M0f ε) I 0)
      (fun st => ∃ I', (∀ z : ℤ, z < 4 + n → I' z = I z) ∧
        MPost' Dh n (lexEdges G) I'
          (trun D Dh (((D : ℝ) + Dh) / 2) ε t (aops n (lexEdges G)) 0 AS.init) st) := by
  obtain ⟨_, hl, _, hlen, hperm⟩ := facts n G vs0 es hV henc
  have h0 : At progG 0 progG := at_self _
  have pP : At progG 0 preB := At.left (b := mainB 109) h0
  have pM : At progG 109 (mainB 109) := At.right (a := preB) h0 (by rw [preB_length])
  have c2 : I 2 = n := by rw [hI 2 (by omega)]; simp [I0f, cells]
  have c3 : I 3 = (es.map castZ).length := by rw [hI 3 (by omega)]; simp [I0f, cells]
  have harr : Arr I (4 + n) (es.map castZ) := by
    refine Arr_congr _ _ (fun z _ h => hI z ?_) (flat_castZ_arr D Dh n vs es hvs)
    rw [List.length_map] at h
    omega
  have hp := pre_spec (t := t) (M := M0f ε) pP n (es.map castZ) I c2 c3 harr
  rw [List.length_map] at hp
  refine hp.trans (k2 := 72 * n + 240 * (lexEdges G).length + 40) (fun st h => ?_)
    (by rw [hlen]; omega)
  obtain ⟨I', L, rfl, perm, srt, arr, keep⟩ := h
  have e1 : (es.map castZ).map normZ = (es.map normN).map castZ := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left (fun p _ => normZ_cast p)
  have eL : L = (lexEdges G).map castZ := by
    rw [e1] at perm
    exact (perm.trans (hperm.map _)).eq_of_pairwise
      (fun a b _ _ h h' => leP_antisymm a b h h') srt (lex_srt G)
  subst eL
  have hA : Agree D Dh n vs (lexEdges G) I' := by
    intro z hz
    rcases lt_or_ge z (4 + (n : ℤ)) with h | h
    · rw [keep z (Or.inl h), hI z (by omega)]
      exact cells_head D Dh n vs es (lexEdges G) hvs hlen z h
    rcases lt_or_eq_of_le hz with h' | h'
    swap
    · have zero : ∀ l' : List (ℕ × ℕ), l'.length = es.length →
          I0f (cells D Dh n vs l') z = 0 := by
        intro l' hl'
        unfold I0f
        rw [if_pos (by omega), show z.toNat = 4 + n + 2 * l'.length by omega,
          cells_tail D Dh n vs l' hvs, List.getD_eq_default _ _ (by rw [flat_length])]
      rw [keep z (Or.inr (by rw [h', hlen])), hI z (by omega), zero es rfl,
        zero (lexEdges G) hlen]
    · obtain ⟨j, hj, hz2⟩ : ∃ j : ℕ, j < (lexEdges G).length ∧
          (z = 4 + n + 2 * j ∨ z = 4 + n + 2 * j + 1) :=
        ⟨(z - 4 - n).toNat / 2, by omega, by omega⟩
      have a1 := Arr_get _ _ _ arr j (by simpa using hj)
      have a2 := Arr_get _ _ _ (flat_castZ_arr D Dh n vs (lexEdges G) hvs) j (by simpa using hj)
      rcases hz2 with rfl | rfl
      · rw [a1.1, a2.1]
      · rw [a1.2, a2.2]
  refine (main_run' pM D Dh n ε vs (lexEdges G) hvs hl I' hA).trans (k2 := 0)
    (fun st h => To.done ⟨I', fun z hz => keep z (Or.inl hz), h⟩) le_rfl

end NodeStableProj.ReleaseProgE
end

section
/-! The laws of the random choices read from the tape: the head of the tape, inversion sampling
and the Fisher–Yates indices. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main MeasureTheory
open scoped ENNReal unitInterval

instance : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance

end NodeStableProj.ReleaseProg5
end

theorem solution : type_of% @NodeStableProj.ReleaseProgE.run_progG' := @NodeStableProj.ReleaseProgE.run_progG'
