-- Prove2me | solution 1 for PhyloCSP.theorem_3_2_i
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:09:42.812146+00:00
-- url     : https://prove2.me/submissions/4c826ccc-a908-42af-b800-278e7d3415bd

import Mathlib
import Definitions.hex_86.hex_e0.Def_PhyloCSP_Cluster
import Definitions.hex_35.hex_0c.Def_PhyloCSP_Consistent
import Definitions.hex_0e.hex_a0.Def_PhyloCSP_pPred
import Theorems.hex_6a.hex_83.Thm_AppliedComb_Ramsey_hypergraph_ramsey

-- ===== module Defs =====

set_option autoImplicit false

open scoped ENNReal

namespace PhyloCSP.PI

/-! ## The host: the complete binary tree of depth `N`, leaves = subsets of `Fin N`. -/

/-- Leaves of the host: binary strings of length `N`, as subsets of `Fin N`. -/
abbrev Str (N : ℕ) : Type := Finset (Fin N)

/-- The first coordinate where two strings differ (`⊤` if equal). -/
def fd {N : ℕ} (A B : Str N) : WithTop (Fin N) := (symmDiff A B).min

/-- The host rooted-triplet relation: `A | B E` iff `B, E` agree longer than `A, B`. -/
def hostRel (N : ℕ) (A B E : Str N) : Bool :=
  decide (A ≠ B ∧ A ≠ E ∧ B ≠ E ∧ fd A B < fd B E)


theorem lt_fd_iff {N : ℕ} (A B : Str N) (i : Fin N) :
    (i : WithTop (Fin N)) < fd A B ↔ ∀ j : Fin N, j ≤ i → (j ∈ A ↔ j ∈ B) := by
  unfold fd
  constructor
  · intro h j hj
    by_contra hne
    have hm : j ∈ symmDiff A B := by
      rw [Finset.mem_symmDiff]; tauto
    have := Finset.min_le hm
    have : ((j : WithTop (Fin N))) ≤ i := by exact_mod_cast hj
    exact absurd (lt_of_lt_of_le h (le_trans (Finset.min_le hm) this)) (lt_irrefl _)
  · intro h
    rcases (symmDiff A B).eq_empty_or_nonempty with he | hne
    · rw [he, Finset.min_empty]; exact WithTop.coe_lt_top i
    · obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
      rw [hm]
      have hmem := Finset.mem_of_min hm
      rw [Finset.mem_symmDiff] at hmem
      have : ¬ m ≤ i := fun hmi => by have := h m hmi; tauto
      exact_mod_cast lt_of_not_ge this

theorem fd_comm {N : ℕ} (A B : Str N) : fd A B = fd B A := by
  unfold fd; rw [symmDiff_comm]

theorem fd_eq_top_iff {N : ℕ} (A B : Str N) : fd A B = ⊤ ↔ A = B := by
  unfold fd; rw [Finset.min_eq_top, ← Finset.bot_eq_empty, symmDiff_eq_bot]

theorem le_fd_of_forall {N : ℕ} (a b c : WithTop (Fin N))
    (h : ∀ i : Fin N, (i : WithTop (Fin N)) < a → (i : WithTop (Fin N)) < b →
      (i : WithTop (Fin N)) < c) : min a b ≤ c := by
  induction c using WithTop.recTopCoe with
  | top => exact le_top
  | coe m =>
    by_contra hlt
    push Not at hlt
    have ha : (m : WithTop (Fin N)) < a := lt_of_lt_of_le hlt (min_le_left _ _)
    have hb : (m : WithTop (Fin N)) < b := lt_of_lt_of_le hlt (min_le_right _ _)
    exact lt_irrefl _ (h m ha hb)

theorem fd_ultra {N : ℕ} (x y z : Str N) : min (fd x y) (fd y z) ≤ fd x z := by
  apply le_fd_of_forall
  intro i h1 h2
  rw [lt_fd_iff] at h1 h2 ⊢
  intro j hj; rw [h1 j hj, h2 j hj]

theorem fd_eq_of_lt {N : ℕ} {x y z : Str N} (h : fd x y < fd y z) : fd x z = fd x y := by
  apply le_antisymm
  · have h2 := fd_ultra x z y
    rw [fd_comm z y] at h2
    by_contra hc
    push Not at hc
    have : fd x y < min (fd x z) (fd y z) := lt_min hc h
    exact absurd (lt_of_lt_of_le this h2) (lt_irrefl _)
  · have := fd_ultra x y z
    rwa [min_eq_left h.le] at this

theorem fd_lt_of_eq {N : ℕ} {x y z : Str N} (hxy : x ≠ y) (h : fd x y = fd y z) :
    fd x y < fd x z := by
  have hne : fd x y ≠ ⊤ := fun h' => hxy ((fd_eq_top_iff x y).1 h')
  obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.1 hne
  have hxyi : i ∈ symmDiff x y := Finset.mem_of_min (by unfold fd at hi; exact hi.symm)
  have hyzi : i ∈ symmDiff y z := Finset.mem_of_min (by unfold fd at h; rw [← h]; exact hi.symm)
  rw [← hi]
  have hb1 : ∀ j : Fin N, j < i → (j ∈ x ↔ j ∈ y) := by
    intro j hj
    by_contra hne'
    have hm : j ∈ symmDiff x y := by rw [Finset.mem_symmDiff]; tauto
    have := Finset.min_le hm
    unfold fd at hi; rw [← hi] at this
    exact absurd (WithTop.coe_le_coe.1 this) (not_le.2 hj)
  have hb2 : ∀ j : Fin N, j < i → (j ∈ y ↔ j ∈ z) := by
    intro j hj
    by_contra hne'
    have hm : j ∈ symmDiff y z := by rw [Finset.mem_symmDiff]; tauto
    have := Finset.min_le hm
    unfold fd at h hi; rw [← h, ← hi] at this
    exact absurd (WithTop.coe_le_coe.1 this) (not_le.2 hj)
  rw [lt_fd_iff]
  intro j hj
  rcases lt_or_eq_of_le hj with hj | hj
  · rw [hb1 j hj, hb2 j hj]
  · subst hj
    rw [Finset.mem_symmDiff] at hxyi hyzi
    tauto

theorem hostRel_tree (N : ℕ) : IsTreeRel (hostRel N) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z ⟨hxy, hxz, hyz⟩
    simp only [hostRel, decide_eq_true_eq]
    constructor
    · rintro ⟨-, -, -, h⟩
      refine ⟨hxz, hxy, hyz.symm, ?_⟩
      rw [fd_eq_of_lt h, fd_comm z y]; exact h
    · rintro ⟨-, -, -, h⟩
      refine ⟨hxy, hxz, hyz, ?_⟩
      rw [fd_eq_of_lt h, fd_comm y z]; exact h
  · intro x y z ⟨hxy, hxz, hyz⟩
    simp only [hostRel, decide_eq_true_eq]
    -- values a = fd x y, b = fd y z, c = fd x z
    have hc : fd z x = fd x z := fd_comm z x
    have hyx : fd y x = fd x y := fd_comm y x
    have hzy : fd z y = fd y z := fd_comm z y
    rw [hc, hyx]
    rcases lt_trichotomy (fd x y) (fd y z) with h1 | h1 | h1
    · have e := fd_eq_of_lt h1
      refine ⟨Or.inl ⟨hxy, hxz, hyz, h1⟩, ?_, ?_, ?_⟩
      · rintro ⟨-, -, -, -, h⟩; exact absurd h (by rw [e]; exact lt_irrefl _)
      · rintro ⟨-, -, -, -, h⟩; exact absurd h (by rw [e]; exact lt_irrefl _)
      · rintro ⟨-, ⟨-, -, -, h⟩⟩; exact absurd h (by rw [e]; exact lt_irrefl _)
    · have h2 := fd_lt_of_eq hxy h1
      refine ⟨Or.inr (Or.inl ⟨hxy.symm, hyz, hxz, h2⟩), ?_, ?_, ?_⟩
      · rintro ⟨⟨-, -, -, h⟩, -⟩; exact absurd h (by rw [h1]; exact lt_irrefl _)
      · rintro ⟨⟨-, -, -, h⟩, -⟩; exact absurd h (by rw [h1]; exact lt_irrefl _)
      · rintro ⟨-, ⟨-, -, -, h⟩⟩; exact absurd h (not_lt.2 h2.le)
    · -- fd y z < fd x y : z is the outgroup
      have h1' : fd z y < fd y x := by rw [hzy, hyx]; exact h1
      have e := fd_eq_of_lt h1'
      rw [hzy, fd_comm z x] at e
      refine ⟨Or.inr (Or.inr ⟨hxz.symm, hyz.symm, hxy, by rw [e]; exact h1⟩), ?_, ?_, ?_⟩
      · rintro ⟨⟨-, -, -, h⟩, -⟩; exact absurd h (not_lt.2 h1.le)
      · rintro ⟨⟨-, -, -, h⟩, -⟩; exact absurd h (not_lt.2 h1.le)
      · rintro ⟨⟨-, -, -, h⟩, -⟩; rw [e] at h; exact absurd h (not_lt.2 h1.le)
  · intro x y z w ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩
    simp only [hostRel, decide_eq_true_eq]
    rintro ⟨-, -, -, h⟩
    by_contra hcon
    push Not at hcon
    have h1 : fd w z ≤ fd x w := hcon.1 hxw hxz hzw.symm
    have h2 : fd y z ≤ fd w y := hcon.2 hyw.symm hzw.symm hyz
    have exz := fd_eq_of_lt h
    -- fd x z ≥ min (fd x w) (fd w z) = fd w z
    have u1 := fd_ultra x w z
    rw [min_eq_right h1, exz] at u1
    -- fd w z ≥ min (fd w y) (fd y z) ≥ fd y z > fd x y
    have u2 := fd_ultra w y z
    rw [min_eq_right h2] at u2
    exact absurd (lt_of_lt_of_le h (u2.trans u1)) (lt_irrefl _)
  · intro x y z h
    simp only [hostRel, decide_eq_false_iff_not]
    rintro ⟨h1, h2, h3, -⟩
    rcases h with h | h | h <;> contradiction


/-! ## Orientations and preorder ranks of a finite tree relation -/

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Internal nodes (clusters `clusterOf C a b`, `a ≠ b`). -/
abbrev Node (C : X → X → X → Bool) : Type :=
  {K : Finset X // ∃ a b, a ≠ b ∧ K = clusterOf C a b}

/-- The side of `a` in the cluster `clusterOf C a b`. -/
def sideOf (C : X → X → X → Bool) (a b : X) : Finset X :=
  Finset.univ.filter (fun z => z = a ∨ C b z a = true)

/-- `c` is one of the two children of the cluster `K`. -/
def IsChild (C : X → X → X → Bool) (K c : Finset X) : Prop :=
  ∃ a b, a ≠ b ∧ K = clusterOf C a b ∧ c = sideOf C a b

instance (C : X → X → X → Bool) (K c : Finset X) : Decidable (IsChild C K c) := by
  unfold IsChild; infer_instance

/-- An orientation: a choice of a first child at every internal node. -/
abbrev Orient (C : X → X → X → Bool) : Type :=
  ∀ K : Node C, {c : Finset X // IsChild C K.1 c}

instance (C : X → X → X → Bool) : Nonempty (Orient C) :=
  ⟨fun K => ⟨sideOf C K.2.choose K.2.choose_spec.choose,
    K.2.choose, K.2.choose_spec.choose, K.2.choose_spec.choose_spec.1,
    K.2.choose_spec.choose_spec.2, rfl⟩⟩

/-- Preorder (w.r.t. the orientation `o`): `K'` comes before `K`. -/
def Precedes (C : X → X → X → Bool) (o : Orient C) (K' K : Node C) : Prop :=
  K.1 ⊂ K'.1 ∨ (Disjoint K'.1 K.1 ∧ ∃ J : Node C, K'.1 ⊆ (o J).1 ∧ K.1 ⊆ J.1 \ (o J).1)

instance (C : X → X → X → Bool) (o : Orient C) (K' K : Node C) :
    Decidable (Precedes C o K' K) := by
  unfold Precedes; infer_instance

/-- Preorder rank of a node. -/
def rank (C : X → X → X → Bool) (o : Orient C) (K : Node C) : ℕ :=
  (Finset.univ.filter (fun K' => Precedes C o K' K)).card

/-- The diagonal copy of the leaves in the host: bit `dep (rank K)` is set for the leaves in the
second child of `K`. -/
def copy {N : ℕ} (C : X → X → X → Bool) (o : Orient C) (dep : ℕ → Fin N) (a : X) : Str N :=
  (Finset.univ.filter (fun K : Node C => a ∈ K.1 ∧ a ∉ (o K).1)).image (fun K => dep (rank C o K))


/-! ## The host as a pattern on a finite leaf set of `ℕ`, pullbacks, the approximating family -/

/-- Host leaf labels. -/
def hostSet (N : ℕ) : Finset ℕ := Finset.range (2 ^ N)

/-- Labels of host leaves. -/
noncomputable def enc (N : ℕ) : Str N ≃ ↥(hostSet N) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_finset, Fintype.card_fin, hostSet, Fintype.card_coe, Finset.card_range])

/-- The host tree on its labels. -/
noncomputable def hostPat (N : ℕ) : Pattern ↥(hostSet N) :=
  ⟨fun a b c => hostRel N ((enc N).symm a) ((enc N).symm b) ((enc N).symm c),
    (hostRel_tree N).comap (enc N).symm.toEmbedding⟩

/-- Pull back a pattern along a map (falling back to `dflt` if the result is not a tree). -/
noncomputable def pullback {Y W : Type} (Q : Pattern W) (f : Y → W) (dflt : Pattern Y) :
    Pattern Y := by
  classical
  exact if h : IsTreeRel (fun a b c => Q.1 (f a) (f b) (f c)) then ⟨_, h⟩ else dflt

/-- The law of the output of `F` on the host, pulled back along the diagonal copy. -/
noncomputable def copyLaw (F : TreeTransformation) {N : ℕ} (S : Finset ℕ) (T : Pattern ↥S)
    (o : Orient T.1) (dep : ℕ → Fin N) : PMF (Pattern ↥S) :=
  (F.law (hostSet N) (hostPat N)).map (fun Q => pullback Q (fun a => enc N (copy T.1 o dep a)) T)

/-- The `n`-th approximating family: average over uniform orientations for inputs with at most
`n` leaves, and `F` itself otherwise. -/
noncomputable def famAt (F : TreeTransformation) (n : ℕ) {N : ℕ} (dep : ℕ → Fin N)
    (S : Finset ℕ) (T : Pattern ↥S) : PMF (Pattern ↥S) := by
  classical
  exact if S.card ≤ n then (PMF.uniformOfFintype (Orient T.1)).bind (fun o => copyLaw F S T o dep)
    else F.law S T

/-- Increasing enumeration of a set of depths (junk value `0` past its size). -/
noncomputable def depOf {N : ℕ} (hN : 0 < N) (K : Finset (Fin N)) : ℕ → Fin N := fun i =>
  if h : i < K.card then K.orderEmbOfFin rfl ⟨i, h⟩ else ⟨0, hN⟩

end PhyloCSP.PI


-- ===== module Copy =====
set_option autoImplicit false
open scoped ENNReal
namespace PhyloCSP.PI

variable {X : Type} [Fintype X] [DecidableEq X]

section CopyAux
variable {C : X → X → X → Bool}

/-! ### Axiom wrappers for tree relations -/

theorem cpy_dist (h : IsTreeRel C) {x y z : X} (hT : C x y z = true) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have h4 := h.2.2.2
  refine ⟨?_, ?_, ?_⟩ <;> intro e <;> subst e
  · rw [h4 _ _ _ (Or.inl rfl)] at hT; exact Bool.false_ne_true hT
  · rw [h4 _ _ _ (Or.inr (Or.inl rfl))] at hT; exact Bool.false_ne_true hT
  · rw [h4 _ _ _ (Or.inr (Or.inr rfl))] at hT; exact Bool.false_ne_true hT

theorem cpy_sym (h : IsTreeRel C) {x y z : X} (hT : C x y z = true) : C x z y = true :=
  (h.1 x y z (cpy_dist h hT)).1 hT

theorem cpy_uniq (h : IsTreeRel C) {x y z : X} (h1 : C x y z = true) (h2 : C y x z = true) :
    False :=
  (h.2.1 x y z (cpy_dist h h1)).2.1 ⟨h1, h2⟩

theorem cpy_total (h : IsTreeRel C) {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    C x y z = true ∨ C y x z = true ∨ C z x y = true :=
  (h.2.1 x y z ⟨hxy, hxz, hyz⟩).1

theorem cpy_comp (h : IsTreeRel C) {x y z : X} (w : X) (hT : C x y z = true) (hwz : w ≠ z) :
    C x w z = true ∨ C w y z = true := by
  obtain ⟨hxy, hxz, hyz⟩ := cpy_dist h hT
  by_cases hwx : w = x
  · subst hwx; exact Or.inr hT
  by_cases hwy : w = y
  · subst hwy; exact Or.inl hT
  exact h.2.2.1 x y z w ⟨hxy, hxz, Ne.symm hwx, hyz, Ne.symm hwy, Ne.symm hwz⟩ hT

/-! ### Clusters and sides -/

theorem cpy_not_mem_cl (h : IsTreeRel C) (z a b : X) :
    z ∉ clusterOf C a b ↔ C z a b = true := by
  simp only [clusterOf, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
    Bool.not_eq_false]
  constructor
  · exact fun h' => h'.2.2
  · intro hT; obtain ⟨h1, h2, -⟩ := cpy_dist h hT; exact ⟨h1, h2, hT⟩

theorem cpy_mem_cl (h : IsTreeRel C) (z a b : X) :
    z ∈ clusterOf C a b ↔ ¬ C z a b = true := by
  rw [← cpy_not_mem_cl h, not_not]

theorem cpy_mem_side (z a b : X) : z ∈ sideOf C a b ↔ z = a ∨ C b z a = true := by
  simp only [sideOf, Finset.mem_filter, Finset.mem_univ, true_and]

theorem cpy_cl_comm (h : IsTreeRel C) (a b : X) : clusterOf C a b = clusterOf C b a := by
  ext z; rw [cpy_mem_cl h, cpy_mem_cl h]
  exact not_congr ⟨cpy_sym h, cpy_sym h⟩

theorem cpy_T_trans (h : IsTreeRel C) {z a b y : X} (h1 : C z a y = true)
    (h2 : C z b y = true) (hab : a ≠ b) : C z a b = true := by
  rcases cpy_comp h b (cpy_sym h h1) (Ne.symm hab) with h3 | h3
  · exact cpy_sym h h3
  rcases cpy_comp h a (cpy_sym h h2) hab with h4 | h4
  · exact h4
  exact (cpy_uniq h (cpy_sym h h4) (cpy_sym h h3)).elim

theorem cpy_T_two (h : IsTreeRel C) {x y a b : X} (ha : a = x ∨ C y a x = true)
    (hb : b = x ∨ C y b x = true) (hab : a ≠ b) : C y a b = true := by
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact cpy_sym h hb
  · rcases hb with rfl | hb
    · exact ha
    · exact cpy_T_trans h ha hb hab

theorem cpy_out1 (h : IsTreeRel C) {z x y a : X} (hT : C z x y = true)
    (ha : a ∈ clusterOf C x y) (hay : a ≠ y) : C z a y = true := by
  by_cases hax : a = x
  · subst hax; exact hT
  rcases cpy_comp h a hT hay with h1 | h1
  · exact h1
  · exact ((cpy_mem_cl h a x y).1 ha h1).elim

theorem cpy_out (h : IsTreeRel C) {z x y a b : X} (hT : C z x y = true)
    (ha : a ∈ clusterOf C x y) (hb : b ∈ clusterOf C x y) (hab : a ≠ b) :
    C z a b = true := by
  by_cases hay : a = y
  · subst hay
    exact cpy_sym h (cpy_out1 h hT hb (Ne.symm hab))
  by_cases hby : b = y
  · subst hby; exact cpy_out1 h hT ha hay
  exact cpy_T_trans h (cpy_out1 h hT ha hay) (cpy_out1 h hT hb hby) hab

theorem cpy_cl_sub (h : IsTreeRel C) {x y a b : X} (ha : a ∈ clusterOf C x y)
    (hb : b ∈ clusterOf C x y) (hab : a ≠ b) : clusterOf C a b ⊆ clusterOf C x y := by
  intro z hz
  by_contra hz'
  rw [cpy_not_mem_cl h] at hz'
  exact (cpy_not_mem_cl h z a b).2 (cpy_out h hz' ha hb hab) hz

theorem cpy_cl_sup (h : IsTreeRel C) {x y a b : X} (ha : a ∈ clusterOf C x y)
    (hb : b ∉ clusterOf C x y) : clusterOf C x y ⊆ clusterOf C a b := by
  intro z hz
  by_contra hz'
  rw [cpy_not_mem_cl h] at hz' hb
  have hza : z ≠ a := (cpy_dist h hz').1
  have h1 := cpy_out h hb ha hz (Ne.symm hza)
  exact cpy_uniq h (cpy_sym h hz') (cpy_sym h h1)

theorem cpy_side_sub (h : IsTreeRel C) {x y a : X} (ha : a ∈ sideOf C x y) :
    a ∈ clusterOf C x y := by
  rw [cpy_mem_side] at ha
  rw [cpy_mem_cl h]
  intro h1
  rcases ha with rfl | ha
  · exact (cpy_dist h h1).1 rfl
  · exact cpy_uniq h (cpy_sym h h1) ha

theorem cpy_not_side (h : IsTreeRel C) {x y b : X} (hxy : x ≠ y) (hb : b ∈ clusterOf C x y)
    (hb' : b ∉ sideOf C x y) : b = y ∨ C x b y = true := by
  rw [cpy_mem_side, not_or] at hb'
  rw [cpy_mem_cl h] at hb
  by_cases hby : b = y
  · exact Or.inl hby
  right
  rcases cpy_total h (Ne.symm hb'.1 : x ≠ b) hxy hby with h1 | h1 | h1
  · exact h1
  · exact (hb h1).elim
  · exact (hb'.2 (cpy_sym h h1)).elim

theorem cpy_S (h : IsTreeRel C) {x y z b : X} (hxy : x ≠ y) (h1 : C x b y = true)
    (h2 : C z x b = true) : C z x y = true := by
  rcases cpy_comp h y (cpy_sym h h2) (Ne.symm hxy) with h3 | h3
  · exact cpy_sym h h3
  · exact (cpy_uniq h (cpy_sym h h1) (cpy_sym h h3)).elim

theorem cpy_cl_eq (h : IsTreeRel C) {x y a b : X} (hxy : x ≠ y) (ha : a ∈ sideOf C x y)
    (hb : b ∈ clusterOf C x y) (hb' : b ∉ sideOf C x y) :
    clusterOf C a b = clusterOf C x y := by
  have hab : a ≠ b := fun e => hb' (e ▸ ha)
  apply Finset.Subset.antisymm (cpy_cl_sub h (cpy_side_sub h ha) hb hab)
  intro z hz
  by_contra hz'
  rw [cpy_not_mem_cl h] at hz'
  apply (cpy_not_mem_cl h z x y).2 _ hz
  have hb2 := cpy_not_side h hxy hb hb'
  rw [cpy_mem_side] at ha
  rcases ha with rfl | ha
  · rcases hb2 with rfl | hb2
    · exact hz'
    · exact cpy_S h hxy hb2 hz'
  · rcases hb2 with rfl | hb2
    · exact cpy_sym h (cpy_S h (Ne.symm hxy) ha (cpy_sym h hz'))
    · rcases cpy_comp h x hz' (cpy_dist h hb2).1 with h3 | h3
      · exact cpy_S h hxy hb2 h3
      · exfalso
        rcases cpy_comp h b ha (Ne.symm (cpy_dist h hb2).1) with h4 | h4
        · exact cpy_uniq h (cpy_sym h hb2) (cpy_sym h h4)
        · exact cpy_uniq h (cpy_sym h h4) (cpy_sym h h3)

theorem cpy_side_xor (h : IsTreeRel C) {x y a b : X} (hxy : x ≠ y) (hab : a ≠ b)
    (he : clusterOf C a b = clusterOf C x y) : a ∈ sideOf C x y ↔ b ∉ sideOf C x y := by
  constructor
  · intro ha hb
    rw [cpy_mem_side] at ha hb
    have hT := cpy_T_two h ha hb hab
    have hy : y ∈ clusterOf C a b := by
      rw [he, cpy_cl_comm h]; exact mem_clusterOf_left C y x
    exact (cpy_mem_cl h y a b).1 hy hT
  · intro hb
    by_contra ha
    have ha2 := cpy_not_side h hxy (by rw [← he]; exact mem_clusterOf_left C a b) ha
    have hb2 := cpy_not_side h hxy
      (by rw [← he, cpy_cl_comm h]; exact mem_clusterOf_left C b a) hb
    have hT := cpy_T_two h ha2 hb2 hab
    have hx : x ∈ clusterOf C a b := by rw [he]; exact mem_clusterOf_left C x y
    exact (cpy_mem_cl h x a b).1 hx hT

/-! ### Nodes and ranks -/

theorem cpy_node_ne (K : Node C) : K.1.Nonempty := by
  obtain ⟨x, y, -, hK⟩ := K.2
  exact ⟨x, by rw [hK]; exact mem_clusterOf_left C x y⟩

theorem cpy_not_prec_self (o : Orient C) (K : Node C) : ¬ Precedes C o K K := by
  rintro (h | ⟨hd, -⟩)
  · exact (ssubset_irrefl _) h
  · rw [Finset.disjoint_self_iff_empty] at hd
    exact (cpy_node_ne K).ne_empty hd

theorem cpy_rank_lt (o : Orient C) {K K' : Node C} (hs : K.1 ⊂ K'.1) :
    rank C o K' < rank C o K := by
  unfold rank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨K', ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inl hs
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact cpy_not_prec_self o K'
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
    rcases hJ with h1 | ⟨hd, L, h1, h2⟩
    · exact Or.inl (hs.trans h1)
    · exact Or.inr ⟨Finset.disjoint_of_subset_right hs.subset hd, L, h1, hs.subset.trans h2⟩

theorem cpy_rank_le (o : Orient C) {K K' : Node C} (hs : K.1 ⊆ K'.1) :
    rank C o K' ≤ rank C o K := by
  rcases hs.eq_or_ssubset with he | he
  · exact (congrArg (rank C o) (Subtype.ext he : K = K')).ge
  · exact (cpy_rank_lt o he).le

theorem cpy_node_sub (h : IsTreeRel C) (K : Node C) {a b : X} (ha : a ∈ K.1) (hb : b ∈ K.1)
    (hab : a ≠ b) : clusterOf C a b ⊆ K.1 := by
  obtain ⟨x, y, -, hK⟩ := K.2
  rw [hK] at ha hb ⊢
  exact cpy_cl_sub h ha hb hab

theorem cpy_claim1 (h : IsTreeRel C) (o : Orient C) (K : Node C) {a b : X}
    (ha : a ∈ K.1) (ha' : a ∉ (o K).1) (hb : ¬ (b ∈ K.1 ∧ b ∉ (o K).1)) :
    K.1 ⊆ clusterOf C a b := by
  obtain ⟨x, y, hxy, hK, hc⟩ := (o K).2
  by_cases hbK : b ∈ K.1
  · have hbo : b ∈ (o K).1 := by
      by_contra hh; exact hb ⟨hbK, hh⟩
    rw [hc] at hbo ha'
    rw [hK] at ha hbK ⊢
    have e := cpy_cl_eq h hxy hbo ha ha'
    intro z hz
    rw [cpy_cl_comm h a b, e]; exact hz
  · rw [hK] at ha hbK ⊢
    exact cpy_cl_sup h ha hbK

theorem cpy_claim2 (h : IsTreeRel C) (o : Orient C) (K : Node C) {a b : X} (hab : a ≠ b)
    (hK : K.1 = clusterOf C a b) : a ∉ (o K).1 ↔ b ∈ (o K).1 := by
  obtain ⟨x, y, hxy, hK', hc⟩ := (o K).2
  rw [hc]
  have := cpy_side_xor h hxy hab (hK.symm.trans hK')
  tauto

theorem cpy_mem_copy {N : ℕ} (o : Orient C) (dep : ℕ → Fin N) (a : X) (i : Fin N) :
    i ∈ copy C o dep a ↔ ∃ K : Node C, (a ∈ K.1 ∧ a ∉ (o K).1) ∧ dep (rank C o K) = i := by
  simp only [copy, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

theorem cpy_dep_le {N n : ℕ} {dep : ℕ → Fin N} (hdep : ∀ i j, i < j → j < n → dep i < dep j)
    {i j : ℕ} (hij : i ≤ j) (hj : j < n) : dep i ≤ dep j := by
  rcases hij.lt_or_eq with h | h
  · exact (hdep i j h hj).le
  · exact le_of_eq (congrArg dep h)

theorem cpy_dep_lt_iff {N n : ℕ} {dep : ℕ → Fin N}
    (hdep : ∀ i j, i < j → j < n → dep i < dep j)
    {i j : ℕ} (hi : i < n) (hj : j < n) : dep i < dep j ↔ i < j := by
  constructor
  · intro h; by_contra h'; exact absurd h (not_lt.2 (cpy_dep_le hdep (not_lt.1 h') hi))
  · intro h; exact hdep i j h hj

end CopyAux

theorem rank_lt_card (C : X → X → X → Bool) (o : Orient C) (K : Node C) :
    rank C o K < Fintype.card (Node C) := by
  unfold rank
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
  exact ⟨K, Finset.mem_univ _, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact cpy_not_prec_self o K⟩

theorem card_node_le (C : X → X → X → Bool) :
    Fintype.card (Node C) ≤ Fintype.card X * Fintype.card X := by
  let f : {p : X × X // p.1 ≠ p.2} → Node C :=
    fun p => ⟨clusterOf C p.1.1 p.1.2, p.1.1, p.1.2, p.2, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨K, a, b, hab, hK⟩
    exact ⟨⟨(a, b), hab⟩, Subtype.ext hK.symm⟩
  calc Fintype.card (Node C) ≤ Fintype.card {p : X × X // p.1 ≠ p.2} :=
        Fintype.card_le_of_surjective f hf
    _ ≤ Fintype.card (X × X) := Fintype.card_subtype_le _
    _ = _ := Fintype.card_prod _ _

theorem copy_congr {N : ℕ} (C : X → X → X → Bool) (o : Orient C) (dep dep' : ℕ → Fin N)
    (h : ∀ i < Fintype.card (Node C), dep i = dep' i) : copy C o dep = copy C o dep' := by
  funext a
  unfold copy
  apply Finset.image_congr
  intro K _
  exact h _ (rank_lt_card C o K)

theorem cpy_fd_aux {N : ℕ} (P : Pattern X) (o : Orient P.1) (dep : ℕ → Fin N)
    (hdep : ∀ i j, i < j → j < Fintype.card (Node P.1) → dep i < dep j)
    (a b : X) (hab : a ≠ b) (K0 : Node P.1) (hK0 : K0.1 = clusterOf P.1 a b)
    (ha : a ∉ (o K0).1) :
    fd (copy P.1 o dep a) (copy P.1 o dep b) =
      ((dep (rank P.1 o K0) : Fin N) : WithTop (Fin N)) := by
  have h := P.2
  have hlt := fun K => rank_lt_card P.1 o K
  have hb : b ∈ (o K0).1 := (cpy_claim2 h o K0 hab hK0).1 ha
  have haK0 : a ∈ K0.1 := by rw [hK0]; exact mem_clusterOf_left _ a b
  have hmem : dep (rank P.1 o K0) ∈ symmDiff (copy P.1 o dep a) (copy P.1 o dep b) := by
    rw [Finset.mem_symmDiff]
    left
    refine ⟨(cpy_mem_copy o dep a _).2 ⟨K0, ⟨haK0, ha⟩, rfl⟩, ?_⟩
    intro hc
    obtain ⟨K, ⟨hbK, hboK⟩, hK⟩ := (cpy_mem_copy o dep b _).1 hc
    have hr : rank P.1 o K = rank P.1 o K0 := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h1 | h1
      · exact absurd hK (ne_of_lt (hdep _ _ h1 (hlt K0)))
      · exact absurd hK (ne_of_gt (hdep _ _ h1 (hlt K)))
    by_cases haK : a ∈ K.1 ∧ a ∉ (o K).1
    · have hsub : K0.1 ⊆ K.1 := by rw [hK0]; exact cpy_node_sub h K haK.1 hbK hab
      rcases hsub.eq_or_ssubset with he | he
      · have : K0 = K := Subtype.ext he
        subst this; exact hboK hb
      · exact absurd hr (ne_of_lt (cpy_rank_lt o he))
    · have hsub : K.1 ⊆ K0.1 := by
        rw [hK0, cpy_cl_comm h]; exact cpy_claim1 h o K hbK hboK haK
      rcases hsub.eq_or_ssubset with he | he
      · have : K = K0 := Subtype.ext he
        subst this; exact haK ⟨haK0, ha⟩
      · exact absurd hr (ne_of_gt (cpy_rank_lt o he))
  have hlow : ∀ i ∈ symmDiff (copy P.1 o dep a) (copy P.1 o dep b),
      dep (rank P.1 o K0) ≤ i := by
    intro i hi
    rw [Finset.mem_symmDiff] at hi
    rcases hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩
    · obtain ⟨K, hKa, rfl⟩ := (cpy_mem_copy o dep a _).1 hi1
      have hKb : ¬ (b ∈ K.1 ∧ b ∉ (o K).1) := fun hh =>
        hi2 ((cpy_mem_copy o dep b _).2 ⟨K, hh, rfl⟩)
      have hsub : K.1 ⊆ K0.1 := by rw [hK0]; exact cpy_claim1 h o K hKa.1 hKa.2 hKb
      exact cpy_dep_le hdep (cpy_rank_le o hsub) (hlt K)
    · obtain ⟨K, hKb, rfl⟩ := (cpy_mem_copy o dep b _).1 hi1
      have hKa : ¬ (a ∈ K.1 ∧ a ∉ (o K).1) := fun hh =>
        hi2 ((cpy_mem_copy o dep a _).2 ⟨K, hh, rfl⟩)
      have hsub : K.1 ⊆ K0.1 := by
        rw [hK0, cpy_cl_comm h]; exact cpy_claim1 h o K hKb.1 hKb.2 hKa
      exact cpy_dep_le hdep (cpy_rank_le o hsub) (hlt K)
  unfold fd
  exact le_antisymm (Finset.min_le hmem)
    (Finset.le_min fun i hi => WithTop.coe_le_coe.2 (hlow i hi))

theorem copy_fd {N : ℕ} (P : Pattern X) (o : Orient P.1) (dep : ℕ → Fin N)
    (hdep : ∀ i j, i < j → j < Fintype.card (Node P.1) → dep i < dep j)
    (a b : X) (hab : a ≠ b) :
    fd (copy P.1 o dep a) (copy P.1 o dep b) =
      ((dep (rank P.1 o ⟨clusterOf P.1 a b, a, b, hab, rfl⟩) : Fin N) : WithTop (Fin N)) := by
  have h := P.2
  by_cases ha : a ∉ (o ⟨clusterOf P.1 a b, a, b, hab, rfl⟩).1
  · exact cpy_fd_aux P o dep hdep a b hab _ rfl ha
  · have hb : b ∉ (o ⟨clusterOf P.1 a b, a, b, hab, rfl⟩).1 := fun hb' =>
      ha ((cpy_claim2 h o _ hab rfl).2 hb')
    rw [fd_comm]
    exact cpy_fd_aux P o dep hdep b a hab.symm _ (cpy_cl_comm h a b) hb

theorem cpy_inj {N : ℕ} (P : Pattern X) (o : Orient P.1) (dep : ℕ → Fin N)
    (hdep : ∀ i j, i < j → j < Fintype.card (Node P.1) → dep i < dep j) :
    Function.Injective (copy P.1 o dep) := by
  intro a b hc
  by_contra hab
  have e := copy_fd P o dep hdep a b hab
  rw [hc, (fd_eq_top_iff _ _).2 rfl] at e
  exact WithTop.top_ne_coe e

theorem copy_hostRel {N : ℕ} (P : Pattern X) (o : Orient P.1) (dep : ℕ → Fin N)
    (hdep : ∀ i j, i < j → j < Fintype.card (Node P.1) → dep i < dep j) (a b c : X) :
    hostRel N (copy P.1 o dep a) (copy P.1 o dep b) (copy P.1 o dep c) = P.1 a b c := by
  have h := P.2
  have hinj := cpy_inj P o dep hdep
  have hlt := fun K => rank_lt_card P.1 o K
  by_cases hd : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · obtain ⟨hab, hac, hbc⟩ := hd
    rw [Bool.eq_iff_iff]
    simp only [hostRel, decide_eq_true_eq]
    rw [copy_fd P o dep hdep a b hab, copy_fd P o dep hdep b c hbc, WithTop.coe_lt_coe,
      cpy_dep_lt_iff hdep (hlt _) (hlt _)]
    have hbab : b ∈ clusterOf P.1 a b := by
      rw [cpy_cl_comm h]; exact mem_clusterOf_left _ b a
    constructor
    · rintro ⟨-, -, -, hr⟩
      by_contra hT
      rcases cpy_total h hab hac hbc with h1 | h1 | h1
      · exact hT h1
      · have e : clusterOf P.1 a b = clusterOf P.1 b c := by
          apply Finset.Subset.antisymm
          · apply cpy_cl_sub h _ (mem_clusterOf_left _ b c) hab
            rw [cpy_mem_cl h]; exact fun h2 => cpy_uniq h h2 h1
          · apply cpy_cl_sub h hbab _ hbc
            rw [cpy_mem_cl h]; exact fun h2 => cpy_uniq h (cpy_sym h h2) (cpy_sym h h1)
        have e2 := congrArg (rank P.1 o)
          (Subtype.ext e : (⟨_, a, b, hab, rfl⟩ : Node P.1) = ⟨_, b, c, hbc, rfl⟩)
        omega
      · have hsub : clusterOf P.1 a b ⊆ clusterOf P.1 b c := by
          apply cpy_cl_sub h _ (mem_clusterOf_left _ b c) hab
          rw [cpy_mem_cl h]; exact fun h2 => cpy_uniq h (cpy_sym h h2) h1
        have hss : clusterOf P.1 a b ⊂ clusterOf P.1 b c :=
          (Finset.ssubset_iff_of_subset hsub).2 ⟨c, by
            rw [cpy_cl_comm h]; exact mem_clusterOf_left _ c b,
            (cpy_not_mem_cl h c a b).2 h1⟩
        have := cpy_rank_lt o (K := ⟨_, a, b, hab, rfl⟩) (K' := ⟨_, b, c, hbc, rfl⟩) hss
        omega
    · intro hT
      refine ⟨hinj.ne hab, hinj.ne hac, hinj.ne hbc, ?_⟩
      have hsub : clusterOf P.1 b c ⊆ clusterOf P.1 a b := by
        apply cpy_cl_sub h hbab _ hbc
        rw [cpy_mem_cl h]; exact fun h2 => cpy_uniq h (cpy_sym h hT) h2
      have hss : clusterOf P.1 b c ⊂ clusterOf P.1 a b :=
        (Finset.ssubset_iff_of_subset hsub).2 ⟨a, mem_clusterOf_left _ a b,
          (cpy_not_mem_cl h a b c).2 hT⟩
      exact cpy_rank_lt o (K := ⟨_, b, c, hbc, rfl⟩) (K' := ⟨_, a, b, hab, rfl⟩) hss
  · have hd' : a = b ∨ a = c ∨ b = c := by
      by_contra hh; push Not at hh; exact hd hh
    rw [h.2.2.2 a b c hd']
    simp only [hostRel, decide_eq_false_iff_not]
    rintro ⟨h1, h2, h3, -⟩
    rcases hd' with e | e | e
    · exact h1 (congrArg _ e)
    · exact h2 (congrArg _ e)
    · exact h3 (congrArg _ e)

theorem copy_injective {N : ℕ} (P : Pattern X) (o : Orient P.1) (dep : ℕ → Fin N)
    (hdep : ∀ i j, i < j → j < Fintype.card (Node P.1) → dep i < dep j) :
    Function.Injective (copy P.1 o dep) :=
  cpy_inj P o dep hdep

end PhyloCSP.PI


-- ===== module Aut =====
set_option autoImplicit false
open scoped ENNReal
namespace PhyloCSP.PI

section AutAux

variable {N : ℕ} {Y : Type}

theorem aut_lt_fd_iff' (A B : Str N) (i : Fin N) :
    (i : WithTop (Fin N)) < fd A B ↔
      (A.filter (· < i) = B.filter (· < i)) ∧ (i ∈ A ↔ i ∈ B) := by
  rw [lt_fd_iff]
  constructor
  · intro h
    refine ⟨?_, h i le_rfl⟩
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(h j h2.le).1 h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(h j h2.le).2 h1, h2⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases lt_or_eq_of_le hj with hj | hj
    · have := congrArg (fun s : Finset (Fin N) => j ∈ s) h1
      simp only [Finset.mem_filter, hj, and_true, eq_iff_iff] at this
      exact this
    · subst hj; exact h2

theorem aut_filter_eq_of_lt_fd (A B : Str N) (i : Fin N) :
    (A.filter (· < i) = B.filter (· < i)) ↔ ∀ j : Fin N, j < i → (j : WithTop (Fin N)) < fd A B := by
  constructor
  · intro h j hj
    rw [lt_fd_iff]
    intro k hk
    have := congrArg (fun s : Finset (Fin N) => k ∈ s) h
    simp only [Finset.mem_filter, lt_of_le_of_lt hk hj, and_true, eq_iff_iff] at this
    exact this
  · intro h
    ext j
    simp only [Finset.mem_filter]
    by_cases hj : j < i
    · have := (lt_fd_iff A B j).1 (h j hj) j le_rfl
      simp only [hj, and_true]; exact this
    · simp [hj]

theorem aut_withTop_ext (x z : WithTop (Fin N))
    (h : ∀ i : Fin N, (i : WithTop (Fin N)) < x ↔ (i : WithTop (Fin N)) < z) : x = z := by
  have hle : ∀ x z : WithTop (Fin N),
      (∀ i : Fin N, (i : WithTop (Fin N)) < x ↔ (i : WithTop (Fin N)) < z) → x ≤ z := by
    intro x z h
    by_contra hc
    push Not at hc
    have hz : z ≠ ⊤ := ne_top_of_lt hc
    obtain ⟨m, rfl⟩ := WithTop.ne_top_iff_exists.1 hz
    exact lt_irrefl _ ((h m).1 hc)
  exact le_antisymm (hle x z h) (hle z x (fun i => (h i).symm))

/-- The correction bit. -/
noncomputable def autPhi (y y' : Y → Str N) (p : Str N) (i : Fin N) : Bool := by
  classical
  exact if h : ∃ a, (y a).filter (· < i) = p then
    Bool.xor (decide (i ∈ y h.choose)) (decide (i ∈ y' h.choose)) else false

/-- The triangular XOR map. -/
noncomputable def autFun (y y' : Y → Str N) (B : Str N) : Str N := by
  classical
  exact Finset.univ.filter
    (fun i => Bool.xor (decide (i ∈ B)) (autPhi y y' (B.filter (· < i)) i) = true)

theorem aut_mem (y y' : Y → Str N) (B : Str N) (i : Fin N) :
    i ∈ autFun y y' B ↔
      Bool.xor (decide (i ∈ B)) (autPhi y y' (B.filter (· < i)) i) = true := by
  classical
  unfold autFun
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem aut_agree (y y' : Y → Str N) (A B : Str N) (i : Fin N)
    (h : A.filter (· < i) = B.filter (· < i)) :
    (i ∈ autFun y y' A ↔ i ∈ autFun y y' B) ↔ (i ∈ A ↔ i ∈ B) := by
  rw [aut_mem, aut_mem, h]
  generalize autPhi y y' (B.filter (· < i)) i = c
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> cases c <;> simp [hA, hB]

theorem aut_fd (y y' : Y → Str N) (A B : Str N) :
    fd (autFun y y' A) (autFun y y' B) = fd A B := by
  have key : ∀ i : Fin N, (i : WithTop (Fin N)) < fd (autFun y y' A) (autFun y y' B) ↔
      (i : WithTop (Fin N)) < fd A B := by
    intro i
    rw [lt_fd_iff, lt_fd_iff]
    constructor
    · intro hg
      have : ∀ n : ℕ, ∀ j : Fin N, j.val = n → j ≤ i → (j ∈ A ↔ j ∈ B) := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro j hjn hj
          have hf : A.filter (· < j) = B.filter (· < j) := by
            ext k; simp only [Finset.mem_filter]
            by_cases hk : k < j
            · have := ih k.val (hjn ▸ hk) k rfl (hk.le.trans hj)
              simp only [hk, and_true]; exact this
            · simp [hk]
          exact (aut_agree y y' A B j hf).1 (hg j hj)
      intro j hj
      exact this j.val j rfl hj
    · intro h j hj
      have hf : A.filter (· < j) = B.filter (· < j) := by
        ext k; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨(h k (h2.le.trans hj)).1 h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨(h k (h2.le.trans hj)).2 h1, h2⟩
      exact (aut_agree y y' A B j hf).2 (h j hj)
  exact aut_withTop_ext _ _ key

theorem aut_on (y y' : Y → Str N) (h : ∀ a b, fd (y a) (y b) = fd (y' a) (y' b)) (a : Y) :
    autFun y y' (y a) = y' a := by
  ext i
  rw [aut_mem]
  have hex : ∃ b, (y b).filter (· < i) = (y a).filter (· < i) := ⟨a, rfl⟩
  have hb := hex.choose_spec
  have hb' : (y' hex.choose).filter (· < i) = (y' a).filter (· < i) := by
    rw [aut_filter_eq_of_lt_fd] at hb ⊢
    intro j hj; rw [← h]; exact hb j hj
  have hiff : (i ∈ y hex.choose ↔ i ∈ y a) ↔ (i ∈ y' hex.choose ↔ i ∈ y' a) := by
    have h1 := aut_lt_fd_iff' (y hex.choose) (y a) i
    have h2 := aut_lt_fd_iff' (y' hex.choose) (y' a) i
    rw [h hex.choose a, h2] at h1
    constructor
    · intro hh; exact (h1.2 ⟨hb, hh⟩).2
    · intro hh; exact (h1.1 ⟨hb', hh⟩).2
  have hphi : autPhi y y' ((y a).filter (· < i)) i =
      Bool.xor (decide (i ∈ y hex.choose)) (decide (i ∈ y' hex.choose)) := by
    unfold autPhi
    rw [dif_pos hex]
  rw [hphi]
  by_cases h1 : i ∈ y a <;> by_cases h2 : i ∈ y hex.choose <;>
    by_cases h3 : i ∈ y' hex.choose <;> by_cases h4 : i ∈ y' a <;> simp_all

theorem aut_exists (y y' : Y → Str N) (h : ∀ a b, fd (y a) (y b) = fd (y' a) (y' b)) :
    ∃ g : Str N ≃ Str N, (∀ A B, fd (g A) (g B) = fd A B) ∧ ∀ a, g (y a) = y' a := by
  have hinj : Function.Injective (autFun y y') := by
    intro A B hAB
    have := aut_fd y y' A B
    rw [hAB, (fd_eq_top_iff _ _).2 rfl] at this
    exact (fd_eq_top_iff _ _).1 this.symm
  have hbij := Finite.injective_iff_bijective.1 hinj
  exact ⟨Equiv.ofBijective _ hbij, fun A B => aut_fd y y' A B, fun a => aut_on y y' h a⟩

theorem aut_hostRel (g : Str N ≃ Str N) (hg : ∀ A B, fd (g A) (g B) = fd A B) (A B E : Str N) :
    hostRel N (g A) (g B) (g E) = hostRel N A B E := by
  simp only [hostRel, hg, ne_eq, g.injective.eq_iff]

end AutAux

/-- The law of the pulled-back output depends only on the first-difference profile of the
copy (via an automorphism of the host tree and equivariance of `F`). -/
theorem law_eq_of_fd_eq (F : TreeTransformation) (N : ℕ) {Y : Type} [Fintype Y] [DecidableEq Y]
    (y y' : Y → Str N) (h : ∀ a b, fd (y a) (y b) = fd (y' a) (y' b)) (dflt : Pattern Y) :
    (F.law (hostSet N) (hostPat N)).map (fun Q => pullback Q (fun a => enc N (y a)) dflt) =
      (F.law (hostSet N) (hostPat N)).map (fun Q => pullback Q (fun a => enc N (y' a)) dflt) := by
  obtain ⟨g, hg, hgy⟩ := aut_exists y' y (fun a b => (h a b).symm)
  let σ : ↥(hostSet N) ≃ ↥(hostSet N) := (enc N).symm.trans (g.trans (enc N))
  have hσ : (hostPat N).relabel σ = hostPat N := by
    apply Subtype.ext
    funext a b c
    have hgs : ∀ A B, fd (g.symm A) (g.symm B) = fd A B := by
      intro A B
      have := hg (g.symm A) (g.symm B)
      simp only [Equiv.apply_symm_apply] at this
      exact this.symm
    have := aut_hostRel g.symm hgs ((enc N).symm a) ((enc N).symm b) ((enc N).symm c)
    simpa [Pattern.relabel, Pattern.comap, hostPat, σ] using this
  have hlaw := F.equivariant _ _ σ (hostPat N)
  rw [hσ] at hlaw
  conv_lhs => rw [hlaw]
  rw [PMF.map_comp]
  congr 1
  funext Q
  have hy : ∀ a, σ.symm (enc N (y a)) = enc N (y' a) := by
    intro a
    simp only [σ, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    rw [← hgy a, Equiv.symm_apply_apply]
  have hfun : (fun a b c => (Q.relabel σ).1 (enc N (y a)) (enc N (y b)) (enc N (y c))) =
      (fun a b c => Q.1 (enc N (y' a)) (enc N (y' b)) (enc N (y' c))) := by
    funext a b c
    simp only [Pattern.relabel, Pattern.comap, Function.Embedding.coeFn_mk]
    rw [hy a, hy b, hy c]
  simp only [Function.comp_apply, pullback]
  rw [hfun]

end PhyloCSP.PI


-- ===== module Restrict =====
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped ENNReal
namespace PhyloCSP.PI

section RstTree
variable {X : Type} [Fintype X] [DecidableEq X] {C : X → X → X → Bool}

theorem rst_mem_cl {a b z : X} : z ∈ clusterOf C a b ↔ (z = a ∨ z = b ∨ C z a b = false) := by
  simp [clusterOf]

theorem rst_mem_cl_left (a b : X) : a ∈ clusterOf C a b := by simp [clusterOf]

theorem rst_mem_cl_right (a b : X) : b ∈ clusterOf C a b := by simp [clusterOf]

theorem rst_mem_side {a b z : X} : z ∈ sideOf C a b ↔ (z = a ∨ C b z a = true) := by
  simp [sideOf]

theorem rst_t_false (hT : IsTreeRel C) {x y z : X} (h : C x y z = true) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨?_, ?_, ?_⟩ <;> intro he
  · rw [hT.2.2.2 x y z (Or.inl he)] at h; exact absurd h (by simp)
  · rw [hT.2.2.2 x y z (Or.inr (Or.inl he))] at h; exact absurd h (by simp)
  · rw [hT.2.2.2 x y z (Or.inr (Or.inr he))] at h; exact absurd h (by simp)

theorem rst_t_symm (hT : IsTreeRel C) (x y z : X) : C x y z = C x z y := by
  by_cases h : x ≠ y ∧ x ≠ z ∧ y ≠ z
  · have := hT.1 x y z h
    cases hx : C x y z <;> cases hy : C x z y <;> simp_all
  · have h' : (x = y ∨ x = z ∨ y = z) := by tauto
    rw [hT.2.2.2 x y z h', hT.2.2.2 x z y (by tauto)]

theorem rst_t_out (hT : IsTreeRel C) {x y z : X} (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    C x y z = true ∨ C y x z = true ∨ C z x y = true := (hT.2.1 x y z h).1

theorem rst_t_ex12 (hT : IsTreeRel C) {x y z : X} (h : C x y z = true) : C y x z = false := by
  have hd := rst_t_false hT h
  have := (hT.2.1 x y z hd).2.1
  cases hc : C y x z <;> simp_all

theorem rst_t_ex13 (hT : IsTreeRel C) {x y z : X} (h : C x y z = true) : C z x y = false := by
  have hd := rst_t_false hT h
  have := (hT.2.1 x y z hd).2.2.1
  cases hc : C z x y <;> simp_all

theorem rst_cl_symm (hT : IsTreeRel C) (a b : X) : clusterOf C a b = clusterOf C b a := by
  ext z; simp only [rst_mem_cl, rst_t_symm hT z a b]; tauto

theorem rst_i0 (hT : IsTreeRel C) {z a b w : X} (hz : C z a b = true) (hw : w ∈ clusterOf C a b)
    (hwa : w ≠ a) : C z a w = true := by
  obtain ⟨hza, hzb, hab⟩ := rst_t_false hT hz
  by_cases hwb : w = b
  · subst hwb; exact hz
  rcases rst_mem_cl.1 hw with h | h | h
  · exact absurd h hwa
  · exact absurd h hwb
  have hzw : z ≠ w := by rintro rfl; rw [hz] at h; exact absurd h (by simp)
  have h3 := hT.2.2.1 z b a w ⟨hzb, hza, hzw, Ne.symm hab, Ne.symm hwb, Ne.symm hwa⟩
    (by rw [rst_t_symm hT]; exact hz)
  rw [rst_t_symm hT w b a, h] at h3
  simp only [Bool.false_eq_true, or_false] at h3
  rw [rst_t_symm hT]; exact h3

theorem rst_cl_sub (hT : IsTreeRel C) {a b u v : X} (hab : a ≠ b) (hu : u ∈ clusterOf C a b)
    (hv : v ∈ clusterOf C a b) (huv : u ≠ v) : clusterOf C u v ⊆ clusterOf C a b := by
  intro z hz
  by_contra hn
  rw [rst_mem_cl] at hn
  have hza : z ≠ a := fun h => hn (Or.inl h)
  have hzb : z ≠ b := fun h => hn (Or.inr (Or.inl h))
  have hzab : C z a b = true := by
    cases h : C z a b
    · exact absurd (Or.inr (Or.inr h)) hn
    · rfl
  have hzu : z ≠ u := by rintro rfl; exact hn (rst_mem_cl.1 hu)
  have hzv : z ≠ v := by rintro rfl; exact hn (rst_mem_cl.1 hv)
  have key : C z u v = true := by
    by_cases hua : u = a
    · subst hua
      exact rst_i0 hT hzab hv (Ne.symm huv)
    by_cases hva : v = a
    · subst hva
      rw [rst_t_symm hT]; exact rst_i0 hT hzab hu huv
    have h1 := rst_i0 hT hzab hu hua
    have h2 := rst_i0 hT hzab hv hva
    have h3 := hT.2.2.1 z a u v ⟨hza, hzu, hzv, Ne.symm hua, Ne.symm hva, huv⟩ h1
    have h4 := hT.2.2.1 z a v u ⟨hza, hzv, hzu, Ne.symm hva, Ne.symm hua, Ne.symm huv⟩ h2
    rcases h3 with h3 | h3
    · rw [rst_t_symm hT]; exact h3
    rcases h4 with h4 | h4
    · exact h4
    exfalso
    rw [rst_t_symm hT] at h3 h4
    exact (hT.2.1 u v a ⟨huv, hua, hva⟩).2.1 ⟨h4, h3⟩
  rcases rst_mem_cl.1 hz with h | h | h
  · exact hzu h
  · exact hzv h
  · rw [key] at h; exact absurd h (by simp)

theorem rst_cl_eq_of_out (hT : IsTreeRel C) {x y z : X} (h : C x y z = true) :
    clusterOf C x y = clusterOf C x z := by
  obtain ⟨hxy, hxz, hyz⟩ := rst_t_false hT h
  have hy : y ∈ clusterOf C x z := rst_mem_cl.2 (Or.inr (Or.inr (rst_t_ex12 hT h)))
  have hz : z ∈ clusterOf C x y := rst_mem_cl.2 (Or.inr (Or.inr (rst_t_ex13 hT h)))
  apply subset_antisymm
  · exact rst_cl_sub hT hxz (rst_mem_cl_left x z) hy hxy
  · exact rst_cl_sub hT hxy (rst_mem_cl_left x y) hz hxz

theorem rst_cl_ssub_of_out (hT : IsTreeRel C) {x y z : X} (h : C x y z = true) :
    clusterOf C y z ⊆ clusterOf C x y ∧ clusterOf C y z ≠ clusterOf C x y := by
  obtain ⟨hxy, hxz, hyz⟩ := rst_t_false hT h
  have hz : z ∈ clusterOf C x y := rst_mem_cl.2 (Or.inr (Or.inr (rst_t_ex13 hT h)))
  refine ⟨rst_cl_sub hT hxy (rst_mem_cl_right x y) hz hyz, ?_⟩
  intro he
  have : x ∈ clusterOf C y z := he ▸ rst_mem_cl_left x y
  rcases rst_mem_cl.1 this with h' | h' | h'
  · exact hxy h'
  · exact hxz h'
  · rw [h] at h'; exact absurd h' (by simp)

/-- Same side relation inside a cluster `K`. -/
def rstSS (C : X → X → X → Bool) (K : Finset X) (x y : X) : Prop :=
  x = y ∨ clusterOf C x y ≠ K

instance (C : X → X → X → Bool) (K : Finset X) (x y : X) : Decidable (rstSS C K x y) := by
  unfold rstSS; infer_instance

theorem rst_ss_symm (hT : IsTreeRel C) {K : Finset X} {x y : X} :
    rstSS C K x y ↔ rstSS C K y x := by
  unfold rstSS; rw [rst_cl_symm hT x y]
  constructor <;> rintro (h | h) <;> first | exact Or.inl h.symm | exact Or.inr h

theorem rst_ss_trans (hT : IsTreeRel C) {K : Finset X} (hK : ∃ a b, a ≠ b ∧ K = clusterOf C a b)
    {x y z : X} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    rstSS C K x y → rstSS C K y z → rstSS C K x z := by
  obtain ⟨a, b, hab, rfl⟩ := hK
  intro h1 h2
  by_cases hxy : x = y
  · subst hxy; exact h2
  by_cases hyz : y = z
  · subst hyz; exact h1
  by_cases hxz : x = z
  · exact Or.inl hxz
  have h1 : clusterOf C x y ≠ clusterOf C a b := h1.resolve_left hxy
  have h2 : clusterOf C y z ≠ clusterOf C a b := h2.resolve_left hyz
  right
  intro h3
  rcases rst_t_out hT ⟨hxy, hxz, hyz⟩ with h | h | h
  · exact h1 ((rst_cl_eq_of_out hT h).trans h3)
  · have e1 := rst_cl_ssub_of_out hT h
    have e2 : clusterOf C y x ⊆ clusterOf C a b := rst_cl_sub hT hab hy hx (Ne.symm hxy)
    exact e1.2 (subset_antisymm e1.1 (h3 ▸ e2))
  · have e := rst_cl_eq_of_out hT h
    rw [rst_cl_symm hT z x, h3, rst_cl_symm hT z y] at e
    exact h2 e.symm

theorem rst_ss_two (hT : IsTreeRel C) {K : Finset X} {x y z : X} :
    ¬ rstSS C K x y → ¬ rstSS C K y z → rstSS C K x z := by
  intro h1 h2
  unfold rstSS at h1 h2
  push Not at h1 h2
  obtain ⟨hxy, h1⟩ := h1
  obtain ⟨hyz, h2⟩ := h2
  by_cases hxz : x = z
  · exact Or.inl hxz
  right
  intro h3
  rcases rst_t_out hT ⟨hxy, hxz, hyz⟩ with h | h | h
  · exact (rst_cl_ssub_of_out hT h).2 (h2.trans h1.symm)
  · have e := (rst_cl_ssub_of_out hT h).2
    rw [rst_cl_symm hT y x, h1, h3] at e
    exact e rfl
  · have e := (rst_cl_ssub_of_out hT h).2
    rw [rst_cl_symm hT z x, h1, h3] at e
    exact e rfl

theorem rst_not_ss_self {x y : X} (hxy : x ≠ y) :
    ¬ rstSS C (clusterOf C x y) x y := by
  unfold rstSS; push Not; exact ⟨hxy, rfl⟩

theorem rst_side_eq (hT : IsTreeRel C) {a b : X} (hab : a ≠ b) :
    sideOf C a b = (clusterOf C a b).filter (fun z => rstSS C (clusterOf C a b) z a) := by
  ext z
  rw [rst_mem_side, Finset.mem_filter]
  unfold rstSS
  constructor
  · rintro (rfl | h)
    · exact ⟨rst_mem_cl_left _ _, Or.inl rfl⟩
    · obtain ⟨hbz, hba, hza⟩ := rst_t_false hT h
      refine ⟨rst_mem_cl.2 (Or.inr (Or.inr ?_)), Or.inr ?_⟩
      · rw [rst_t_symm hT]; exact rst_t_ex12 hT h
      · intro he
        have e1 := rst_cl_ssub_of_out hT h
        have e2 := rst_cl_eq_of_out hT h
        rw [e2, rst_cl_symm hT b a] at e1
        exact e1.2 he
  · rintro ⟨hz, h⟩
    by_cases hza : z = a
    · exact Or.inl hza
    right
    have hne : clusterOf C z a ≠ clusterOf C a b := h.resolve_left hza
    have hzb : z ≠ b := by
      rintro rfl; exact hne (rst_cl_symm hT z a)
    have hf : C z a b = false := by
      rcases rst_mem_cl.1 hz with h' | h' | h'
      · exact absurd h' hza
      · exact absurd h' hzb
      · exact h'
    rcases rst_t_out hT ⟨Ne.symm hzb, Ne.symm hab, hza⟩ with h' | h' | h'
    · exact h'
    · rw [rst_t_symm hT, hf] at h'; exact absurd h' (by simp)
    · exfalso; apply hne
      rw [rst_cl_eq_of_out hT h', rst_cl_symm hT a z]

theorem rst_side_compl (hT : IsTreeRel C) {x y : X} (hxy : x ≠ y) :
    clusterOf C x y \ sideOf C x y = sideOf C y x := by
  have hK : ∃ a b, a ≠ b ∧ clusterOf C x y = clusterOf C a b := ⟨x, y, hxy, rfl⟩
  rw [rst_side_eq hT hxy, rst_side_eq hT hxy.symm, rst_cl_symm hT y x]
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_filter]
  constructor
  · rintro ⟨hz, hn⟩
    exact ⟨hz, rst_ss_two hT (fun h => hn ⟨hz, h⟩) (rst_not_ss_self hxy)⟩
  · rintro ⟨hz, h⟩
    refine ⟨hz, fun ⟨_, h'⟩ => rst_not_ss_self (C := C) hxy ?_⟩
    exact rst_ss_trans hT hK (rst_mem_cl_left x y) hz (rst_mem_cl_right x y)
      ((rst_ss_symm hT).1 h') h

theorem rst_child_cases (hT : IsTreeRel C) {x y : X} {c : Finset X} (hxy : x ≠ y)
    (hc : IsChild C (clusterOf C x y) c) : c = sideOf C x y ∨ c = sideOf C y x := by
  obtain ⟨u, v, huv, hK, rfl⟩ := hc
  have hKr : ∃ a b, a ≠ b ∧ clusterOf C x y = clusterOf C a b := ⟨x, y, hxy, rfl⟩
  have hu : u ∈ clusterOf C x y := hK ▸ rst_mem_cl_left u v
  have hx : x ∈ clusterOf C x y := rst_mem_cl_left x y
  have hy : y ∈ clusterOf C x y := rst_mem_cl_right x y
  rw [rst_side_eq hT huv, ← hK, rst_side_eq hT hxy, rst_side_eq hT hxy.symm, rst_cl_symm hT y x]
  by_cases hs : rstSS C (clusterOf C x y) x u
  · left
    apply Finset.filter_congr
    intro z hz
    exact ⟨fun h => rst_ss_trans hT hKr hz hu hx h ((rst_ss_symm hT).1 hs),
      fun h => rst_ss_trans hT hKr hz hx hu h hs⟩
  · right
    have huy : rstSS C (clusterOf C x y) u y :=
      rst_ss_two hT (fun h => hs ((rst_ss_symm hT).1 h)) (rst_not_ss_self hxy)
    apply Finset.filter_congr
    intro z hz
    exact ⟨fun h => rst_ss_trans hT hKr hz hu hy h huy,
      fun h => rst_ss_trans hT hKr hz hy hu h ((rst_ss_symm hT).1 huy)⟩

theorem rst_child_sub (hT : IsTreeRel C) {K c : Finset X} (hc : IsChild C K c) : c ⊆ K := by
  obtain ⟨u, v, huv, rfl, rfl⟩ := hc
  rw [rst_side_eq hT huv]; exact Finset.filter_subset _ _

theorem rst_child_compl (hT : IsTreeRel C) {K c : Finset X} (hc : IsChild C K c) :
    IsChild C K (K \ c) := by
  obtain ⟨u, v, huv, rfl, rfl⟩ := hc
  exact ⟨v, u, huv.symm, rst_cl_symm hT u v, rst_side_compl hT huv⟩

theorem rst_child_unique (hT : IsTreeRel C) {K c c' : Finset X} (hc : IsChild C K c)
    (hc' : IsChild C K c') : c' = c ∨ c' = K \ c := by
  obtain ⟨u, v, huv, rfl, rfl⟩ := hc
  rcases rst_child_cases hT huv hc' with h | h
  · exact Or.inl h
  · right; rw [h, rst_side_compl hT huv]

theorem rst_child_mem_iff (hT : IsTreeRel C) {x y : X} {c : Finset X} (hxy : x ≠ y)
    (hc : IsChild C (clusterOf C x y) c) : x ∈ c ↔ y ∉ c := by
  have hyx : y ∉ sideOf C x y := by
    rw [rst_mem_side]; rintro (h | h)
    · exact hxy h.symm
    · rw [hT.2.2.2 y y x (Or.inl rfl)] at h; exact absurd h (by simp)
  have hxy' : x ∉ sideOf C y x := by
    rw [rst_mem_side]; rintro (h | h)
    · exact hxy h
    · rw [hT.2.2.2 x x y (Or.inl rfl)] at h; exact absurd h (by simp)
  rcases rst_child_cases hT hxy hc with rfl | rfl
  · exact ⟨fun _ => hyx, fun _ => rst_mem_side.2 (Or.inl rfl)⟩
  · exact ⟨fun h => absurd h hxy', fun h => absurd (rst_mem_side.2 (Or.inl rfl)) h⟩

theorem rst_cl_sub_child (hT : IsTreeRel C) {K c : Finset X} (hc : IsChild C K c) {u v : X}
    (hu : u ∈ c) (hv : v ∈ c) (huv : u ≠ v) : clusterOf C u v ⊆ c := by
  obtain ⟨a, b, hab, rfl, rfl⟩ := hc
  have hKr : ∃ a' b', a' ≠ b' ∧ clusterOf C a b = clusterOf C a' b' := ⟨a, b, hab, rfl⟩
  have haK : a ∈ clusterOf C a b := rst_mem_cl_left a b
  rw [rst_side_eq hT hab] at hu hv ⊢
  rw [Finset.mem_filter] at hu hv
  obtain ⟨huK, hua⟩ := hu
  obtain ⟨hvK, hva⟩ := hv
  intro w hw
  have hsub := rst_cl_sub hT hab huK hvK huv
  have hwK : w ∈ clusterOf C a b := hsub hw
  refine Finset.mem_filter.2 ⟨hwK, ?_⟩
  have huv' : rstSS C (clusterOf C a b) u v :=
    rst_ss_trans hT hKr huK haK hvK hua ((rst_ss_symm hT).1 hva)
  have hcl : clusterOf C u v ≠ clusterOf C a b := huv'.resolve_left huv
  have hwu : rstSS C (clusterOf C a b) w u := by
    by_cases hwu : w = u
    · exact Or.inl hwu
    right
    intro h
    have := rst_cl_sub hT huv hw (rst_mem_cl_left u v) hwu
    rw [h] at this
    exact hcl (subset_antisymm hsub this)
  exact rst_ss_trans hT hKr hwK huK haK hwu hua

theorem rst_eq_cl_of_sep (hT : IsTreeRel C) {K c : Finset X} (hc : IsChild C K c) {x y : X}
    (hx : x ∈ c) (hy : y ∈ K) (hyc : y ∉ c) : K = clusterOf C x y := by
  obtain ⟨a, b, hab, rfl, rfl⟩ := hc
  have hKr : ∃ a' b', a' ≠ b' ∧ clusterOf C a b = clusterOf C a' b' := ⟨a, b, hab, rfl⟩
  have haK : a ∈ clusterOf C a b := rst_mem_cl_left a b
  rw [rst_side_eq hT hab, Finset.mem_filter] at hx hyc
  obtain ⟨hxK, hxa⟩ := hx
  have hya : ¬ rstSS C (clusterOf C a b) y a := fun h => hyc ⟨hy, h⟩
  have : ¬ rstSS C (clusterOf C a b) x y :=
    fun h => hya (rst_ss_trans hT hKr hy hxK haK ((rst_ss_symm hT).1 h) hxa)
  unfold rstSS at this; push Not at this
  exact this.2.symm

theorem rst_cl_rep (hT : IsTreeRel C) {a b z : X} (hab : a ≠ b) (hz : z ∈ clusterOf C a b) :
    ∃ p, p ≠ z ∧ clusterOf C a b = clusterOf C z p := by
  by_cases hza : z = a
  · subst hza; exact ⟨b, hab.symm, rfl⟩
  by_cases hzb : z = b
  · subst hzb; exact ⟨a, hab, rst_cl_symm hT a z⟩
  have hf : C z a b = false := by
    rcases rst_mem_cl.1 hz with h' | h' | h'
    · exact absurd h' hza
    · exact absurd h' hzb
    · exact h'
  rcases rst_t_out hT ⟨hab, Ne.symm hza, Ne.symm hzb⟩ with h | h | h
  · exact ⟨a, Ne.symm hza, by rw [rst_cl_eq_of_out hT h, rst_cl_symm hT a z]⟩
  · exact ⟨b, Ne.symm hzb, by rw [rst_cl_symm hT a b, rst_cl_eq_of_out hT h, rst_cl_symm hT b z]⟩
  · rw [hf] at h; exact absurd h (by simp)

theorem rst_laminar (hT : IsTreeRel C) {K1 K2 : Finset X}
    (h1 : ∃ a b, a ≠ b ∧ K1 = clusterOf C a b) (h2 : ∃ a b, a ≠ b ∧ K2 = clusterOf C a b)
    {z : X} (hz1 : z ∈ K1) (hz2 : z ∈ K2) : K1 ⊆ K2 ∨ K2 ⊆ K1 := by
  obtain ⟨a, b, hab, rfl⟩ := h1
  obtain ⟨u, v, huv, rfl⟩ := h2
  obtain ⟨p, hpz, hp⟩ := rst_cl_rep hT hab hz1
  obtain ⟨q, hqz, hq⟩ := rst_cl_rep hT huv hz2
  rw [hp, hq]
  by_cases hpq : p = q
  · subst hpq; exact Or.inl le_rfl
  rcases rst_t_out hT ⟨hpz.symm, hqz.symm, hpq⟩ with h | h | h
  · rw [rst_cl_eq_of_out hT h]; exact Or.inl le_rfl
  · right; have := (rst_cl_ssub_of_out hT h).1; rwa [rst_cl_symm hT p z] at this
  · left; have := (rst_cl_ssub_of_out hT h).1; rwa [rst_cl_symm hT q z] at this

theorem rst_node_in_child (hT : IsTreeRel C) {A J c : Finset X}
    (hA : ∃ u v, u ≠ v ∧ A = clusterOf C u v) (hc : IsChild C J c) (hAJ : A ⊆ J) (hne : A ≠ J) :
    A ⊆ c ∨ A ⊆ J \ c := by
  obtain ⟨u, v, huv, rfl⟩ := hA
  have hu : u ∈ J := hAJ (rst_mem_cl_left u v)
  have hv : v ∈ J := hAJ (rst_mem_cl_right u v)
  by_cases huc : u ∈ c <;> by_cases hvc : v ∈ c
  · exact Or.inl (rst_cl_sub_child hT hc huc hvc huv)
  · exact absurd (rst_eq_cl_of_sep hT hc huc hv hvc).symm hne
  · exact absurd ((rst_eq_cl_of_sep hT hc hvc hu huc).trans (rst_cl_symm hT v u)).symm hne
  · right
    exact rst_cl_sub_child hT (rst_child_compl hT hc) (Finset.mem_sdiff.2 ⟨hu, huc⟩)
      (Finset.mem_sdiff.2 ⟨hv, hvc⟩) huv

theorem rst_node_nonempty (K : Node C) : K.1.Nonempty := by
  obtain ⟨a, b, _, h⟩ := K.2
  exact ⟨a, h ▸ rst_mem_cl_left a b⟩

theorem rst_prec_irrefl (o : Orient C) (K : Node C) : ¬ Precedes C o K K := by
  rintro (h | ⟨hd, -⟩)
  · exact h.ne rfl
  · obtain ⟨z, hz⟩ := rst_node_nonempty K
    exact Finset.disjoint_left.1 hd hz hz

theorem rst_prec_trans (hT : IsTreeRel C) (o : Orient C) {K1 K2 K3 : Node C} :
    Precedes C o K1 K2 → Precedes C o K2 K3 → Precedes C o K1 K3 := by
  obtain ⟨z, hz⟩ := rst_node_nonempty K2
  rintro (h12 | ⟨hd12, J1, h1J, h2J⟩) (h23 | ⟨hd23, J2, h2J', h3J⟩)
  · exact Or.inl (h23.trans h12)
  · -- K2 ⊂ K1, K2 before K3 at J2
    by_cases h31 : K3.1 ⊆ K1.1
    · left
      refine Finset.ssubset_iff_subset_ne.2 ⟨h31, ?_⟩
      intro he
      have : z ∈ K3.1 := he ▸ h12.subset hz
      exact Finset.disjoint_left.1 hd23 hz this
    · right
      have hJ1 : ¬ J2.1 ⊆ K1.1 := fun h => h31 ((h3J.trans Finset.sdiff_subset).trans h)
      have hzJ : z ∈ J2.1 := rst_child_sub hT (o J2).2 (h2J' hz)
      have h1J2 : K1.1 ⊆ J2.1 :=
        (rst_laminar hT K1.2 J2.2 (h12.subset hz) hzJ).resolve_right hJ1
      have hne : K1.1 ≠ J2.1 := fun h => hJ1 (h ▸ le_rfl)
      rcases rst_node_in_child hT K1.2 (o J2).2 h1J2 hne with h | h
      · refine ⟨?_, J2, h, h3J⟩
        exact Finset.disjoint_of_subset_left h
          (Finset.disjoint_of_subset_right h3J Finset.disjoint_sdiff)
      · exfalso
        exact (Finset.mem_sdiff.1 (h (h12.subset hz))).2 (h2J' hz)
  · right
    exact ⟨Finset.disjoint_of_subset_right h23.subset hd12, J1, h1J, h23.subset.trans h2J⟩
  · right
    have hz1 : z ∈ J1.1 := (Finset.mem_sdiff.1 (h2J hz)).1
    have hz2 : z ∈ J2.1 := rst_child_sub hT (o J2).2 (h2J' hz)
    by_cases hJ : J1.1 = J2.1
    · have : J1 = J2 := Subtype.ext hJ
      subst this
      exact absurd (h2J' hz) (Finset.mem_sdiff.1 (h2J hz)).2
    rcases rst_laminar hT J1.2 J2.2 hz1 hz2 with h | h
    · rcases rst_node_in_child hT J1.2 (o J2).2 h hJ with h' | h'
      · refine ⟨?_, J2, ?_, h3J⟩
        · exact Finset.disjoint_of_subset_left ((h1J.trans (rst_child_sub hT (o J1).2)).trans h')
            (Finset.disjoint_of_subset_right h3J Finset.disjoint_sdiff)
        · exact (h1J.trans (rst_child_sub hT (o J1).2)).trans h'
      · exact absurd (h2J' hz) (Finset.mem_sdiff.1 (h' hz1)).2
    · rcases rst_node_in_child hT J2.2 (o J1).2 h (Ne.symm hJ) with h' | h'
      · exact absurd (h' hz2) (Finset.mem_sdiff.1 (h2J hz)).2
      · refine ⟨?_, J1, h1J, ?_⟩
        · exact Finset.disjoint_of_subset_left h1J
            (Finset.disjoint_of_subset_right ((h3J.trans Finset.sdiff_subset).trans h')
              Finset.disjoint_sdiff)
        · exact (h3J.trans Finset.sdiff_subset).trans h'

theorem rst_prec_total (hT : IsTreeRel C) (o : Orient C) {K K' : Node C} (hne : K ≠ K') :
    Precedes C o K K' ∨ Precedes C o K' K := by
  have hne' : K.1 ≠ K'.1 := fun h => hne (Subtype.ext h)
  by_cases hint : ∃ z, z ∈ K.1 ∧ z ∈ K'.1
  · obtain ⟨z, hz, hz'⟩ := hint
    rcases rst_laminar hT K.2 K'.2 hz hz' with h | h
    · exact Or.inr (Or.inl (Finset.ssubset_iff_subset_ne.2 ⟨h, hne'⟩))
    · exact Or.inl (Or.inl (Finset.ssubset_iff_subset_ne.2 ⟨h, Ne.symm hne'⟩))
  · push Not at hint
    have hd : Disjoint K.1 K'.1 := Finset.disjoint_left.2 hint
    obtain ⟨x, hx⟩ := rst_node_nonempty K
    obtain ⟨y, hy⟩ := rst_node_nonempty K'
    have hxy : x ≠ y := by rintro rfl; exact hint x hx hy
    let J : Node C := ⟨clusterOf C x y, x, y, hxy, rfl⟩
    have hxJ : x ∈ J.1 := rst_mem_cl_left x y
    have hyJ : y ∈ J.1 := rst_mem_cl_right x y
    have hKJ : K.1 ⊆ J.1 := (rst_laminar hT K.2 J.2 hx hxJ).resolve_right
      (fun h => hint y (h hyJ) hy)
    have hK'J : K'.1 ⊆ J.1 := (rst_laminar hT K'.2 J.2 hy hyJ).resolve_right
      (fun h => hint x hx (h hxJ))
    have hKJne : K.1 ≠ J.1 := fun h => hint y (h ▸ hyJ) hy
    have hK'Jne : K'.1 ≠ J.1 := fun h => hint x hx (h ▸ hxJ)
    have hmem := rst_child_mem_iff hT hxy (o J).2
    rcases rst_node_in_child hT K.2 (o J).2 hKJ hKJne with h1 | h1 <;>
      rcases rst_node_in_child hT K'.2 (o J).2 hK'J hK'Jne with h2 | h2
    · exact absurd (h2 hy) (hmem.1 (h1 hx))
    · exact Or.inl (Or.inr ⟨hd, J, h1, h2⟩)
    · exact Or.inr (Or.inr ⟨hd.symm, J, h2, h1⟩)
    · exact absurd (hmem.2 (Finset.mem_sdiff.1 (h2 hy)).2) (Finset.mem_sdiff.1 (h1 hx)).2

theorem rst_rank_lt_of_prec (hT : IsTreeRel C) (o : Orient C) {K1 K2 : Node C}
    (h : Precedes C o K1 K2) : rank C o K1 < rank C o K2 := by
  unfold rank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨K1, by simp [h], by simp [rst_prec_irrefl o K1]⟩
  · intro K hK
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK ⊢
    exact rst_prec_trans hT o hK h

theorem rst_prec_of_rank_lt (hT : IsTreeRel C) (o : Orient C) {K1 K2 : Node C}
    (h : rank C o K1 < rank C o K2) : Precedes C o K1 K2 := by
  by_cases he : K1 = K2
  · subst he; exact absurd h (lt_irrefl _)
  rcases rst_prec_total hT o he with h' | h'
  · exact h'
  · exact absurd (rst_rank_lt_of_prec hT o h') (not_lt.2 h.le)

theorem rst_rank_injective (hT : IsTreeRel C) (o : Orient C) :
    Function.Injective (rank C o) := by
  intro K1 K2 h
  by_contra he
  rcases rst_prec_total hT o he with h' | h'
  · exact absurd h (rst_rank_lt_of_prec hT o h').ne
  · exact absurd h.symm (rst_rank_lt_of_prec hT o h').ne

theorem rst_rank_surj (hT : IsTreeRel C) (o : Orient C) {i : ℕ}
    (hi : i < Fintype.card (Node C)) : ∃ K : Node C, rank C o K = i := by
  have hsub : (Finset.univ : Finset (Node C)).image (rank C o) ⊆
      Finset.range (Fintype.card (Node C)) := by
    intro j hj
    obtain ⟨K, -, rfl⟩ := Finset.mem_image.1 hj
    exact Finset.mem_range.2 (rank_lt_card C o K)
  have hcard : (Finset.range (Fintype.card (Node C))).card ≤
      ((Finset.univ : Finset (Node C)).image (rank C o)).card := by
    rw [Finset.card_image_of_injective _ (rst_rank_injective hT o), Finset.card_range,
      Finset.card_univ]
  have := Finset.eq_of_subset_of_card_le hsub hcard
  have hi' : i ∈ (Finset.univ : Finset (Node C)).image (rank C o) := by
    rw [this]; exact Finset.mem_range.2 hi
  obtain ⟨K, -, hK⟩ := Finset.mem_image.1 hi'
  exact ⟨K, hK⟩

end RstTree

section RstEmb
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Preimage of a finset of leaves along an embedding. -/
def rstPre (f : Y ↪ X) (K : Finset X) : Finset Y := Finset.univ.filter (fun y => f y ∈ K)

theorem rst_mem_pre {f : Y ↪ X} {K : Finset X} {y : Y} : y ∈ rstPre f K ↔ f y ∈ K := by
  simp [rstPre]

theorem rst_pre_sdiff (f : Y ↪ X) (A B : Finset X) :
    rstPre f (A \ B) = rstPre f A \ rstPre f B := by
  ext y; simp [rstPre]

theorem rst_cl_comap (P : Pattern X) (f : Y ↪ X) (a b : Y) :
    clusterOf (P.comap f).1 a b = rstPre f (clusterOf P.1 (f a) (f b)) := by
  ext z; rw [rst_mem_pre, rst_mem_cl, rst_mem_cl]; simp [Pattern.comap, f.injective.eq_iff]

theorem rst_side_comap (P : Pattern X) (f : Y ↪ X) (a b : Y) :
    sideOf (P.comap f).1 a b = rstPre f (sideOf P.1 (f a) (f b)) := by
  ext z; rw [rst_mem_pre, rst_mem_side, rst_mem_side]; simp [Pattern.comap, f.injective.eq_iff]

/-- The node of `P` corresponding to a node of the restriction. -/
noncomputable def rstPhi (P : Pattern X) (f : Y ↪ X) (K : Node (P.comap f).1) : Node P.1 :=
  ⟨clusterOf P.1 (f K.2.choose) (f K.2.choose_spec.choose), _, _,
    f.injective.ne K.2.choose_spec.choose_spec.1, rfl⟩

theorem rst_phi_aux (P : Pattern X) (f : Y ↪ X) {a0 b0 a b : Y} (h0 : a0 ≠ b0) (hab : a ≠ b)
    (e : clusterOf (P.comap f).1 a0 b0 = clusterOf (P.comap f).1 a b) :
    clusterOf P.1 (f a0) (f b0) = clusterOf P.1 (f a) (f b) := by
  rw [rst_cl_comap, rst_cl_comap] at e
  have ha : f a ∈ clusterOf P.1 (f a0) (f b0) := by
    rw [← rst_mem_pre, e, rst_mem_pre]; exact rst_mem_cl_left _ _
  have hb : f b ∈ clusterOf P.1 (f a0) (f b0) := by
    rw [← rst_mem_pre, e, rst_mem_pre]; exact rst_mem_cl_right _ _
  have ha0 : f a0 ∈ clusterOf P.1 (f a) (f b) := by
    rw [← rst_mem_pre, ← e, rst_mem_pre]; exact rst_mem_cl_left _ _
  have hb0 : f b0 ∈ clusterOf P.1 (f a) (f b) := by
    rw [← rst_mem_pre, ← e, rst_mem_pre]; exact rst_mem_cl_right _ _
  exact subset_antisymm (rst_cl_sub P.2 (f.injective.ne hab) ha0 hb0 (f.injective.ne h0))
    (rst_cl_sub P.2 (f.injective.ne h0) ha hb (f.injective.ne hab))

theorem rst_phi_spec (P : Pattern X) (f : Y ↪ X) (K : Node (P.comap f).1) {a b : Y} (hab : a ≠ b)
    (hK : K.1 = clusterOf (P.comap f).1 a b) :
    (rstPhi P f K).1 = clusterOf P.1 (f a) (f b) :=
  rst_phi_aux P f K.2.choose_spec.choose_spec.1 hab (K.2.choose_spec.choose_spec.2.symm.trans hK)

theorem rst_pre_phi (P : Pattern X) (f : Y ↪ X) (K : Node (P.comap f).1) :
    rstPre f (rstPhi P f K).1 = K.1 := by
  obtain ⟨a, b, hab, hK⟩ := K.2
  rw [rst_phi_spec P f K hab hK, ← rst_cl_comap, hK]

theorem rst_mem_phi (P : Pattern X) (f : Y ↪ X) (K : Node (P.comap f).1) (y : Y) :
    y ∈ K.1 ↔ f y ∈ (rstPhi P f K).1 := by
  rw [← rst_mem_pre, rst_pre_phi]

theorem rst_phi_sub_iff (P : Pattern X) (f : Y ↪ X) (K K' : Node (P.comap f).1) :
    K.1 ⊆ K'.1 ↔ (rstPhi P f K).1 ⊆ (rstPhi P f K').1 := by
  constructor
  · intro h
    obtain ⟨a, b, hab, hK⟩ := K.2
    rw [rst_phi_spec P f K hab hK]
    obtain ⟨u, v, huv, hK'⟩ := (rstPhi P f K').2
    rw [hK']
    apply rst_cl_sub P.2 huv
    · rw [← hK', ← rst_mem_phi]; exact h (hK ▸ rst_mem_cl_left a b)
    · rw [← hK', ← rst_mem_phi]; exact h (hK ▸ rst_mem_cl_right a b)
    · exact f.injective.ne hab
  · intro h y hy
    rw [rst_mem_phi P f] at hy ⊢
    exact h hy

theorem rst_phi_inj (P : Pattern X) (f : Y ↪ X) : Function.Injective (rstPhi P f) := by
  intro K K' h
  apply Subtype.ext
  rw [← rst_pre_phi P f K, ← rst_pre_phi P f K', h]

theorem rst_phi_sub_child (P : Pattern X) (f : Y ↪ X) (K : Node (P.comap f).1) {J c : Finset X}
    (hc : IsChild P.1 J c) (h : K.1 ⊆ rstPre f c) : (rstPhi P f K).1 ⊆ c := by
  obtain ⟨a, b, hab, hK⟩ := K.2
  rw [rst_phi_spec P f K hab hK]
  exact rst_cl_sub_child P.2 hc (rst_mem_pre.1 (h (hK ▸ rst_mem_cl_left a b)))
    (rst_mem_pre.1 (h (hK ▸ rst_mem_cl_right a b))) (f.injective.ne hab)

theorem rst_phi_disj (P : Pattern X) (f : Y ↪ X) {K K' : Node (P.comap f).1}
    (hd : Disjoint K'.1 K.1) : Disjoint (rstPhi P f K').1 (rstPhi P f K).1 := by
  rw [Finset.disjoint_left]
  intro z hz' hz
  rcases rst_laminar P.2 (rstPhi P f K').2 (rstPhi P f K).2 hz' hz with h | h
  · rw [← rst_phi_sub_iff] at h
    obtain ⟨y, hy⟩ := rst_node_nonempty K'
    exact Finset.disjoint_left.1 hd hy (h hy)
  · rw [← rst_phi_sub_iff] at h
    obtain ⟨y, hy⟩ := rst_node_nonempty K
    exact Finset.disjoint_left.1 hd (h hy) hy

theorem rst_phi_ssub (P : Pattern X) (f : Y ↪ X) {K K' : Node (P.comap f).1}
    (h : K.1 ⊂ K'.1) : (rstPhi P f K).1 ⊂ (rstPhi P f K').1 := by
  rw [Finset.ssubset_def, ← rst_phi_sub_iff, ← rst_phi_sub_iff]
  exact Finset.ssubset_def.1 h

theorem rst_res_child (P : Pattern X) (f : Y ↪ X) (o : Orient P.1) (K : Node (P.comap f).1) :
    IsChild (P.comap f).1 K.1 (rstPre f (o (rstPhi P f K)).1) := by
  obtain ⟨a, b, hab, hK⟩ := K.2
  have hc : IsChild P.1 (rstPhi P f K).1 (o (rstPhi P f K)).1 := (o _).2
  generalize (o (rstPhi P f K)).1 = c at hc ⊢
  rw [rst_phi_spec P f K hab hK] at hc
  rcases rst_child_cases P.2 (f.injective.ne hab) hc with h | h
  · exact ⟨a, b, hab, hK, by rw [h, rst_side_comap]⟩
  · exact ⟨b, a, hab.symm, hK.trans (rst_cl_symm (P.comap f).2 a b), by rw [h, rst_side_comap]⟩

/-- Restriction of an orientation. -/
noncomputable def rstRes (P : Pattern X) (f : Y ↪ X) (o : Orient P.1) :
    Orient (P.comap f).1 := fun K =>
  ⟨rstPre f (o (rstPhi P f K)).1, rst_res_child P f o K⟩

theorem rst_prec_map (P : Pattern X) (f : Y ↪ X) (o : Orient P.1) {K' K : Node (P.comap f).1}
    (h : Precedes (P.comap f).1 (rstRes P f o) K' K) :
    Precedes P.1 o (rstPhi P f K') (rstPhi P f K) := by
  rcases h with h | ⟨hd, J, h1, h2⟩
  · exact Or.inl (rst_phi_ssub P f h)
  · refine Or.inr ⟨rst_phi_disj P f hd, rstPhi P f J, ?_, ?_⟩
    · exact rst_phi_sub_child P f K' (o _).2 h1
    · apply rst_phi_sub_child P f K (rst_child_compl P.2 (o (rstPhi P f J)).2)
      rw [rst_pre_sdiff, rst_pre_phi]
      exact h2

end RstEmb

theorem rst_map_uniform {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    [DecidableEq β] (g : α → β)
    (h : ∀ b b', (Finset.univ.filter (fun a => g a = b)).card ≤
      (Finset.univ.filter (fun a => g a = b')).card) :
    (PMF.uniformOfFintype α).map g = PMF.uniformOfFintype β := by
  obtain ⟨b0⟩ := (inferInstance : Nonempty β)
  have hconst : ∀ b, (Finset.univ.filter (fun a => g a = b)).card =
      (Finset.univ.filter (fun a => g a = b0)).card := fun b => le_antisymm (h b b0) (h b0 b)
  set n := (Finset.univ.filter (fun a => g a = b0)).card with hn
  have hsum : Fintype.card α = Fintype.card β * n := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ)
      (by simp)]
    simp [hconst]
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  have hn0 : n ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hsum; omega
  have hb0 : Fintype.card β ≠ 0 := Fintype.card_ne_zero
  ext b
  rw [PMF.map_apply]
  simp only [PMF.uniformOfFintype_apply]
  rw [tsum_fintype, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]
  have hc : (Finset.univ.filter (fun a => b = g a)).card = n := by
    rw [← hconst b]; congr 1; ext a; simp [eq_comm]
  rw [hc, hsum, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast hb0)) (Or.inl (ENNReal.natCast_ne_top _))]
  rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hn0)
    (ENNReal.natCast_ne_top _), mul_one]

section RstUnif
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Flip the orientation at the nodes in `Sf`. -/
def rstFlip (P : Pattern X) (Sf : Finset (Node P.1)) (o : Orient P.1) : Orient P.1 := fun K =>
  if K ∈ Sf then ⟨K.1 \ (o K).1, rst_child_compl P.2 (o K).2⟩ else o K

theorem rst_flip_flip (P : Pattern X) (Sf : Finset (Node P.1)) (o : Orient P.1) :
    rstFlip P Sf (rstFlip P Sf o) = o := by
  funext K
  by_cases hK : K ∈ Sf
  · apply Subtype.ext
    simp only [rstFlip, hK, if_true]
    exact Finset.sdiff_sdiff_eq_self (rst_child_sub P.2 (o K).2)
  · simp only [rstFlip, hK, if_false]

theorem rst_res_flip (P : Pattern X) (f : Y ↪ X) (Sf : Finset (Node P.1)) (o : Orient P.1)
    (K : Node (P.comap f).1) :
    (rstRes P f (rstFlip P Sf o) K).1 =
      if rstPhi P f K ∈ Sf then K.1 \ (rstRes P f o K).1 else (rstRes P f o K).1 := by
  by_cases hK : rstPhi P f K ∈ Sf
  · simp only [rstRes, rstFlip, hK, if_true]
    rw [rst_pre_sdiff, rst_pre_phi]
  · simp only [rstRes, rstFlip, hK, if_false]

theorem rst_res_uniform (P : Pattern X) (f : Y ↪ X) :
    (PMF.uniformOfFintype (Orient P.1)).map (rstRes P f) =
      PMF.uniformOfFintype (Orient (P.comap f).1) := by
  classical
  apply rst_map_uniform
  intro o1 o2
  let Sf : Finset (Node P.1) :=
    Finset.univ.filter (fun K => ∃ KD, rstPhi P f KD = K ∧ o1 KD ≠ o2 KD)
  have hS : ∀ KD, rstPhi P f KD ∈ Sf ↔ o1 KD ≠ o2 KD := by
    intro KD
    simp only [Sf, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨KD', h1, h2⟩
      rw [← rst_phi_inj P f h1]; exact h2
    · intro h; exact ⟨KD, rfl, h⟩
  apply Finset.card_le_card_of_injOn (rstFlip P Sf)
  · intro o ho
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ho ⊢
    funext KD
    apply Subtype.ext
    rw [rst_res_flip, ho]
    by_cases h : o1 KD = o2 KD
    · rw [if_neg (fun h' => (hS KD).1 h' h), h]
    · rw [if_pos ((hS KD).2 h)]
      rcases rst_child_unique (P.comap f).2 (o1 KD).2 (o2 KD).2 with h' | h'
      · exact absurd (Subtype.ext h'.symm) h
      · exact h'.symm
  · intro o _ o' _ h
    have := congrArg (rstFlip P Sf) h
    rwa [rst_flip_flip, rst_flip_flip] at this

end RstUnif

/-- Restriction of orientations to an induced subtree: uniform maps to uniform, and the
restricted copy has the same first-difference profile as a diagonal copy of the subtree whose
depth assignment is a subsequence of the original one. -/
theorem restrict_main {N : ℕ} (S A : Finset ℕ) (hA : A ⊆ S) (P : Pattern ↥S) :
    ∃ res : Orient P.1 → Orient (P.comap (inclEmb hA)).1,
      (PMF.uniformOfFintype (Orient P.1)).map res =
        PMF.uniformOfFintype (Orient (P.comap (inclEmb hA)).1) ∧
      ∀ (o : Orient P.1) (dep : ℕ → Fin N),
        (∀ i j, i < j → j < Fintype.card (Node P.1) → dep i < dep j) →
        ∃ ψ : ℕ → ℕ,
          (∀ i j, i < j → j < Fintype.card (Node (P.comap (inclEmb hA)).1) → ψ i < ψ j) ∧
          (∀ i < Fintype.card (Node (P.comap (inclEmb hA)).1), ψ i < Fintype.card (Node P.1)) ∧
          ∀ a b : ↥A, fd (copy P.1 o dep (inclEmb hA a)) (copy P.1 o dep (inclEmb hA b)) =
            fd (copy (P.comap (inclEmb hA)).1 (res o) (dep ∘ ψ) a)
               (copy (P.comap (inclEmb hA)).1 (res o) (dep ∘ ψ) b) := by
  classical
  set f := inclEmb hA with hf
  refine ⟨rstRes P f, rst_res_uniform P f, ?_⟩
  intro o dep hdep
  have hD : IsTreeRel (P.comap f).1 := (P.comap f).2
  let ψ : ℕ → ℕ := fun i =>
    if h : ∃ K : Node (P.comap f).1, rank (P.comap f).1 (rstRes P f o) K = i then
      rank P.1 o (rstPhi P f h.choose) else i
  have hψ : ∀ K : Node (P.comap f).1,
      ψ (rank (P.comap f).1 (rstRes P f o) K) = rank P.1 o (rstPhi P f K) := by
    intro K
    have h : ∃ K' : Node (P.comap f).1,
        rank (P.comap f).1 (rstRes P f o) K' = rank (P.comap f).1 (rstRes P f o) K := ⟨K, rfl⟩
    simp only [ψ, dif_pos h]
    rw [rst_rank_injective hD (rstRes P f o) h.choose_spec]
  have hmono : ∀ i j, i < j → j < Fintype.card (Node (P.comap f).1) → ψ i < ψ j := by
    intro i j hij hj
    obtain ⟨Ki, hKi⟩ := rst_rank_surj hD (rstRes P f o) (hij.trans hj)
    obtain ⟨Kj, hKj⟩ := rst_rank_surj hD (rstRes P f o) hj
    rw [← hKi, ← hKj, hψ, hψ]
    apply rst_rank_lt_of_prec P.2
    apply rst_prec_map
    apply rst_prec_of_rank_lt hD
    rw [hKi, hKj]; exact hij
  have hbound : ∀ i < Fintype.card (Node (P.comap f).1), ψ i < Fintype.card (Node P.1) := by
    intro i hi
    obtain ⟨Ki, hKi⟩ := rst_rank_surj hD (rstRes P f o) hi
    rw [← hKi, hψ]
    exact rank_lt_card _ _ _
  refine ⟨ψ, hmono, hbound, ?_⟩
  intro a b
  by_cases hab : a = b
  · subst hab
    rw [(fd_eq_top_iff _ _).2 rfl, (fd_eq_top_iff _ _).2 rfl]
  have hdep' : ∀ i j, i < j → j < Fintype.card (Node (P.comap f).1) →
      (dep ∘ ψ) i < (dep ∘ ψ) j := fun i j hij hj =>
    hdep _ _ (hmono i j hij hj) (hbound j hj)
  rw [copy_fd P o dep hdep (f a) (f b) (f.injective.ne hab),
    copy_fd (P.comap f) (rstRes P f o) (dep ∘ ψ) hdep' a b hab]
  simp only [Function.comp_apply]
  rw [hψ]
  have hK : rstPhi P f ⟨clusterOf (P.comap f).1 a b, a, b, hab, rfl⟩ =
      ⟨clusterOf P.1 (f a) (f b), f a, f b, f.injective.ne hab, rfl⟩ :=
    Subtype.ext (rst_phi_spec P f _ hab rfl)
  rw [hK]

end PhyloCSP.PI


-- ===== module Relabel =====
set_option autoImplicit false
open scoped ENNReal
namespace PhyloCSP.PI

section RR
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem rr_clusterOf (T : Pattern X) (σ : X ≃ Y) (a b : X) :
    clusterOf (T.relabel σ).1 (σ a) (σ b) = (clusterOf T.1 a b).map σ.toEmbedding := by
  ext z
  simp only [clusterOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
    Pattern.relabel, Pattern.comap, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  constructor
  · rintro (h | h | h)
    · left; rw [h]; simp
    · right; left; rw [h]; simp
    · right; right; exact h
  · rintro (h | h | h)
    · left; rw [← h]; simp
    · right; left; rw [← h]; simp
    · right; right; exact h

theorem rr_sideOf (T : Pattern X) (σ : X ≃ Y) (a b : X) :
    sideOf (T.relabel σ).1 (σ a) (σ b) = (sideOf T.1 a b).map σ.toEmbedding := by
  ext z
  simp only [sideOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
    Pattern.relabel, Pattern.comap, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  constructor
  · rintro (h | h)
    · left; rw [h]; simp
    · right; exact h
  · rintro (h | h)
    · left; rw [← h]; simp
    · right; exact h

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem rr_map_inj (σ : X ≃ Y) {s t : Finset X} :
    s.map σ.toEmbedding = t.map σ.toEmbedding ↔ s = t := Finset.map_inj

theorem rr_isNode (T : Pattern X) (σ : X ≃ Y) (K : Finset X) :
    (∃ a b, a ≠ b ∧ K = clusterOf T.1 a b) ↔
      (∃ a b, a ≠ b ∧ K.map σ.toEmbedding = clusterOf (T.relabel σ).1 a b) := by
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨σ a, σ b, σ.injective.ne hab, (rr_clusterOf T σ a b).symm⟩
  · rintro ⟨a, b, hab, h⟩
    refine ⟨σ.symm a, σ.symm b, σ.symm.injective.ne hab, ?_⟩
    rw [← rr_map_inj σ, h, ← rr_clusterOf T σ]
    simp

theorem rr_isChild (T : Pattern X) (σ : X ≃ Y) (K c : Finset X) :
    IsChild T.1 K c ↔ IsChild (T.relabel σ).1 (K.map σ.toEmbedding) (c.map σ.toEmbedding) := by
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩
    exact ⟨σ a, σ b, σ.injective.ne hab, (rr_clusterOf T σ a b).symm,
      (rr_sideOf T σ a b).symm⟩
  · rintro ⟨a, b, hab, h1, h2⟩
    refine ⟨σ.symm a, σ.symm b, σ.symm.injective.ne hab, ?_, ?_⟩
    · rw [← rr_map_inj σ, h1, ← rr_clusterOf T σ]; simp
    · rw [← rr_map_inj σ, h2, ← rr_sideOf T σ]; simp

/-- Nodes correspond under relabeling. -/
def rrNodeEquiv (T : Pattern X) (σ : X ≃ Y) : Node T.1 ≃ Node (T.relabel σ).1 :=
  Equiv.subtypeEquiv (Equiv.finsetCongr σ) (fun K => by
    rw [Equiv.finsetCongr_apply]; exact rr_isNode T σ K)

@[simp] theorem rrNodeEquiv_val (T : Pattern X) (σ : X ≃ Y) (K : Node T.1) :
    (rrNodeEquiv T σ K).1 = K.1.map σ.toEmbedding := rfl

/-- Orientations correspond under relabeling. -/
def rrOrientEquiv (T : Pattern X) (σ : X ≃ Y) : Orient T.1 ≃ Orient (T.relabel σ).1 :=
  Equiv.piCongr (rrNodeEquiv T σ) (fun K => Equiv.subtypeEquiv (Equiv.finsetCongr σ)
    (fun c => by rw [Equiv.finsetCongr_apply]; exact rr_isChild T σ K.1 c))

theorem rrOrientEquiv_apply (T : Pattern X) (σ : X ≃ Y) (o : Orient T.1) (K : Node T.1) :
    (rrOrientEquiv T σ o (rrNodeEquiv T σ K)).1 = (o K).1.map σ.toEmbedding := by
  unfold rrOrientEquiv
  rw [Equiv.piCongr_apply_apply]
  rfl

theorem rr_precedes (T : Pattern X) (σ : X ≃ Y) (o : Orient T.1) (K' K : Node T.1) :
    Precedes (T.relabel σ).1 (rrOrientEquiv T σ o) (rrNodeEquiv T σ K') (rrNodeEquiv T σ K) ↔
      Precedes T.1 o K' K := by
  unfold Precedes
  rw [rrNodeEquiv_val, rrNodeEquiv_val, Finset.map_ssubset_map, Finset.disjoint_map]
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  refine (Equiv.exists_congr (rrNodeEquiv T σ) (fun J => ?_)).symm
  rw [rrOrientEquiv_apply, rrNodeEquiv_val, ← Finset.map_sdiff, Finset.map_subset_map,
    Finset.map_subset_map]

theorem rr_card_filter {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (p : β → Prop)
    [DecidablePred p] (q : α → Prop) [DecidablePred q] (h : ∀ a, p (e a) ↔ q a) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv (fun a => (h a).symm)).symm

theorem rr_rank (T : Pattern X) (σ : X ≃ Y) (o : Orient T.1) (K : Node T.1) :
    rank (T.relabel σ).1 (rrOrientEquiv T σ o) (rrNodeEquiv T σ K) = rank T.1 o K := by
  unfold rank
  exact rr_card_filter (rrNodeEquiv T σ) _ _ (fun K' => rr_precedes T σ o K' K)

theorem rr_copy (T : Pattern X) (σ : X ≃ Y) (o : Orient T.1) {N : ℕ} (dep : ℕ → Fin N)
    (a : X) : copy (T.relabel σ).1 (rrOrientEquiv T σ o) dep (σ a) = copy T.1 o dep a := by
  ext i
  simp only [copy, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine (Equiv.exists_congr (rrNodeEquiv T σ) (fun K => ?_)).symm
  rw [rr_rank, rrOrientEquiv_apply, rrNodeEquiv_val, Finset.mem_map_equiv, Finset.mem_map_equiv]
  simp

theorem rr_card_node (T : Pattern X) (σ : X ≃ Y) :
    Fintype.card (Node (T.relabel σ).1) = Fintype.card (Node T.1) :=
  Fintype.card_congr (rrNodeEquiv T σ).symm

end RR

theorem card_node_relabel {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (T : Pattern X) (σ : X ≃ Y) :
    Fintype.card (Node (T.relabel σ).1) = Fintype.card (Node T.1) := rr_card_node T σ

theorem rr_pullback {X Y W : Type} (Q : Pattern W) (f : X → W) (T : Pattern X) (σ : X ≃ Y) :
    pullback Q (fun y => f (σ.symm y)) (T.relabel σ) = (pullback Q f T).relabel σ := by
  classical
  unfold pullback
  by_cases h : IsTreeRel (fun a b c => Q.1 (f a) (f b) (f c))
  · have h' : IsTreeRel (fun a b c => Q.1 (f (σ.symm a)) (f (σ.symm b)) (f (σ.symm c))) :=
      h.comap σ.symm.toEmbedding
    rw [dif_pos h, dif_pos h']
    rfl
  · have h' : ¬ IsTreeRel (fun a b c => Q.1 (f (σ.symm a)) (f (σ.symm b)) (f (σ.symm c))) := by
      intro h''
      apply h
      have := h''.comap σ.toEmbedding
      simpa using this
    rw [dif_neg h, dif_neg h']

theorem rr_copyLaw (F : TreeTransformation) {N : ℕ} (S S' : Finset ℕ)
    (σ : ↥S ≃ ↥S') (T : Pattern ↥S) (o : Orient T.1) (dep : ℕ → Fin N) :
    copyLaw F S' (T.relabel σ) (rrOrientEquiv T σ o) dep =
      (copyLaw F S T o dep).map (Pattern.relabel σ) := by
  unfold copyLaw
  rw [PMF.map_comp]
  congr 1
  funext Q
  simp only [Function.comp_apply]
  rw [← rr_pullback]
  congr 2
  funext y
  rw [← rr_copy T σ o dep (σ.symm y), Equiv.apply_symm_apply]

theorem copyLaw_relabel_exists (F : TreeTransformation) {N : ℕ} (S S' : Finset ℕ)
    (σ : ↥S ≃ ↥S') (T : Pattern ↥S) (o : Orient T.1) :
    ∃ o' : Orient (T.relabel σ).1, ∀ dep : ℕ → Fin N,
      copyLaw F S' (T.relabel σ) o' dep = (copyLaw F S T o dep).map (Pattern.relabel σ) :=
  ⟨rrOrientEquiv T σ o, fun dep => rr_copyLaw F S S' σ T o dep⟩

theorem rr_uniform_map {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (E : α ≃ β) : (PMF.uniformOfFintype α).map E = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply, tsum_eq_single (E.symm b)]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_congr E]
  · intro a ha
    rw [if_neg]
    intro hb; apply ha; rw [hb]; simp

theorem famAt_equivariant (F : TreeTransformation) (n : ℕ) {N : ℕ} (dep : ℕ → Fin N)
    (S S' : Finset ℕ) (σ : ↥S ≃ ↥S') (T : Pattern ↥S) :
    famAt F n dep S' (T.relabel σ) = (famAt F n dep S T).map (Pattern.relabel σ) := by
  classical
  have hc : S'.card = S.card := by
    rw [← Fintype.card_coe S', ← Fintype.card_coe S]; exact (Fintype.card_congr σ).symm
  unfold famAt
  by_cases h : S.card ≤ n
  · rw [if_pos (hc ▸ h), if_pos h, PMF.map_bind]
    simp_rw [← rr_copyLaw F S S' σ T _ dep]
    rw [← rr_uniform_map (rrOrientEquiv T σ), PMF.bind_map]
    rfl
  · rw [if_neg (hc ▸ h), if_neg h]
    exact F.equivariant S S' σ T


end PhyloCSP.PI

-- ===== module Ramsey =====
set_option autoImplicit false
namespace PhyloCSP.PI

/-- The first `k` elements of a finite set of a linear order. -/
def rrFirst {α : Type} [LinearOrder α] (k : ℕ) (Y : Finset α) : Finset α :=
  Y.filter (fun x => (Y.filter (· < x)).card < k)

theorem rrFirst_map {m N : ℕ} (e : Fin m ↪o Fin N) (k : ℕ) (I : Finset (Fin m)) :
    rrFirst k (I.map e.toEmbedding) = (rrFirst k I).map e.toEmbedding := by
  unfold rrFirst
  rw [Finset.filter_map]
  congr 1
  apply Finset.filter_congr
  intro i _
  simp only [Function.comp_apply]
  rw [Finset.filter_map, Finset.card_map]
  have : I.filter ((· < e.toEmbedding i) ∘ e.toEmbedding) = I.filter (· < i) := by
    apply Finset.filter_congr
    intro j _
    simp
  rw [this]

theorem rrFirst_union {m : ℕ} (M k : ℕ) (I : Finset (Fin m)) (hI : ∀ i ∈ I, i.1 < M)
    (hk : I.card = k) :
    rrFirst k (I ∪ Finset.univ.filter (fun i : Fin m => M + k ≤ i.1)) = I := by
  unfold rrFirst
  ext x
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hx | hx, hc⟩
    · exact hx
    · exfalso
      have hsub : I ⊆ (I ∪ Finset.univ.filter (fun i : Fin m => M + k ≤ i.1)).filter
          (· < x) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        refine ⟨Or.inl hj, ?_⟩
        have := hI j hj
        rw [Fin.lt_def]; omega
      have := Finset.card_le_card hsub
      omega
  · intro hx
    refine ⟨Or.inl hx, ?_⟩
    have hsub : (I ∪ Finset.univ.filter (fun i : Fin m => M + k ≤ i.1)).filter (· < x) ⊆
        I.erase x := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hj
      rcases hj with ⟨hj | hj, hlt⟩
      · exact Finset.mem_erase.2 ⟨ne_of_lt hlt, hj⟩
      · exfalso
        have := hI x hx
        rw [Fin.lt_def] at hlt; omega
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx] at h1
    have : 0 < I.card := Finset.card_pos.2 ⟨x, hx⟩
    omega

theorem rrCard_union {m : ℕ} (M k : ℕ) (hm : m = 2 * M) (hkM : k ≤ M) (I : Finset (Fin m))
    (hI : ∀ i ∈ I, i.1 < M) (hk : I.card = k) :
    (I ∪ Finset.univ.filter (fun i : Fin m => M + k ≤ i.1)).card = M := by
  rw [Finset.card_union_of_disjoint]
  · have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun i : Fin m => i.1 < M + k)
    have h3 : (Finset.univ.filter (fun i : Fin m => i.1 < M + k)).card = min m (M + k) :=
      Fin.card_filter_val_lt
    have h4 : (Finset.univ.filter (fun i : Fin m => ¬ i.1 < M + k)) =
        Finset.univ.filter (fun i : Fin m => M + k ≤ i.1) := by
      apply Finset.filter_congr; intro i _; omega
    rw [h4, h3, Finset.card_univ, Fintype.card_fin] at h2
    rw [hk]
    have : min m (M + k) = M + k := by omega
    omega
  · rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
    have := hI i hi
    omega

/-- Iterated Ramsey: a long increasing sequence of depths on which every coloring is
homogeneous on all sets of each size `k ≤ M` contained in its first `M` terms. -/
theorem ramsey_dep (κ : Type) [Fintype κ] [Nonempty κ] (M : ℕ) (hM : 0 < M) :
    ∃ N : ℕ, 0 < N ∧ ∀ col : ℕ → Finset (Fin N) → κ, ∃ dep : ℕ → Fin N,
      (∀ i j, i < j → j < 2 * M → dep i < dep j) ∧
      ∀ k ≤ M, ∀ K : Finset (Fin N), K.card = k → K ⊆ (Finset.range M).image dep →
        col k K = col k ((Finset.range k).image dep) := by
  classical
  set r := Fintype.card (Fin (M + 1) → κ) with hr
  have hr0 : 0 < r := Fintype.card_pos
  have hR := AppliedComb.Ramsey.hypergraph_ramsey r M hr0 hM (fun _ => 2 * M) (fun _ => by omega)
  set N := AppliedComb.Ramsey.hypergraphRamseyNumber M r (fun _ => 2 * M)
  obtain ⟨hN0, hNB⟩ := hR.1
  refine ⟨N, hN0, ?_⟩
  intro col
  let E := Fintype.equivFin (Fin (M + 1) → κ)
  obtain ⟨α, H, hH, hHom⟩ := hNB N le_rfl
    (fun Y => E (fun k : Fin (M + 1) => col k.1 (rrFirst k.1 Y.1)))
  have hH' : H.card = 2 * M := hH
  let e := H.orderEmbOfFin hH'
  let dep : ℕ → Fin N := fun i => if h : i < 2 * M then e ⟨i, h⟩ else e ⟨0, by omega⟩
  have hdep : ∀ i (h : i < 2 * M), dep i = e ⟨i, h⟩ := fun i h => by simp [dep, h]
  refine ⟨dep, ?_, ?_⟩
  · intro i j hij hj
    rw [hdep i (by omega), hdep j hj]
    exact e.lt_iff_lt.2 (by rw [Fin.lt_def]; exact hij)
  · intro k hkM K hK hKsub
    set L := Finset.univ.filter (fun i : Fin (2 * M) => M + k ≤ i.1)
    -- a set of the form `(I ∪ L).map e` with `I ⊆ [0, M)`, `|I| = k` has the colour `α`
    have key : ∀ I : Finset (Fin (2 * M)), (∀ i ∈ I, i.1 < M) → I.card = k →
        col k (I.map e.toEmbedding) = (E.symm α) ⟨k, by omega⟩ := by
      intro I hI hIk
      have hc : ((I ∪ L).map e.toEmbedding).card = M := by
        rw [Finset.card_map]; exact rrCard_union M k rfl hkM I hI hIk
      have hs : (I ∪ L).map e.toEmbedding ⊆ H := by
        intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
        exact Finset.orderEmbOfFin_mem H hH' i
      have := hHom _ hc hs
      have h2 := congrArg E.symm this
      simp only [Equiv.symm_apply_apply] at h2
      have h3 := congrFun h2 ⟨k, by omega⟩
      simp only at h3
      rw [rrFirst_map, rrFirst_union M k I hI hIk] at h3
      exact h3
    let I0 := Finset.univ.filter (fun i : Fin (2 * M) => i.1 < M ∧ e i ∈ K)
    have hK0 : K = I0.map e.toEmbedding := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, I0]
      constructor
      · intro hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (hKsub hx)
        have hj' := Finset.mem_range.1 hj
        refine ⟨⟨j, by omega⟩, ⟨hj', ?_⟩, ?_⟩
        · rw [← hdep j (by omega)]; exact hx
        · simp [hdep j (by omega)]
      · rintro ⟨i, ⟨-, hi⟩, rfl⟩; exact hi
    let I1 := Finset.univ.filter (fun i : Fin (2 * M) => i.1 < k)
    have hK1 : (Finset.range k).image dep = I1.map e.toEmbedding := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, I1,
        Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, by omega⟩, hj, by simp [hdep j (by omega)]⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i.1, hi, by simp [hdep i.1 i.2]⟩
    have hI0c : I0.card = k := by
      rw [hK0, Finset.card_map] at hK; exact hK
    have hI1c : I1.card = k := by
      have : I1.card = min (2 * M) k := Fin.card_filter_val_lt
      omega
    rw [hK0, hK1, key I0 (fun i hi => (Finset.mem_filter.1 hi).2.1) hI0c,
      key I1 (fun i hi => by have := (Finset.mem_filter.1 hi).2; omega) hI1c]

theorem depOf_image {N : ℕ} (hN : 0 < N) (δ : ℕ → Fin N) (c : ℕ)
    (hδ : ∀ i j, i < j → j < c → δ i < δ j) :
    ∀ i < c, depOf hN ((Finset.range c).image δ) i = δ i := by
  intro i hi
  have hcard : ((Finset.range c).image δ).card = c := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range c
    · intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact absurd hab (ne_of_lt (hδ a b h hb))
      · exact absurd hab (ne_of_gt (hδ b a h ha))
  have hi' : i < ((Finset.range c).image δ).card := by omega
  unfold depOf
  rw [dif_pos hi']
  have hu := Finset.orderEmbOfFin_unique (s := (Finset.range c).image δ) rfl
    (f := fun x : Fin ((Finset.range c).image δ).card => δ x.1)
    (fun x => Finset.mem_image.2 ⟨x.1, Finset.mem_range.2 (by omega), rfl⟩)
    (fun x y hxy => hδ x.1 y.1 hxy (by omega))
  exact (congrFun hu ⟨i, hi'⟩).symm

end PhyloCSP.PI


-- ===== module Lim =====
set_option autoImplicit false
open Filter Topology
open scoped ENNReal
namespace PhyloCSP.PI

/-- Limit along a fixed free ultrafilter on `ℕ` (exists by compactness of `ℝ≥0∞`). -/
noncomputable def ulim (f : ℕ → ℝ≥0∞) : ℝ≥0∞ := ((hyperfilter ℕ).map f).lim

theorem tendsto_ulim (f : ℕ → ℝ≥0∞) : Tendsto f (hyperfilter ℕ) (𝓝 (ulim f)) :=
  Ultrafilter.le_nhds_lim ((hyperfilter ℕ).map f)

theorem hyper_le_atTop : (hyperfilter ℕ : Filter ℕ) ≤ atTop := by
  rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite

theorem ulim_eq_of_tendsto (f : ℕ → ℝ≥0∞) (l : ℝ≥0∞) (h : Tendsto f (hyperfilter ℕ) (𝓝 l)) :
    ulim f = l := tendsto_nhds_unique (tendsto_ulim f) h

theorem ulim_sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞) :
    ulim (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, ulim (f i) :=
  ulim_eq_of_tendsto _ _ (tendsto_finsetSum s (fun i _ => tendsto_ulim (f i)))

theorem ulim_congr {f g : ℕ → ℝ≥0∞} (h : ∀ᶠ n in atTop, f n = g n) : ulim f = ulim g :=
  ulim_eq_of_tendsto _ _ ((tendsto_ulim g).congr' (hyper_le_atTop (h.mono fun _ h => h.symm)))

theorem ulim_ite (c : Prop) [Decidable c] (f : ℕ → ℝ≥0∞) :
    ulim (fun n => if c then f n else 0) = if c then ulim f else 0 := by
  split_ifs
  · rfl
  · exact ulim_eq_of_tendsto _ _ tendsto_const_nhds

theorem ulim_mul_left (a : ℝ≥0∞) (f : ℕ → ℝ≥0∞) (ha : a ≠ ⊤) :
    ulim (fun n => a * f n) = a * ulim f :=
  ulim_eq_of_tendsto _ _ (ENNReal.Tendsto.const_mul (tendsto_ulim f) (Or.inr ha))

theorem le_ulim (c : ℝ≥0∞) (f : ℕ → ℝ≥0∞) (h : ∀ᶠ n in atTop, c ≤ f n) : c ≤ ulim f :=
  ge_of_tendsto (tendsto_ulim f) (hyper_le_atTop h)

/-- If `a n ≤ b n + n⁻¹` eventually, then `ulim a ≤ ulim b`. -/
theorem ulim_le_of_close (a b : ℕ → ℝ≥0∞) (h : ∀ᶠ n in atTop, a n ≤ b n + (n : ℝ≥0∞)⁻¹) :
    ulim a ≤ ulim b := by
  have h1 : Tendsto (fun n => b n + (n : ℝ≥0∞)⁻¹) (hyperfilter ℕ) (𝓝 (ulim b + 0)) :=
    (tendsto_ulim b).add (ENNReal.tendsto_inv_nat_nhds_zero.mono_left hyper_le_atTop)
  rw [add_zero] at h1
  exact le_of_tendsto_of_tendsto (tendsto_ulim a) h1 (hyper_le_atTop h)

theorem ulim_eq_of_close (a b : ℕ → ℝ≥0∞)
    (h1 : ∀ᶠ n in atTop, a n ≤ b n + (n : ℝ≥0∞)⁻¹)
    (h2 : ∀ᶠ n in atTop, b n ≤ a n + (n : ℝ≥0∞)⁻¹) : ulim a = ulim b :=
  le_antisymm (ulim_le_of_close a b h1) (ulim_le_of_close b a h2)

section
variable {α : Type} [Fintype α]

theorem pmf_sum_eq_one (p : PMF α) : ∑ a, p a = 1 := by
  have h := PMF.tsum_coe p; rwa [tsum_fintype] at h

/-- Pointwise ultrafilter limit of PMFs on a finite type. -/
noncomputable def limPMF (p : ℕ → PMF α) : PMF α :=
  PMF.ofFintype (fun x => ulim (fun n => p n x)) (by
    rw [← ulim_sum]
    simp only [pmf_sum_eq_one]
    exact ulim_eq_of_tendsto _ _ tendsto_const_nhds)

theorem limPMF_apply (p : ℕ → PMF α) (x : α) : limPMF p x = ulim (fun n => p n x) := rfl

theorem limPMF_map {β : Type} [Fintype β] (p : ℕ → PMF α) (f : α → β) :
    (limPMF p).map f = limPMF (fun n => (p n).map f) := by
  classical
  ext y
  rw [limPMF_apply, PMF.map_apply, tsum_fintype]
  simp only [PMF.map_apply, tsum_fintype, limPMF_apply]
  rw [ulim_sum]
  exact Finset.sum_congr rfl (fun x _ => by rw [ulim_ite])

theorem limPMF_toOuterMeasure (p : ℕ → PMF α) (s : Set α) :
    (limPMF p).toOuterMeasure s = ulim (fun n => (p n).toOuterMeasure s) := by
  classical
  simp only [PMF.toOuterMeasure_apply, tsum_fintype, Set.indicator_apply]
  rw [ulim_sum]
  exact Finset.sum_congr rfl (fun x _ => by rw [ulim_ite]; rfl)

end
end PhyloCSP.PI


-- ===== module Assembly =====
set_option autoImplicit false
open Filter Topology
open scoped ENNReal
namespace PhyloCSP.PI

/-! ### Pullbacks along embeddings and the copy embedding -/

theorem pullback_eq_comap {Y W : Type} (Q : Pattern W) (f : Y ↪ W) (dflt : Pattern Y) :
    pullback Q f dflt = Q.comap f := by
  unfold pullback
  rw [dif_pos ((Q.2).comap f)]; rfl

/-- The copy as an embedding into the host labels. -/
noncomputable def copyEmb {N : ℕ} {S : Finset ℕ} (T : Pattern ↥S) (o : Orient T.1) (dep : ℕ → Fin N)
    (hdep : ∀ i j, i < j → j < Fintype.card (Node T.1) → dep i < dep j) : ↥S ↪ ↥(hostSet N) :=
  ⟨fun a => enc N (copy T.1 o dep a), (enc N).injective.comp (copy_injective T o dep hdep)⟩

theorem copyLaw_eq (F : TreeTransformation) {N : ℕ} {S : Finset ℕ} (T : Pattern ↥S)
    (o : Orient T.1) (dep : ℕ → Fin N)
    (hdep : ∀ i j, i < j → j < Fintype.card (Node T.1) → dep i < dep j) :
    copyLaw F S T o dep =
      (F.law (hostSet N) (hostPat N)).map (fun Q => Q.comap (copyEmb T o dep hdep)) := by
  unfold copyLaw
  congr 1
  funext Q
  exact pullback_eq_comap Q (copyEmb T o dep hdep) T

theorem hostPat_comap_copy {N : ℕ} {S : Finset ℕ} (T : Pattern ↥S) (o : Orient T.1)
    (dep : ℕ → Fin N) (hdep : ∀ i j, i < j → j < Fintype.card (Node T.1) → dep i < dep j) :
    (hostPat N).comap (copyEmb T o dep hdep) = T := by
  apply Subtype.ext
  funext a b c
  show hostRel N ((enc N).symm (enc N (copy T.1 o dep a))) ((enc N).symm (enc N (copy T.1 o dep b)))
    ((enc N).symm (enc N (copy T.1 o dep c))) = T.1 a b c
  simp only [Equiv.symm_apply_apply]
  exact copy_hostRel T o dep hdep a b c

theorem copyLaw_congr (F : TreeTransformation) {N : ℕ} {S : Finset ℕ} (T : Pattern ↥S)
    (o : Orient T.1) (dep dep' : ℕ → Fin N) (h : copy T.1 o dep = copy T.1 o dep') :
    copyLaw F S T o dep = copyLaw F S T o dep' := by
  unfold copyLaw; rw [h]

/-- Restricting a copy law is (by the host automorphism) again a copy law. -/
theorem copyLaw_restrict (F : TreeTransformation) {N : ℕ} (S A : Finset ℕ) (hA : A ⊆ S)
    (T : Pattern ↥S) (o : Orient T.1) (dep : ℕ → Fin N)
    (hdep : ∀ i j, i < j → j < Fintype.card (Node T.1) → dep i < dep j)
    (oA : Orient (T.comap (inclEmb hA)).1) (dep' : ℕ → Fin N)
    (hfd : ∀ a b : ↥A, fd (copy T.1 o dep (inclEmb hA a)) (copy T.1 o dep (inclEmb hA b)) =
      fd (copy (T.comap (inclEmb hA)).1 oA dep' a) (copy (T.comap (inclEmb hA)).1 oA dep' b)) :
    (copyLaw F S T o dep).map (Pattern.comap (inclEmb hA)) =
      copyLaw F A (T.comap (inclEmb hA)) oA dep' := by
  rw [copyLaw_eq F T o dep hdep, PMF.map_comp]
  have h1 : (Pattern.comap (inclEmb hA)) ∘ (fun Q : Pattern ↥(hostSet N) => Q.comap (copyEmb T o dep hdep))
      = fun Q => pullback Q (fun a => enc N (copy T.1 o dep (inclEmb hA a))) (T.comap (inclEmb hA)) := by
    funext Q
    exact (pullback_eq_comap Q ((inclEmb hA).trans (copyEmb T o dep hdep)) _).symm
  rw [h1]
  exact law_eq_of_fd_eq F N _ _ hfd _

/-! ### Boxing probabilities -/

/-- Rounding a probability down to the grid `(1/L)ℤ`. -/
noncomputable def box (L : ℕ) (p : ℝ≥0∞) : Fin (L + 1) := ⟨min L ⌊p.toReal * L⌋₊, by omega⟩

theorem box_close (L : ℕ) (hL : 0 < L) (p q : ℝ≥0∞) (hp : p ≤ 1) (hq : q ≤ 1)
    (h : box L p = box L q) : p ≤ q + (L : ℝ≥0∞)⁻¹ := by
  have hp1 : p.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp
  have hq1 : q.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hq
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have fp : ⌊p.toReal * L⌋₊ ≤ L := Nat.floor_le_of_le (by nlinarith [ENNReal.toReal_nonneg (a := p)])
  have fq : ⌊q.toReal * L⌋₊ ≤ L := Nat.floor_le_of_le (by nlinarith [ENNReal.toReal_nonneg (a := q)])
  have he : ⌊p.toReal * L⌋₊ = ⌊q.toReal * L⌋₊ := by
    have := congrArg Fin.val h
    simp only [box] at this
    rwa [min_eq_right fp, min_eq_right fq] at this
  have h1 : p.toReal * L < ⌊p.toReal * L⌋₊ + 1 := Nat.lt_floor_add_one _
  have h2 : (⌊q.toReal * L⌋₊ : ℝ) ≤ q.toReal * L :=
    Nat.floor_le (mul_nonneg ENNReal.toReal_nonneg hLr.le)
  have h3 : p.toReal ≤ q.toReal + (L : ℝ)⁻¹ := by
    rw [he] at h1
    have : p.toReal * L ≤ (q.toReal + (L : ℝ)⁻¹) * L := by
      rw [add_mul, inv_mul_cancel₀ hLr.ne']; linarith
    exact le_of_mul_le_mul_right this hLr
  have hpt : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp
  have hqt : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq
  calc p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hpt).symm
    _ ≤ ENNReal.ofReal (q.toReal + (L : ℝ)⁻¹) := ENNReal.ofReal_le_ofReal h3
    _ = q + (L : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (inv_nonneg.2 hLr.le), ENNReal.ofReal_toReal hqt,
        ENNReal.ofReal_inv_of_pos hLr, ENNReal.ofReal_natCast]

/-! ### The Ramsey choice of depths -/

/-- Reference inputs: patterns on `{0,…,m-1}`, `m ≤ n`, with an orientation. -/
abbrev Ref (n : ℕ) : Type := Σ m : Fin (n + 1), Σ Q : Pattern ↥(Finset.range m.1), Orient Q.1

/-- Colours: boxed copy laws of all reference inputs. -/
abbrev Kap (n : ℕ) : Type := (r : Ref n) → Pattern ↥(Finset.range r.1.1) → Fin (n + 1)

noncomputable instance (n : ℕ) : Fintype (Kap n) := Fintype.ofFinite _
instance (n : ℕ) : Nonempty (Kap n) := ⟨fun _ _ => 0⟩

def MM (n : ℕ) : ℕ := (n + 1) * (n + 1)

theorem MM_pos (n : ℕ) : 0 < MM n := by unfold MM; positivity

noncomputable def colOf (F : TreeTransformation) (n N : ℕ) (hN : 0 < N) :
    ℕ → Finset (Fin N) → Kap n :=
  fun k K r R => if Fintype.card (Node r.2.1.1) = k then
    box n (copyLaw F (Finset.range r.1.1) r.2.1 r.2.2 (depOf hN K) R) else 0

theorem ramsey_n (n : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ col : ℕ → Finset (Fin N) → Kap n, ∃ dep : ℕ → Fin N,
      (∀ i j, i < j → j < 2 * MM n → dep i < dep j) ∧
      ∀ k ≤ MM n, ∀ K : Finset (Fin N), K.card = k → K ⊆ (Finset.range (MM n)).image dep →
        col k K = col k ((Finset.range k).image dep) :=
  ramsey_dep (Kap n) (MM n) (MM_pos n)

noncomputable def NN (n : ℕ) : ℕ := (ramsey_n n).choose

theorem NN_pos (n : ℕ) : 0 < NN n := (ramsey_n n).choose_spec.1

noncomputable def depn (F : TreeTransformation) (n : ℕ) : ℕ → Fin (NN n) :=
  ((ramsey_n n).choose_spec.2 (colOf F n (NN n) (NN_pos n))).choose

theorem depn_spec (F : TreeTransformation) (n : ℕ) :
    (∀ i j, i < j → j < 2 * MM n → depn F n i < depn F n j) ∧
      ∀ k ≤ MM n, ∀ K : Finset (Fin (NN n)), K.card = k →
        K ⊆ (Finset.range (MM n)).image (depn F n) →
        colOf F n (NN n) (NN_pos n) k K =
          colOf F n (NN n) (NN_pos n) k ((Finset.range k).image (depn F n)) :=
  ((ramsey_n n).choose_spec.2 (colOf F n (NN n) (NN_pos n))).choose_spec

/-- The `n`-th approximating family. -/
noncomputable def fam (F : TreeTransformation) (n : ℕ) (S : Finset ℕ) (T : Pattern ↥S) :
    PMF (Pattern ↥S) := famAt F n (depn F n) S T

theorem card_node_lt (F : TreeTransformation) {n : ℕ} {S : Finset ℕ} (hn : S.card ≤ n)
    (T : Pattern ↥S) : Fintype.card (Node T.1) < MM n := by
  have h := card_node_le T.1
  rw [Fintype.card_coe] at h
  unfold MM
  calc Fintype.card (Node T.1) ≤ S.card * S.card := h
    _ ≤ n * n := Nat.mul_le_mul hn hn
    _ < (n + 1) * (n + 1) := by nlinarith

theorem depn_strict (F : TreeTransformation) {n : ℕ} {S : Finset ℕ} (hn : S.card ≤ n)
    (T : Pattern ↥S) :
    ∀ i j, i < j → j < Fintype.card (Node T.1) → depn F n i < depn F n j := by
  intro i j hij hj
  exact (depn_spec F n).1 i j hij (by have := card_node_lt F hn T; omega)


theorem pmf_map_apply_inj {α β : Type} (p : PMF α) (f : α → β) (hf : Function.Injective f) (a : α) :
    (p.map f) (f a) = p a := by
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb; rw [if_neg (fun h => hb (hf h).symm)]

theorem relabel_injective {X Y : Type} (σ : X ≃ Y) : Function.Injective (Pattern.relabel σ) := by
  intro P Q h
  apply Subtype.ext; funext a b c
  have := congrArg (fun R : Pattern Y => R.1 (σ a) (σ b) (σ c)) h
  simpa [Pattern.relabel, Pattern.comap] using this

/-- Pointwise closeness of a restricted copy law and the copy law of the restriction. -/
theorem copy_restrict_close (F : TreeTransformation) (n : ℕ) (hn1 : 1 ≤ n) (S A : Finset ℕ)
    (hA : A ⊆ S) (hn : S.card ≤ n) (T : Pattern ↥S)
    (res : Orient T.1 → Orient (T.comap (inclEmb hA)).1)
    (hres : ∀ (o : Orient T.1) (dep : ℕ → Fin (NN n)),
        (∀ i j, i < j → j < Fintype.card (Node T.1) → dep i < dep j) →
        ∃ ψ : ℕ → ℕ,
          (∀ i j, i < j → j < Fintype.card (Node (T.comap (inclEmb hA)).1) → ψ i < ψ j) ∧
          (∀ i < Fintype.card (Node (T.comap (inclEmb hA)).1), ψ i < Fintype.card (Node T.1)) ∧
          ∀ a b : ↥A, fd (copy T.1 o dep (inclEmb hA a)) (copy T.1 o dep (inclEmb hA b)) =
            fd (copy (T.comap (inclEmb hA)).1 (res o) (dep ∘ ψ) a)
               (copy (T.comap (inclEmb hA)).1 (res o) (dep ∘ ψ) b))
    (o : Orient T.1) (R : Pattern ↥A) :
    ((copyLaw F S T o (depn F n)).map (Pattern.comap (inclEmb hA))) R ≤
        copyLaw F A (T.comap (inclEmb hA)) (res o) (depn F n) R + (n : ℝ≥0∞)⁻¹ ∧
      copyLaw F A (T.comap (inclEmb hA)) (res o) (depn F n) R ≤
        ((copyLaw F S T o (depn F n)).map (Pattern.comap (inclEmb hA))) R + (n : ℝ≥0∞)⁻¹ := by
  have hNpos := NN_pos n
  have hAn : A.card ≤ n := (Finset.card_le_card hA).trans hn
  have hdepT := depn_strict F hn T
  obtain ⟨ψ, hψ, hψlt, hfd⟩ := hres o (depn F n) hdepT
  rw [copyLaw_restrict F S A hA T o (depn F n) hdepT (res o) (depn F n ∘ ψ) hfd]
  have hcT : Fintype.card (Node T.1) < MM n := card_node_lt F hn T
  have hcA : Fintype.card (Node (T.comap (inclEmb hA)).1) < MM n :=
    card_node_lt F hAn (T.comap (inclEmb hA))
  obtain ⟨c, hc⟩ : ∃ c, Fintype.card (Node (T.comap (inclEmb hA)).1) = c := ⟨_, rfl⟩
  rw [hc] at hψ hψlt hcA
  have hδ : ∀ i j, i < j → j < c → (depn F n ∘ ψ) i < (depn F n ∘ ψ) j := by
    intro i j hij hj
    exact (depn_spec F n).1 _ _ (hψ i j hij hj) (by have := hψlt j hj; omega)
  have hδ0 : ∀ i j, i < j → j < c → depn F n i < depn F n j := by
    intro i j hij hj; exact (depn_spec F n).1 _ _ hij (by omega)
  have e1 : copy (T.comap (inclEmb hA)).1 (res o) (depn F n ∘ ψ) =
      copy (T.comap (inclEmb hA)).1 (res o) (depOf hNpos ((Finset.range c).image (depn F n ∘ ψ))) :=
    copy_congr _ _ _ _ (fun i hi => (depOf_image hNpos (depn F n ∘ ψ) c hδ i (by omega)).symm)
  have e2 : copy (T.comap (inclEmb hA)).1 (res o) (depn F n) =
      copy (T.comap (inclEmb hA)).1 (res o) (depOf hNpos ((Finset.range c).image (depn F n))) :=
    copy_congr _ _ _ _ (fun i hi => (depOf_image hNpos (depn F n) c hδ0 i (by omega)).symm)
  rw [copyLaw_congr F _ (res o) _ _ e1, copyLaw_congr F _ (res o) _ _ e2]
  have hcard : ((Finset.range c).image (depn F n ∘ ψ)).card = c := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hij (ne_of_lt (hδ i j h hj))
    · exact absurd hij (ne_of_gt (hδ j i h hi))
  have hsub : (Finset.range c).image (depn F n ∘ ψ) ⊆ (Finset.range (MM n)).image (depn F n) := by
    intro z hz
    rw [Finset.mem_image] at hz ⊢
    obtain ⟨i, hi, rfl⟩ := hz
    rw [Finset.mem_range] at hi
    exact ⟨ψ i, Finset.mem_range.2 (by have := hψlt i hi; omega), rfl⟩
  have hcol := (depn_spec F n).2 c hcA.le _ hcard hsub
  obtain ⟨σ⟩ : Nonempty (↥A ≃ ↥(Finset.range A.card)) := ⟨Fintype.equivOfCardEq (by simp)⟩
  obtain ⟨o', ho'⟩ := copyLaw_relabel_exists F A (Finset.range A.card) σ
    (T.comap (inclEmb hA)) (res o) (N := NN n)
  have hcol' := congrFun (congrFun hcol
    ⟨⟨A.card, by omega⟩, (T.comap (inclEmb hA)).relabel σ, o'⟩) (R.relabel σ)
  have hcr : Fintype.card (Node ((T.comap (inclEmb hA)).relabel σ).1) = c := by
    rw [card_node_relabel]; exact hc
  unfold colOf at hcol'
  dsimp only at hcol'
  rw [if_pos hcr, if_pos hcr, ho', ho', pmf_map_apply_inj _ _ (relabel_injective σ),
    pmf_map_apply_inj _ _ (relabel_injective σ)] at hcol'
  have hn0 : 0 < n := hn1
  exact ⟨box_close n hn0 _ _ (PMF.coe_le_one _ _) (PMF.coe_le_one _ _) hcol',
    box_close n hn0 _ _ (PMF.coe_le_one _ _) (PMF.coe_le_one _ _) hcol'.symm⟩

theorem bind_close {α β : Type} (p : PMF α) (f g : α → PMF β) (b : β) (ε : ℝ≥0∞)
    (h : ∀ a, f a b ≤ g a b + ε) : (p.bind f) b ≤ (p.bind g) b + ε := by
  rw [PMF.bind_apply, PMF.bind_apply]
  calc ∑' a, p a * f a b ≤ ∑' a, p a * (g a b + ε) :=
        ENNReal.tsum_le_tsum (fun a => by gcongr; exact h a)
    _ = ∑' a, p a * g a b + ε := by
        simp only [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem fam_restrict_close (F : TreeTransformation) (n : ℕ) (hn1 : 1 ≤ n) (S A : Finset ℕ)
    (hA : A ⊆ S) (hn : S.card ≤ n) (T : Pattern ↥S) (R : Pattern ↥A) :
    ((fam F n S T).map (Pattern.comap (inclEmb hA))) R ≤
        fam F n A (T.comap (inclEmb hA)) R + (n : ℝ≥0∞)⁻¹ ∧
      fam F n A (T.comap (inclEmb hA)) R ≤
        ((fam F n S T).map (Pattern.comap (inclEmb hA))) R + (n : ℝ≥0∞)⁻¹ := by
  obtain ⟨res, hunif, hres⟩ := restrict_main (N := NN n) S A hA T
  have hAn : A.card ≤ n := (Finset.card_le_card hA).trans hn
  unfold fam famAt
  rw [if_pos hn, if_pos hAn, PMF.map_bind, ← hunif, PMF.bind_map]
  exact ⟨bind_close _ _ _ _ _ (fun o => (copy_restrict_close F n hn1 S A hA hn T res hres o R).1),
    bind_close _ _ _ _ _ (fun o => (copy_restrict_close F n hn1 S A hA hn T res hres o R).2)⟩

/-- The limit transformation. -/
noncomputable def Fhat (F : TreeTransformation) : TreeTransformation where
  law S T := limPMF (fun n => fam F n S T)
  equivariant S S' σ T := by
    rw [limPMF_map]
    congr 1
    funext n
    exact famAt_equivariant F n (depn F n) S S' σ T

theorem Fhat_consistent (F : TreeTransformation) : Consistent (Fhat F) := by
  intro S T A hA _
  show (limPMF (fun n => fam F n S T)).map _ = limPMF (fun n => fam F n A _)
  rw [limPMF_map]
  ext R
  rw [limPMF_apply, limPMF_apply]
  apply ulim_eq_of_close
  · filter_upwards [eventually_ge_atTop (max S.card 1)] with n hn
    exact (fam_restrict_close F n (le_of_max_le_right hn) S A hA (le_of_max_le_left hn) T R).1
  · filter_upwards [eventually_ge_atTop (max S.card 1)] with n hn
    exact (fam_restrict_close F n (le_of_max_le_right hn) S A hA (le_of_max_le_left hn) T R).2

theorem pPred_le_Fhat (F : TreeTransformation) {k : ℕ} (φ : Predicate k) :
    pPred F φ ≤ pPred (Fhat F) φ := by
  unfold pPred
  refine le_iInf fun S => le_iInf fun T => le_iInf fun x => le_iInf fun hx => ?_
  show _ ≤ (limPMF (fun n => fam F n S T)).toOuterMeasure _
  rw [limPMF_toOuterMeasure]
  apply le_ulim
  filter_upwards [eventually_ge_atTop S.card] with n hn
  unfold fam famAt
  rw [if_pos hn, PMF.toOuterMeasure_bind_apply]
  set c := ⨅ (S : Finset ℕ) (T : Pattern ↥S) (x : Fin k ↪ ↥S) (_ : T.comap x ∈ canonRelax φ),
    (F.law S T).toOuterMeasure {Q | Q.comap x ∈ φ}
  have hdep := depn_strict F hn T
  have key : ∀ o : Orient T.1, c ≤ (copyLaw F S T o (depn F n)).toOuterMeasure {Q | Q.comap x ∈ φ} := by
    intro o
    rw [copyLaw_eq F T o (depn F n) hdep, PMF.toOuterMeasure_map_apply]
    have hx' : (hostPat (NN n)).comap (x.trans (copyEmb T o (depn F n) hdep)) ∈ canonRelax φ := by
      show ((hostPat (NN n)).comap (copyEmb T o (depn F n) hdep)).comap x ∈ canonRelax φ
      rw [hostPat_comap_copy]; exact hx
    exact iInf_le_of_le (hostSet (NN n)) (iInf_le_of_le (hostPat (NN n))
      (iInf_le_of_le (x.trans (copyEmb T o (depn F n) hdep)) (iInf_le_of_le hx' le_rfl)))
  calc c = ∑' o, (PMF.uniformOfFintype (Orient T.1)) o * c := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := ENNReal.tsum_le_tsum (fun o => by gcongr; exact key o)

theorem part_i (F : TreeTransformation) :
    ∃ Fh : TreeTransformation, Consistent Fh ∧ ∀ L, pLang F L ≤ pLang Fh L :=
  ⟨Fhat F, Fhat_consistent F, fun L => iInf_mono (fun i => pPred_le_Fhat F (L.sat i))⟩

end PhyloCSP.PI


open PhyloCSP

theorem solution (F : TreeTransformation) :
    ∃ Fh : TreeTransformation, Consistent Fh ∧ ∀ L : ConstraintLanguage, pLang F L ≤ pLang Fh L :=
  PhyloCSP.PI.part_i F
