-- Prove2me | solution 1 for ColourApproxDecode.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:14:42.888531+00:00
-- url     : https://prove2.me/submissions/a2f5f92f-b553-418e-ad6f-3afbd36f317d

import Mathlib
import Definitions.hex_7d.hex_18.Def_ColourApproxDecode_RhombusTree

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open ColourApproxDecode

namespace CAD14

lemma mem_syndrome_iff (X : Finset Tri) (p : Node) :
    p ∈ syndrome X ↔ (X.filter (fun t => p ∈ verts t)).card % 2 = 1 := by
  unfold syndrome incidence
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have hpos : 0 < (X.filter (fun t => p ∈ verts t)).card := by omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at ht
    exact Finset.mem_biUnion.mpr ⟨t, ht.1, ht.2⟩

lemma card_symmDiff_mod (A B : Finset Tri) : (symmDiff A B).card % 2 = (A.card + B.card) % 2 := by
  classical
  have h1 : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  have hd : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have h2 := Finset.card_sdiff_add_card_inter A B
  have h3 := Finset.card_sdiff_add_card_inter B A
  rw [h1, Finset.card_union_of_disjoint hd]
  rw [Finset.inter_comm] at h3
  omega

lemma card_symmDiff_le' (A B : Finset Tri) : (symmDiff A B).card ≤ A.card + B.card := by
  classical
  have h1 : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  rw [h1]
  refine (Finset.card_union_le _ _).trans ?_
  exact Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset) (Finset.card_le_card Finset.sdiff_subset)

/-- A reflection of the lattice in a line of nodes: `far` nodes lie strictly beyond the line. -/
structure Fold where
  ρN : Node → Node
  ρT : Tri → Tri
  far : Node → Prop
  line : Node → Prop
  [dfar : DecidablePred far]
  mem_ρT : ∀ t p, p ∈ verts (ρT t) ↔ ρN p ∈ verts t
  ρT_inv : ∀ t, ρT (ρT t) = t
  line_fix : ∀ p, line p → ρN p = p
  far_near : ∀ p, far p → ¬ far (ρN p) ∧ ¬ line (ρN p)
  near_far : ∀ p, ¬ far p → ¬ line p → far (ρN p)
  face_sep : ∀ t p q, p ∈ verts t → q ∈ verts t → far p → ¬ far q → line q

attribute [instance] Fold.dfar

variable (F : Fold)

def Fold.out (E : Finset Tri) : Finset Tri := E.filter (fun t => ∃ p ∈ verts t, F.far p)
def Fold.inn (E : Finset Tri) : Finset Tri := E.filter (fun t => ¬ ∃ p ∈ verts t, F.far p)
def Fold.apply (E : Finset Tri) : Finset Tri := symmDiff (F.inn E) ((F.out E).image F.ρT)

lemma Fold.ρT_inj : Function.Injective F.ρT := fun a b h => by
  rw [← F.ρT_inv a, ← F.ρT_inv b, h]

lemma Fold.card_le (E : Finset Tri) : (F.apply E).card ≤ E.card := by
  unfold Fold.apply
  refine (card_symmDiff_le' _ _).trans ?_
  rw [Finset.card_image_of_injective _ F.ρT_inj]
  unfold Fold.inn Fold.out
  rw [add_comm, Finset.card_filter_add_card_filter_not]

lemma Fold.syndrome_eq (E : Finset Tri) (hS : ∀ p ∈ syndrome E, ¬ F.far p) :
    syndrome (F.apply E) = syndrome E := by
  classical
  -- incidence counts
  have hsplit : ∀ q : Node, (E.filter (fun t => q ∈ verts t)).card =
      ((F.inn E).filter (fun t => q ∈ verts t)).card +
        ((F.out E).filter (fun t => q ∈ verts t)).card := by
    intro q
    unfold Fold.inn Fold.out
    rw [Finset.filter_filter, Finset.filter_filter, add_comm]
    have := Finset.card_filter_add_card_filter_not (s := E.filter (fun t => q ∈ verts t))
      (fun t => ∃ p ∈ verts t, F.far p)
    rw [Finset.filter_filter, Finset.filter_filter] at this
    rw [← this]
    congr 2 <;> ext t <;> simp only [Finset.mem_filter] <;> tauto
  have himg : ∀ q : Node, (((F.out E).image F.ρT).filter (fun t => q ∈ verts t)).card =
      ((F.out E).filter (fun t => F.ρN q ∈ verts t)).card := by
    intro q
    rw [Finset.filter_image]
    rw [Finset.card_image_of_injective _ F.ρT_inj]
    congr 1
    ext t
    simp only [Finset.mem_filter, Function.comp, F.mem_ρT]
  -- a face beyond the line has no strictly near node
  have hout_near : ∀ q : Node, ¬ F.far q → ¬ F.line q →
      ((F.out E).filter (fun t => q ∈ verts t)).card = 0 := by
    intro q hq1 hq2
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht hqt
    unfold Fold.out at ht
    obtain ⟨_, p, hp, hpf⟩ := Finset.mem_filter.mp ht
    exact hq2 (F.face_sep t p q hp hqt hpf hq1)
  have hinn_far : ∀ q : Node, F.far q → ((F.inn E).filter (fun t => q ∈ verts t)).card = 0 := by
    intro q hq
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht hqt
    unfold Fold.inn at ht
    exact (Finset.mem_filter.mp ht).2 ⟨q, hqt, hq⟩
  have heven : ∀ q : Node, F.far q → (E.filter (fun t => q ∈ verts t)).card % 2 = 0 := by
    intro q hq
    have : q ∉ syndrome E := fun h => hS q h hq
    rw [mem_syndrome_iff] at this
    omega
  ext p
  rw [mem_syndrome_iff, mem_syndrome_iff]
  unfold Fold.apply
  have hsd : (symmDiff (F.inn E) ((F.out E).image F.ρT)).filter (fun t => p ∈ verts t) =
      symmDiff ((F.inn E).filter (fun t => p ∈ verts t))
        (((F.out E).image F.ρT).filter (fun t => p ∈ verts t)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_symmDiff]; tauto
  rw [hsd, card_symmDiff_mod, himg, hsplit p]
  by_cases hpl : F.line p
  · rw [F.line_fix p hpl]
  · by_cases hpf : F.far p
    · obtain ⟨h1, h2⟩ := F.far_near p hpf
      have e1 := hinn_far p hpf
      have e2 := hout_near (F.ρN p) h1 h2
      have e3 := heven p hpf
      rw [hsplit p, e1] at e3
      rw [e1, e2]
      omega
    · have e1 := hout_near p hpf hpl
      have hf := F.near_far p hpf hpl
      have e2 := heven (F.ρN p) hf
      rw [hsplit (F.ρN p), hinn_far (F.ρN p) hf] at e2
      rw [e1]
      omega

lemma Fold.pot_lt (E : Finset Tri) (φ : Tri → ℕ)
    (hφ : ∀ t, (∃ p ∈ verts t, F.far p) → φ (F.ρT t) < φ t) (hne : (F.out E).Nonempty) :
    ∑ t ∈ F.apply E, φ t < ∑ t ∈ E, φ t := by
  classical
  have hsub : F.apply E ⊆ F.inn E ∪ (F.out E).image F.ρT := by
    intro t ht
    unfold Fold.apply at ht
    rw [Finset.mem_symmDiff] at ht
    rw [Finset.mem_union]
    tauto
  have h1 : ∑ t ∈ F.apply E, φ t ≤ ∑ t ∈ F.inn E ∪ (F.out E).image F.ρT, φ t :=
    Finset.sum_le_sum_of_subset hsub
  have h2 : ∑ t ∈ F.inn E ∪ (F.out E).image F.ρT, φ t ≤
      ∑ t ∈ F.inn E, φ t + ∑ t ∈ (F.out E).image F.ρT, φ t := by
    have := Finset.sum_union_inter (s₁ := F.inn E) (s₂ := (F.out E).image F.ρT) (f := φ)
    omega
  have h3 : ∑ t ∈ (F.out E).image F.ρT, φ t = ∑ t ∈ F.out E, φ (F.ρT t) :=
    Finset.sum_image (fun a _ b _ h => F.ρT_inj h)
  have h4 : ∑ t ∈ F.out E, φ (F.ρT t) < ∑ t ∈ F.out E, φ t := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro t ht
    unfold Fold.out at ht
    exact hφ t (Finset.mem_filter.mp ht).2
  have h5 : ∑ t ∈ E, φ t = ∑ t ∈ F.inn E, φ t + ∑ t ∈ F.out E, φ t := by
    unfold Fold.inn Fold.out
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  omega

end CAD14

namespace CAD14

open QECDecodingHardness.AllThree in
lemma mem_verts (k : Bool) (u v : ℤ) (p : Node) :
    p ∈ verts ((k, (u, v)) : Tri) ↔
      (if k then (p = (u + 1, v) ∨ p = (u, v + 1) ∨ p = (u + 1, v + 1))
        else (p = (u, v) ∨ p = (u + 1, v) ∨ p = (u, v + 1))) := by
  cases k <;> simp [verts, triangleVertices]

lemma node_bounds (t : Tri) (p : Node) (hp : p ∈ verts t) :
    t.2.1 ≤ p.1 ∧ p.1 ≤ t.2.1 + 1 ∧ t.2.2 ≤ p.2 ∧ p.2 ≤ t.2.2 + 1 := by
  obtain ⟨k, u, v⟩ := t
  rw [mem_verts] at hp
  cases k <;> simp only [Bool.false_eq_true, if_false, if_true] at hp <;>
    rcases hp with rfl | rfl | rfl <;> simp <;> omega

/-- Reflection in the line `u = 0`. -/
def FA : Fold where
  ρN := fun p => (-p.1, p.1 + p.2)
  ρT := fun t => if t.1 then (false, (-t.2.1 - 1, t.2.1 + t.2.2 + 1))
    else (true, (-t.2.1 - 1, t.2.1 + t.2.2))
  far := fun p => p.1 < 0
  line := fun p => p.1 = 0
  mem_ρT := by
    intro ⟨k, u, v⟩ ⟨p1, p2⟩
    cases k <;> simp only [Bool.false_eq_true, if_false, if_true, mem_verts, Prod.mk.injEq] <;>
      constructor <;> intro h <;> omega
  ρT_inv := by
    intro ⟨k, u, v⟩
    cases k <;> simp <;> (try constructor) <;> ring
  line_fix := by
    intro ⟨p1, p2⟩ h
    change p1 = 0 at h
    show ((-p1, p1 + p2) : Node) = (p1, p2)
    subst h; simp
  far_near := by
    intro ⟨p1, p2⟩ h
    change p1 < 0 at h
    show ¬ (-p1 < 0) ∧ ¬ (-p1 = 0)
    omega
  near_far := by
    intro ⟨p1, p2⟩ h1 h2
    change ¬ p1 < 0 at h1
    change ¬ p1 = 0 at h2
    show -p1 < 0
    omega
  face_sep := by
    intro t p q hp hq h1 h2
    have := node_bounds t p hp
    have := node_bounds t q hq
    change p.1 < 0 at h1
    change ¬ q.1 < 0 at h2
    show q.1 = 0
    omega

/-- Reflection in the line `u = M`. -/
def FB (M : ℤ) : Fold where
  ρN := fun p => (2 * M - p.1, p.1 + p.2 - M)
  ρT := fun t => if t.1 then (false, (2 * M - t.2.1 - 1, t.2.1 + t.2.2 - M + 1))
    else (true, (2 * M - t.2.1 - 1, t.2.1 + t.2.2 - M))
  far := fun p => M < p.1
  line := fun p => p.1 = M
  mem_ρT := by
    intro ⟨k, u, v⟩ ⟨p1, p2⟩
    cases k <;> simp only [Bool.false_eq_true, if_false, if_true, mem_verts, Prod.mk.injEq] <;>
      constructor <;> intro h <;> omega
  ρT_inv := by
    intro ⟨k, u, v⟩
    cases k <;> simp <;> (try constructor) <;> ring
  line_fix := by
    intro ⟨p1, p2⟩ h
    change p1 = M at h
    show ((2 * M - p1, p1 + p2 - M) : Node) = (p1, p2)
    subst h
    exact Prod.ext (by show 2 * p1 - p1 = p1; ring) (by show p1 + p2 - p1 = p2; ring)
  far_near := by
    intro ⟨p1, p2⟩ h
    change M < p1 at h
    show ¬ (M < 2 * M - p1) ∧ ¬ (2 * M - p1 = M)
    omega
  near_far := by
    intro ⟨p1, p2⟩ h1 h2
    change ¬ M < p1 at h1
    change ¬ p1 = M at h2
    show M < 2 * M - p1
    omega
  face_sep := by
    intro t p q hp hq h1 h2
    have := node_bounds t p hp
    have := node_bounds t q hq
    change M < p.1 at h1
    change ¬ M < q.1 at h2
    show q.1 = M
    omega

/-- Reflection in the line `v = 0`. -/
def FC : Fold where
  ρN := fun p => (p.1 + p.2, -p.2)
  ρT := fun t => if t.1 then (false, (t.2.1 + t.2.2 + 1, -t.2.2 - 1))
    else (true, (t.2.1 + t.2.2, -t.2.2 - 1))
  far := fun p => p.2 < 0
  line := fun p => p.2 = 0
  mem_ρT := by
    intro ⟨k, u, v⟩ ⟨p1, p2⟩
    cases k <;> simp only [Bool.false_eq_true, if_false, if_true, mem_verts, Prod.mk.injEq] <;>
      constructor <;> intro h <;> omega
  ρT_inv := by
    intro ⟨k, u, v⟩
    cases k <;> simp <;> (try constructor) <;> ring
  line_fix := by
    intro ⟨p1, p2⟩ h
    change p2 = 0 at h
    show ((p1 + p2, -p2) : Node) = (p1, p2)
    subst h; simp
  far_near := by
    intro ⟨p1, p2⟩ h
    change p2 < 0 at h
    show ¬ (-p2 < 0) ∧ ¬ (-p2 = 0)
    omega
  near_far := by
    intro ⟨p1, p2⟩ h1 h2
    change ¬ p2 < 0 at h1
    change ¬ p2 = 0 at h2
    show -p2 < 0
    omega
  face_sep := by
    intro t p q hp hq h1 h2
    have := node_bounds t p hp
    have := node_bounds t q hq
    change p.2 < 0 at h1
    change ¬ q.2 < 0 at h2
    show q.2 = 0
    omega

/-- Reflection in the line `v = M`. -/
def FD (M : ℤ) : Fold where
  ρN := fun p => (p.1 + p.2 - M, 2 * M - p.2)
  ρT := fun t => if t.1 then (false, (t.2.1 + t.2.2 - M + 1, 2 * M - t.2.2 - 1))
    else (true, (t.2.1 + t.2.2 - M, 2 * M - t.2.2 - 1))
  far := fun p => M < p.2
  line := fun p => p.2 = M
  mem_ρT := by
    intro ⟨k, u, v⟩ ⟨p1, p2⟩
    cases k <;> simp only [Bool.false_eq_true, if_false, if_true, mem_verts, Prod.mk.injEq] <;>
      constructor <;> intro h <;> omega
  ρT_inv := by
    intro ⟨k, u, v⟩
    cases k <;> simp <;> (try constructor) <;> ring
  line_fix := by
    intro ⟨p1, p2⟩ h
    change p2 = M at h
    show ((p1 + p2 - M, 2 * M - p2) : Node) = (p1, p2)
    subst h
    exact Prod.ext (by show p1 + p2 - p2 = p1; ring) (by show 2 * p2 - p2 = p2; ring)
  far_near := by
    intro ⟨p1, p2⟩ h
    change M < p2 at h
    show ¬ (M < 2 * M - p2) ∧ ¬ (2 * M - p2 = M)
    omega
  near_far := by
    intro ⟨p1, p2⟩ h1 h2
    change ¬ M < p2 at h1
    change ¬ p2 = M at h2
    show M < 2 * M - p2
    omega
  face_sep := by
    intro t p q hp hq h1 h2
    have := node_bounds t p hp
    have := node_bounds t q hq
    change M < p.2 at h1
    change ¬ M < q.2 at h2
    show q.2 = M
    omega

/-- The potential: a multiple of the squared distance from the face centroid to the box centre. -/
def Qf (a b : ℤ) : ℤ := a ^ 2 + a * b + b ^ 2

lemma Qf_nonneg (a b : ℤ) : 0 ≤ Qf a b := by
  unfold Qf; nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]

def cX (t : Tri) : ℤ := 6 * t.2.1 + 2 + 2 * (if t.1 then 1 else 0)
def cY (t : Tri) : ℤ := 6 * t.2.2 + 2 + 2 * (if t.1 then 1 else 0)

def pot (Z : ℤ) (t : Tri) : ℕ := (Qf (cX t - Z) (cY t - Z)).toNat

lemma pot_lt (Z : ℤ) (t t' : Tri) (h : Qf (cX t' - Z) (cY t' - Z) < Qf (cX t - Z) (cY t - Z)) :
    pot Z t' < pot Z t := by
  unfold pot
  have h1 := Qf_nonneg (cX t' - Z) (cY t' - Z)
  omega

lemma FA_pot (Z : ℤ) (hZ : 0 < Z) (t : Tri) (ht : ∃ p ∈ verts t, FA.far p) :
    pot Z (FA.ρT t) < pot Z t := by
  obtain ⟨p, hp, hpf⟩ := ht
  have hb := node_bounds t p hp
  change p.1 < 0 at hpf
  apply pot_lt
  obtain ⟨k, u, v⟩ := t
  simp only at hb
  cases k <;> simp only [FA, cX, cY, Qf, Bool.false_eq_true, if_false, if_true] <;> nlinarith

lemma FB_pot (M Z : ℤ) (hZ : 0 < Z) (hZM : Z = 3 * M) (t : Tri) (ht : ∃ p ∈ verts t, (FB M).far p) :
    pot Z ((FB M).ρT t) < pot Z t := by
  obtain ⟨p, hp, hpf⟩ := ht
  have hb := node_bounds t p hp
  change M < p.1 at hpf
  apply pot_lt
  obtain ⟨k, u, v⟩ := t
  simp only at hb
  subst hZM
  cases k <;> simp only [FB, cX, cY, Qf, Bool.false_eq_true, if_false, if_true] <;> nlinarith

lemma FC_pot (Z : ℤ) (hZ : 0 < Z) (t : Tri) (ht : ∃ p ∈ verts t, FC.far p) :
    pot Z (FC.ρT t) < pot Z t := by
  obtain ⟨p, hp, hpf⟩ := ht
  have hb := node_bounds t p hp
  change p.2 < 0 at hpf
  apply pot_lt
  obtain ⟨k, u, v⟩ := t
  simp only at hb
  cases k <;> simp only [FC, cX, cY, Qf, Bool.false_eq_true, if_false, if_true] <;> nlinarith

lemma FD_pot (M Z : ℤ) (hZ : 0 < Z) (hZM : Z = 3 * M) (t : Tri) (ht : ∃ p ∈ verts t, (FD M).far p) :
    pot Z ((FD M).ρT t) < pot Z t := by
  obtain ⟨p, hp, hpf⟩ := ht
  have hb := node_bounds t p hp
  change M < p.2 at hpf
  apply pot_lt
  obtain ⟨k, u, v⟩ := t
  simp only at hb
  subst hZM
  cases k <;> simp only [FD, cX, cY, Qf, Bool.false_eq_true, if_false, if_true] <;> nlinarith

end CAD14

namespace CAD14

lemma card_symmDiff_modN (A B : Finset Node) :
    (symmDiff A B).card % 2 = (A.card + B.card) % 2 := by
  classical
  have h1 : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  have hd : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have h2 := Finset.card_sdiff_add_card_inter A B
  have h3 := Finset.card_sdiff_add_card_inter B A
  rw [h1, Finset.card_union_of_disjoint hd]
  rw [Finset.inter_comm] at h3
  omega

lemma syndrome_symmDiff (X Y : Finset Tri) :
    syndrome (symmDiff X Y) = symmDiff (syndrome X) (syndrome Y) := by
  ext p
  rw [Finset.mem_symmDiff, mem_syndrome_iff, mem_syndrome_iff, mem_syndrome_iff]
  have : (symmDiff X Y).filter (fun t => p ∈ verts t) =
      symmDiff (X.filter (fun t => p ∈ verts t)) (Y.filter (fun t => p ∈ verts t)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [this, card_symmDiff_mod]
  omega

lemma syndrome_single (t : Tri) : syndrome {t} = verts t := by
  ext p
  rw [mem_syndrome_iff]
  by_cases hp : p ∈ verts t
  · rw [Finset.filter_singleton, if_pos hp]
    simp [hp]
  · rw [Finset.filter_singleton, if_neg hp]
    simp [hp]

/-- The colour-parity invariant of syndromes. -/
def cpar (X : Finset Node) : ℕ := (X.filter (fun p => (p.1 + 2 * p.2) % 3 ≠ 2)).card % 2

lemma cpar_symmDiff (X Y : Finset Node) : cpar (symmDiff X Y) = (cpar X + cpar Y) % 2 := by
  unfold cpar
  have : (symmDiff X Y).filter (fun p => (p.1 + 2 * p.2) % 3 ≠ 2) =
      symmDiff (X.filter (fun p => (p.1 + 2 * p.2) % 3 ≠ 2))
        (Y.filter (fun p => (p.1 + 2 * p.2) % 3 ≠ 2)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [this, card_symmDiff_modN]
  omega

lemma card_filter3 (a b c : Node) (P : Node → Prop) [DecidablePred P] (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (({a, b, c} : Finset Node).filter P).card =
      (if P a then 1 else 0) + (if P b then 1 else 0) + (if P c then 1 else 0) := by
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  by_cases ha : P a <;> by_cases hb : P b <;> by_cases hc : P c <;>
    simp [ha, hb, hc, hab, hac, hbc]

open QECDecodingHardness.AllThree in
lemma cpar_verts (t : Tri) : cpar (verts t) = 0 := by
  obtain ⟨k, u, v⟩ := t
  unfold cpar
  cases k
  · have hv : verts ((false, (u, v)) : Tri) = {(u, v), (u + 1, v), (u, v + 1)} := by
      simp [verts, triangleVertices]
    rw [hv, card_filter3 _ _ _ _ (by simp) (by simp) (by simp)]
    simp only
    split_ifs <;> omega
  · have hv : verts ((true, (u, v)) : Tri) = {(u + 1, v), (u, v + 1), (u + 1, v + 1)} := by
      simp [verts, triangleVertices]
    rw [hv, card_filter3 _ _ _ _ (by simp) (by simp) (by simp)]
    simp only
    split_ifs <;> omega

lemma cpar_syndrome (E : Finset Tri) : cpar (syndrome E) = 0 := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [cpar, syndrome]
  | insert t E ht ih =>
    have : insert t E = symmDiff {t} E := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
      constructor
      · rintro (rfl | hx)
        · exact Or.inl ⟨rfl, ht⟩
        · by_cases hxt : x = t
          · subst hxt; exact absurd hx ht
          · exact Or.inr ⟨hx, hxt⟩
      · rintro (⟨rfl, _⟩ | ⟨hx, _⟩)
        · exact Or.inl rfl
        · exact Or.inr hx
    rw [this, syndrome_symmDiff, syndrome_single, cpar_symmDiff, cpar_verts, ih]

end CAD14

open CAD14 in
theorem solution (d L : ℕ) (hL : 2 * d ≤ L) (S : Finset Node) (hS : IsSyndrome S)
    (hbox : S ⊆ syndromeBox L) (hdd : ((d : ℤ), (d : ℤ)) ∈ S) (hdiam : diameter S = d) :
    ∃ E : Finset Tri, IsMinWeight E S ∧ ∀ t ∈ E, verts t ⊆ syndromeBox L := by
  classical
  have hbox' : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < L ∧ 0 ≤ p.2 ∧ p.2 < L := by
    intro p hp
    have := hbox hp
    simp only [syndromeBox, Finset.mem_product, Finset.mem_Ico] at this
    exact ⟨this.1.1, this.1.2, this.2.1, this.2.2⟩
  have hdL : (d : ℤ) < L := (hbox' _ hdd).2.1
  by_cases hL2 : L ≤ 1
  · exfalso
    have hd0 : d = 0 := by omega
    have hS0 : S = {((0 : ℤ), (0 : ℤ))} := by
      ext p
      constructor
      · intro hp
        have := hbox' p hp
        rw [Finset.mem_singleton]
        exact Prod.ext (by simp only; omega) (by simp only; omega)
      · intro hp
        rw [Finset.mem_singleton] at hp
        subst hp
        simpa [hd0] using hdd
    obtain ⟨E, hE⟩ := hS
    have := cpar_syndrome E
    rw [hE, hS0] at this
    revert this
    decide
  · push Not at hL2
    set Z : ℤ := 3 * ((L : ℤ) - 1) with hZdef
    have hZ : 0 < Z := by rw [hZdef]; have : (2 : ℤ) ≤ L := by exact_mod_cast hL2
                          linarith
    obtain ⟨E0, hE0⟩ := hS
    have hP : ∃ n, ∃ E : Finset Tri, syndrome E = S ∧ E.card = n := ⟨E0.card, E0, hE0, rfl⟩
    have hQ : ∃ k, ∃ E : Finset Tri, syndrome E = S ∧ E.card = Nat.find hP ∧
        ∑ t ∈ E, pot Z t = k := by
      obtain ⟨E, hE1, hE2⟩ := Nat.find_spec hP
      exact ⟨_, E, hE1, hE2, rfl⟩
    obtain ⟨E, hES, hEm, hEk⟩ := Nat.find_spec hQ
    refine ⟨E, ⟨hES, fun E' hE' => ?_⟩, ?_⟩
    · rw [hEm]; exact Nat.find_min' hP ⟨E', hE', rfl⟩
    · intro t ht p hp
      by_contra hout
      have hp' : p.1 < 0 ∨ (L : ℤ) - 1 < p.1 ∨ p.2 < 0 ∨ (L : ℤ) - 1 < p.2 := by
        simp only [syndromeBox, Finset.mem_product, Finset.mem_Ico, not_and_or, not_le,
          not_lt] at hout
        omega
      have key : ∀ F : Fold, (∀ q ∈ S, ¬ F.far q) → F.far p →
          (∀ t, (∃ p ∈ verts t, F.far p) → pot Z (F.ρT t) < pot Z t) → False := by
        intro F hSF hpf hpot
        have hsyn : syndrome (F.apply E) = S := by
          rw [F.syndrome_eq E (by rw [hES]; exact hSF), hES]
        have hcard : (F.apply E).card = Nat.find hP :=
          le_antisymm (hEm ▸ F.card_le E) (Nat.find_min' hP ⟨_, hsyn, rfl⟩)
        have hne : (F.out E).Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, p, hp, hpf⟩⟩
        have hlt := F.pot_lt E (pot Z) hpot hne
        have hmin := Nat.find_min' hQ ⟨F.apply E, hsyn, hcard, rfl⟩
        omega
      rcases hp' with h | h | h | h
      · exact key FA (fun q hq => by have := hbox' q hq; show ¬ q.1 < 0; omega) h (FA_pot Z hZ)
      · exact key (FB ((L : ℤ) - 1)) (fun q hq => by
          have := hbox' q hq; show ¬ (L : ℤ) - 1 < q.1; omega) h (FB_pot _ Z hZ rfl)
      · exact key FC (fun q hq => by have := hbox' q hq; show ¬ q.2 < 0; omega) h (FC_pot Z hZ)
      · exact key (FD ((L : ℤ) - 1)) (fun q hq => by
          have := hbox' q hq; show ¬ (L : ℤ) - 1 < q.2; omega) h (FD_pot _ Z hZ rfl)
