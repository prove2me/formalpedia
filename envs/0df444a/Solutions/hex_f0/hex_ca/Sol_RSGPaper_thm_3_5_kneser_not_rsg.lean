-- Prove2me | solution 1 for RSGPaper.thm_3_5_kneser_not_rsg
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-29T01:49:08.692378+00:00
-- url     : https://prove2.me/submissions/52323963-f721-4972-907e-f9392522fc9a

import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fin.VecNotation

open RSGRecognition

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RSGPaper.Thm35

open RSGPaper

abbrev K := {s : Finset (Fin 7) // s.card = 3}

/-! ### The action of `S₇` on triples -/

def indFun (π : Equiv.Perm (Fin 7)) (X : K) : K :=
  ⟨X.1.map π.toEmbedding, by rw [Finset.card_map]; exact X.2⟩

lemma indFun_mul (π τ : Equiv.Perm (Fin 7)) (X : K) :
    indFun (π * τ) X = indFun π (indFun τ X) := by
  apply Subtype.ext
  simp only [indFun, Finset.map_map]
  congr 1

lemma indFun_one (X : K) : indFun 1 X = X := by
  apply Subtype.ext
  ext x
  simp [indFun, Equiv.Perm.one_def]

def indPerm (π : Equiv.Perm (Fin 7)) : Equiv.Perm K where
  toFun := indFun π
  invFun := indFun π⁻¹
  left_inv X := by rw [← indFun_mul, inv_mul_cancel, indFun_one]
  right_inv X := by rw [← indFun_mul, mul_inv_cancel, indFun_one]

lemma indPerm_mem (π : Equiv.Perm (Fin 7)) : indPerm π ∈ GraphAut kneser73 := by
  intro X Y
  show Disjoint (X.1.map π.toEmbedding) (Y.1.map π.toEmbedding) ↔ Disjoint X.1 Y.1
  exact Finset.disjoint_map _

/-- `S₇` acting on triples by automorphisms of `KG(7,3)`. -/
def ind : Equiv.Perm (Fin 7) →* GraphAut kneser73 where
  toFun π := ⟨indPerm π, indPerm_mem π⟩
  map_one' := Subtype.ext (Equiv.ext fun X => indFun_one X)
  map_mul' π τ := Subtype.ext (Equiv.ext fun X => indFun_mul π τ X)

lemma ind_apply (π : Equiv.Perm (Fin 7)) (X : K) : (ind π).val X = indFun π X := rfl

lemma sep : ∀ i : Fin 7, ∃ X Y : K, X.1 ∩ Y.1 = {i} := by decide

lemma ind_injective : Function.Injective ind := by
  rw [injective_iff_map_eq_one]
  intro τ hτ
  apply Equiv.ext
  intro i
  show τ i = i
  obtain ⟨X, Y, hXY⟩ := sep i
  have hi : i ∈ X.1 ∩ Y.1 := by rw [hXY]; exact Finset.mem_singleton_self i
  have hfix : ∀ Z : K, indFun τ Z = Z := fun Z => by
    rw [← ind_apply, hτ]; rfl
  have h1 : τ i ∈ X.1 := by
    have : τ i ∈ (indFun τ X).1 := Finset.mem_map_of_mem _ (Finset.mem_inter.mp hi).1
    rwa [hfix] at this
  have h2 : τ i ∈ Y.1 := by
    have : τ i ∈ (indFun τ Y).1 := Finset.mem_map_of_mem _ (Finset.mem_inter.mp hi).2
    rwa [hfix] at this
  have : τ i ∈ X.1 ∩ Y.1 := Finset.mem_inter.mpr ⟨h1, h2⟩
  rw [hXY, Finset.mem_singleton] at this
  exact this

/-! ### Automorphisms preserve intersection sizes -/

def isz (X Y : K) : ℕ := (X.1 ∩ Y.1).card

lemma isz_facts : ∀ X Y : K, (isz X Y = 0 ↔ Disjoint X.1 Y.1) ∧ (isz X Y = 3 ↔ X = Y) ∧
    (isz X Y = 2 ↔ (X ≠ Y ∧ ¬ Disjoint X.1 Y.1 ∧
      ∃ Z : K, Disjoint X.1 Z.1 ∧ Disjoint Y.1 Z.1)) ∧ isz X Y ≤ 3 := by
  decide

lemma isz_aut (φ : GraphAut kneser73) (X Y : K) : isz (φ.val X) (φ.val Y) = isz X Y := by
  obtain ⟨a0, a3, a2, a4⟩ := isz_facts X Y
  obtain ⟨b0, b3, b2, b4⟩ := isz_facts (φ.val X) (φ.val Y)
  have hadj : Disjoint (φ.val X).1 (φ.val Y).1 ↔ Disjoint X.1 Y.1 := φ.property X Y
  have heq : φ.val X = φ.val Y ↔ X = Y := φ.val.injective.eq_iff
  have hc : (∃ Z : K, Disjoint (φ.val X).1 Z.1 ∧ Disjoint (φ.val Y).1 Z.1) ↔
      ∃ Z : K, Disjoint X.1 Z.1 ∧ Disjoint Y.1 Z.1 := by
    constructor
    · rintro ⟨Z, h1, h2⟩
      refine ⟨φ.val.symm Z, ?_, ?_⟩
      · have h := (φ.property X (φ.val.symm Z)).mp
        simp only [Equiv.apply_symm_apply] at h
        exact h h1
      · have h := (φ.property Y (φ.val.symm Z)).mp
        simp only [Equiv.apply_symm_apply] at h
        exact h h2
    · rintro ⟨Z, h1, h2⟩
      exact ⟨φ.val Z, (φ.property X Z).mpr h1, (φ.property Y Z).mpr h2⟩
  have e0 : isz (φ.val X) (φ.val Y) = 0 ↔ isz X Y = 0 := by rw [b0, a0, hadj]
  have e3 : isz (φ.val X) (φ.val Y) = 3 ↔ isz X Y = 3 := by rw [b3, a3, heq]
  have e2 : isz (φ.val X) (φ.val Y) = 2 ↔ isz X Y = 2 := by
    rw [b2, a2, hadj, ne_eq, ne_eq, heq, hc]
  generalize isz (φ.val X) (φ.val Y) = m at *
  generalize isz X Y = n at *
  interval_cases m <;> interval_cases n <;> simp_all

/-! ### Automorphisms are induced by `S₇` -/

def Fb : Fin 5 → K :=
  ![⟨{0, 1, 2}, by decide⟩, ⟨{0, 1, 3}, by decide⟩, ⟨{0, 1, 4}, by decide⟩,
    ⟨{0, 1, 5}, by decide⟩, ⟨{0, 2, 6}, by decide⟩]

/-- Read off the point of `t` with the same membership signature as `i` has in `Fb`. -/
def recon (t : Fin 5 → K) (i : Fin 7) : Fin 7 :=
  ((List.finRange 7).find? fun q => decide (∀ j : Fin 5, (q ∈ (t j).1 ↔ i ∈ (Fb j).1))).getD 0

/-- An explicit permutation carrying `{0,1,2}` onto `X`: sorted `X`, then its sorted complement. -/
def stdFun (X : K) (i : Fin 7) : Fin 7 :=
  ((List.finRange 7).filter (fun q => decide (q ∈ X.1)) ++
    (List.finRange 7).filter (fun q => decide (q ∉ X.1))).getD i 0

lemma stdFun_bij : ∀ X : K, Function.Bijective (stdFun X) := by decide

lemma stdFun_F0 : ∀ X : K, (Fb 0).1.image (stdFun X) = X.1 := by decide

noncomputable def std0 (X : K) : Equiv.Perm (Fin 7) := Equiv.ofBijective (stdFun X) (stdFun_bij X)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 0 in
lemma recon_ok : ∀ t1 : K, isz (Fb 0) t1 = 2 →
    ∀ t2 : K, isz (Fb 0) t2 = 2 → isz t1 t2 = 2 →
    ∀ t3 : K, isz (Fb 0) t3 = 2 → isz t1 t3 = 2 → isz t2 t3 = 2 →
    ∀ t4 : K, isz (Fb 0) t4 = 2 → isz t1 t4 = 1 → isz t2 t4 = 1 → isz t3 t4 = 1 →
      (Finset.univ.image (recon ![Fb 0, t1, t2, t3, t4])).card = 7 ∧
      ∀ j, (Fb j).1.image (recon ![Fb 0, t1, t2, t3, t4]) = (![Fb 0, t1, t2, t3, t4] j).1 := by
  decide


set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
lemma resolving : ∀ X Y : K, isz X (Fb 0) = isz Y (Fb 0) → isz X (Fb 1) = isz Y (Fb 1) →
    isz X (Fb 2) = isz Y (Fb 2) → isz X (Fb 3) = isz Y (Fb 3) → isz X (Fb 4) = isz Y (Fb 4) →
    X = Y := by
  decide

lemma inv_apply_val (α : GraphAut kneser73) (X : K) : (α⁻¹).val (α.val X) = X :=
  α.val.symm_apply_apply X

lemma mul_apply_val (α β : GraphAut kneser73) (X : K) : (α * β).val X = α.val (β.val X) := rfl

/-- Every automorphism of `KG(7,3)` is induced by a permutation of the ground set. -/
lemma aut_eq_ind (φ : GraphAut kneser73) : ∃ π, φ = ind π := by
  let α := ind (std0 (φ.val (Fb 0)))
  have hα : α.val (Fb 0) = φ.val (Fb 0) := by
    apply Subtype.ext
    show (Fb 0).1.map (std0 _).toEmbedding = _
    rw [Finset.map_eq_image]
    exact stdFun_F0 _
  let φ1 := α⁻¹ * φ
  have h0 : φ1.val (Fb 0) = Fb 0 := by
    rw [mul_apply_val, ← hα, inv_apply_val]
  let t : Fin 5 → K := fun j => φ1.val (Fb j)
  have hp : ∀ i j, isz (t i) (t j) = isz (Fb i) (Fb j) := fun i j => isz_aut φ1 _ _
  have q : ∀ j, isz (Fb 0) (t j) = isz (Fb 0) (Fb j) := fun j => by
    rw [← hp 0 j]; simp only [t, h0]
  obtain ⟨hcard, himg⟩ := recon_ok (t 1) ((q 1).trans (by decide)) (t 2) ((q 2).trans (by decide))
    ((hp 1 2).trans (by decide)) (t 3) ((q 3).trans (by decide)) ((hp 1 3).trans (by decide))
    ((hp 2 3).trans (by decide)) (t 4) ((q 4).trans (by decide)) ((hp 1 4).trans (by decide))
    ((hp 2 4).trans (by decide)) ((hp 3 4).trans (by decide))
  set r := recon ![Fb 0, t 1, t 2, t 3, t 4] with hr
  have hinj : Function.Injective r := by
    have h := Finset.card_image_iff.mp (by rw [hcard]; rfl : (Finset.univ.image r).card =
      (Finset.univ : Finset (Fin 7)).card)
    exact fun a b hab => h (Finset.mem_coe.mpr (Finset.mem_univ a))
      (Finset.mem_coe.mpr (Finset.mem_univ b)) hab
  let π : Equiv.Perm (Fin 7) := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hinj)
  have hvec : ∀ j, (![Fb 0, t 1, t 2, t 3, t 4] j) = t j := by
    intro j; fin_cases j
    · exact h0.symm
    all_goals rfl
  have hF : ∀ j, (ind π).val (Fb j) = φ1.val (Fb j) := by
    intro j
    apply Subtype.ext
    show (Fb j).1.map π.toEmbedding = _
    rw [Finset.map_eq_image]
    have := himg j
    rw [hvec j] at this
    exact this
  let ψ := (ind π)⁻¹ * φ1
  have hψF : ∀ j, ψ.val (Fb j) = Fb j := by
    intro j
    rw [mul_apply_val, ← hF j, inv_apply_val]
  have hψ : ∀ X, ψ.val X = X := by
    intro X
    have e : ∀ j, isz (ψ.val X) (Fb j) = isz X (Fb j) := fun j => by
      conv_lhs => rw [← hψF j]
      exact isz_aut ψ X (Fb j)
    exact resolving _ _ (e 0) (e 1) (e 2) (e 3) (e 4)
  have hψ1 : ψ = 1 := Subtype.ext (Equiv.ext hψ)
  refine ⟨std0 (φ.val (Fb 0)) * π, ?_⟩
  rw [map_mul]
  have : φ1 = ind π := by
    have : ind π * ψ = φ1 := by simp only [ψ, mul_inv_cancel_left]
    rw [← this, hψ1, mul_one]
  calc φ = α * φ1 := by simp only [φ1, mul_inv_cancel_left]
    _ = _ := by rw [this]

/-! ### Edge systems as permutation-valued functions -/

/-- The data of an edge system, transported to `S₇`. -/
def Good (p : kneser73.edgeSet → Equiv.Perm (Fin 7)) : Prop :=
  (∀ e f, p (edgeImage kneser73 (ind (p f)) e) = p f * p e * (p f)⁻¹) ∧
  (∀ e, p e * p e = 1) ∧
  (∀ (e : kneser73.edgeSet) (A B : K), s(A, B) = e.val → indFun (p e) A = B)

lemma good_of_system (σ : IdxType kneser73 IndexKind.edge → GraphAut kneser73)
    (hσ : IsSystem kneser73 IndexKind.edge σ) : ∃ p, Good p := by
  choose p hp using fun e => aut_eq_ind (σ e)
  refine ⟨p, ?_, ?_, ?_⟩
  · intro e f
    have h := hσ.2 f e
    change σ (edgeImage kneser73 (σ f) e) * σ f = σ f * σ e at h
    simp only [hp] at h
    rw [← map_mul, ← map_mul] at h
    have h' := ind_injective h
    calc _ = p (edgeImage kneser73 (ind (p f)) e) * p f * (p f)⁻¹ := by group
      _ = _ := by rw [h']
  · intro e
    have h := (hσ.1 e).1
    rw [hp, ← map_mul, ← map_one ind] at h
    exact ind_injective h
  · intro e A B hs
    have h := ((hσ.1 e).2.2 A B hs).1
    rw [hp] at h
    exact h

lemma edgeImage_val (f : GraphAut kneser73) (e : kneser73.edgeSet) :
    (edgeImage kneser73 f e).val = Sym2.map f.val e.val := rfl

lemma edgeImage_mul (f g : GraphAut kneser73) (e : kneser73.edgeSet) :
    edgeImage kneser73 (f * g) e = edgeImage kneser73 f (edgeImage kneser73 g e) := by
  apply Subtype.ext
  simp only [edgeImage_val, Sym2.map_map]
  rfl

lemma good_conj (τ : Equiv.Perm (Fin 7)) {p : kneser73.edgeSet → Equiv.Perm (Fin 7)}
    (hp : Good p) : Good (fun e => τ * p (edgeImage kneser73 (ind τ⁻¹) e) * τ⁻¹) := by
  obtain ⟨hL, hI, hE⟩ := hp
  refine ⟨?_, ?_, ?_⟩
  · intro e f
    show τ * p (edgeImage kneser73 (ind τ⁻¹) (edgeImage kneser73
      (ind (τ * p (edgeImage kneser73 (ind τ⁻¹) f) * τ⁻¹)) e)) * τ⁻¹ = _
    rw [← edgeImage_mul, ← map_mul, show τ⁻¹ * (τ * p (edgeImage kneser73 (ind τ⁻¹) f) * τ⁻¹) =
      p (edgeImage kneser73 (ind τ⁻¹) f) * τ⁻¹ by group, map_mul, edgeImage_mul, hL]
    group
  · intro e
    show τ * p (edgeImage kneser73 (ind τ⁻¹) e) * τ⁻¹ *
      (τ * p (edgeImage kneser73 (ind τ⁻¹) e) * τ⁻¹) = 1
    rw [show τ * p (edgeImage kneser73 (ind τ⁻¹) e) * τ⁻¹ *
      (τ * p (edgeImage kneser73 (ind τ⁻¹) e) * τ⁻¹) =
      τ * (p (edgeImage kneser73 (ind τ⁻¹) e) * p (edgeImage kneser73 (ind τ⁻¹) e)) * τ⁻¹ by group,
      hI]
    group
  · intro e A B hs
    simp only
    have hs' : s(indFun τ⁻¹ A, indFun τ⁻¹ B) = (edgeImage kneser73 (ind τ⁻¹) e).val := by
      rw [edgeImage_val, ← hs, Sym2.map_mk]
      rfl
    rw [indFun_mul, indFun_mul, hE _ _ _ hs', ← indFun_mul, mul_inv_cancel, indFun_one]

lemma ext7 (π Q : Equiv.Perm (Fin 7)) (h0 : π 0 = Q 0) (h1 : π 1 = Q 1) (h2 : π 2 = Q 2)
    (h3 : π 3 = Q 3) (h4 : π 4 = Q 4) (h5 : π 5 = Q 5) (h6 : π 6 = Q 6) : π = Q := by
  refine Equiv.ext fun i => ?_
  fin_cases i
  exacts [h0, h1, h2, h3, h4, h5, h6]

/-! ### Named edges -/

def e012_345 : kneser73.edgeSet := ⟨s(⟨{0, 1, 2}, by decide⟩, ⟨{3, 4, 5}, by decide⟩), by show Disjoint _ _; decide⟩
def e012_346 : kneser73.edgeSet := ⟨s(⟨{0, 1, 2}, by decide⟩, ⟨{3, 4, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e012_356 : kneser73.edgeSet := ⟨s(⟨{0, 1, 2}, by decide⟩, ⟨{3, 5, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e012_456 : kneser73.edgeSet := ⟨s(⟨{0, 1, 2}, by decide⟩, ⟨{4, 5, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e013_245 : kneser73.edgeSet := ⟨s(⟨{0, 1, 3}, by decide⟩, ⟨{2, 4, 5}, by decide⟩), by show Disjoint _ _; decide⟩
def e013_246 : kneser73.edgeSet := ⟨s(⟨{0, 1, 3}, by decide⟩, ⟨{2, 4, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e013_256 : kneser73.edgeSet := ⟨s(⟨{0, 1, 3}, by decide⟩, ⟨{2, 5, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e014_236 : kneser73.edgeSet := ⟨s(⟨{0, 1, 4}, by decide⟩, ⟨{2, 3, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e014_256 : kneser73.edgeSet := ⟨s(⟨{0, 1, 4}, by decide⟩, ⟨{2, 5, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e014_356 : kneser73.edgeSet := ⟨s(⟨{0, 1, 4}, by decide⟩, ⟨{3, 5, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e015_234 : kneser73.edgeSet := ⟨s(⟨{0, 1, 5}, by decide⟩, ⟨{2, 3, 4}, by decide⟩), by show Disjoint _ _; decide⟩
def e015_236 : kneser73.edgeSet := ⟨s(⟨{0, 1, 5}, by decide⟩, ⟨{2, 3, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e016_234 : kneser73.edgeSet := ⟨s(⟨{0, 1, 6}, by decide⟩, ⟨{2, 3, 4}, by decide⟩), by show Disjoint _ _; decide⟩
def e016_235 : kneser73.edgeSet := ⟨s(⟨{0, 1, 6}, by decide⟩, ⟨{2, 3, 5}, by decide⟩), by show Disjoint _ _; decide⟩
def e016_245 : kneser73.edgeSet := ⟨s(⟨{0, 1, 6}, by decide⟩, ⟨{2, 4, 5}, by decide⟩), by show Disjoint _ _; decide⟩
def e016_345 : kneser73.edgeSet := ⟨s(⟨{0, 1, 6}, by decide⟩, ⟨{3, 4, 5}, by decide⟩), by show Disjoint _ _; decide⟩
def e023_156 : kneser73.edgeSet := ⟨s(⟨{0, 2, 3}, by decide⟩, ⟨{1, 5, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e023_456 : kneser73.edgeSet := ⟨s(⟨{0, 2, 3}, by decide⟩, ⟨{4, 5, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e024_135 : kneser73.edgeSet := ⟨s(⟨{0, 2, 4}, by decide⟩, ⟨{1, 3, 5}, by decide⟩), by show Disjoint _ _; decide⟩
def e024_136 : kneser73.edgeSet := ⟨s(⟨{0, 2, 4}, by decide⟩, ⟨{1, 3, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e024_156 : kneser73.edgeSet := ⟨s(⟨{0, 2, 4}, by decide⟩, ⟨{1, 5, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e024_356 : kneser73.edgeSet := ⟨s(⟨{0, 2, 4}, by decide⟩, ⟨{3, 5, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e025_134 : kneser73.edgeSet := ⟨s(⟨{0, 2, 5}, by decide⟩, ⟨{1, 3, 4}, by decide⟩), by show Disjoint _ _; decide⟩
def e025_146 : kneser73.edgeSet := ⟨s(⟨{0, 2, 5}, by decide⟩, ⟨{1, 4, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e025_346 : kneser73.edgeSet := ⟨s(⟨{0, 2, 5}, by decide⟩, ⟨{3, 4, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e026_135 : kneser73.edgeSet := ⟨s(⟨{0, 2, 6}, by decide⟩, ⟨{1, 3, 5}, by decide⟩), by show Disjoint _ _; decide⟩
def e026_345 : kneser73.edgeSet := ⟨s(⟨{0, 2, 6}, by decide⟩, ⟨{3, 4, 5}, by decide⟩), by show Disjoint _ _; decide⟩
def e034_125 : kneser73.edgeSet := ⟨s(⟨{0, 3, 4}, by decide⟩, ⟨{1, 2, 5}, by decide⟩), by show Disjoint _ _; decide⟩
def e034_156 : kneser73.edgeSet := ⟨s(⟨{0, 3, 4}, by decide⟩, ⟨{1, 5, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e034_256 : kneser73.edgeSet := ⟨s(⟨{0, 3, 4}, by decide⟩, ⟨{2, 5, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e035_126 : kneser73.edgeSet := ⟨s(⟨{0, 3, 5}, by decide⟩, ⟨{1, 2, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e035_246 : kneser73.edgeSet := ⟨s(⟨{0, 3, 5}, by decide⟩, ⟨{2, 4, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e036_125 : kneser73.edgeSet := ⟨s(⟨{0, 3, 6}, by decide⟩, ⟨{1, 2, 5}, by decide⟩), by show Disjoint _ _; decide⟩
def e036_245 : kneser73.edgeSet := ⟨s(⟨{0, 3, 6}, by decide⟩, ⟨{2, 4, 5}, by decide⟩), by show Disjoint _ _; decide⟩
def e045_126 : kneser73.edgeSet := ⟨s(⟨{0, 4, 5}, by decide⟩, ⟨{1, 2, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e045_236 : kneser73.edgeSet := ⟨s(⟨{0, 4, 5}, by decide⟩, ⟨{2, 3, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e046_125 : kneser73.edgeSet := ⟨s(⟨{0, 4, 6}, by decide⟩, ⟨{1, 2, 5}, by decide⟩), by show Disjoint _ _; decide⟩
def e046_235 : kneser73.edgeSet := ⟨s(⟨{0, 4, 6}, by decide⟩, ⟨{2, 3, 5}, by decide⟩), by show Disjoint _ _; decide⟩
def e056_123 : kneser73.edgeSet := ⟨s(⟨{0, 5, 6}, by decide⟩, ⟨{1, 2, 3}, by decide⟩), by show Disjoint _ _; decide⟩
def e056_124 : kneser73.edgeSet := ⟨s(⟨{0, 5, 6}, by decide⟩, ⟨{1, 2, 4}, by decide⟩), by show Disjoint _ _; decide⟩
def e056_134 : kneser73.edgeSet := ⟨s(⟨{0, 5, 6}, by decide⟩, ⟨{1, 3, 4}, by decide⟩), by show Disjoint _ _; decide⟩
def e056_234 : kneser73.edgeSet := ⟨s(⟨{0, 5, 6}, by decide⟩, ⟨{2, 3, 4}, by decide⟩), by show Disjoint _ _; decide⟩
def e123_456 : kneser73.edgeSet := ⟨s(⟨{1, 2, 3}, by decide⟩, ⟨{4, 5, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e124_356 : kneser73.edgeSet := ⟨s(⟨{1, 2, 4}, by decide⟩, ⟨{3, 5, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e125_346 : kneser73.edgeSet := ⟨s(⟨{1, 2, 5}, by decide⟩, ⟨{3, 4, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e126_345 : kneser73.edgeSet := ⟨s(⟨{1, 2, 6}, by decide⟩, ⟨{3, 4, 5}, by decide⟩), by show Disjoint _ _; decide⟩
def e134_256 : kneser73.edgeSet := ⟨s(⟨{1, 3, 4}, by decide⟩, ⟨{2, 5, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e135_246 : kneser73.edgeSet := ⟨s(⟨{1, 3, 5}, by decide⟩, ⟨{2, 4, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e136_245 : kneser73.edgeSet := ⟨s(⟨{1, 3, 6}, by decide⟩, ⟨{2, 4, 5}, by decide⟩), by show Disjoint _ _; decide⟩
def e145_236 : kneser73.edgeSet := ⟨s(⟨{1, 4, 5}, by decide⟩, ⟨{2, 3, 6}, by decide⟩), by show Disjoint _ _; decide⟩
def e156_234 : kneser73.edgeSet := ⟨s(⟨{1, 5, 6}, by decide⟩, ⟨{2, 3, 4}, by decide⟩), by show Disjoint _ _; decide⟩

/-! ### Classification of edge involutions -/

lemma cls_e012_345 (π : Equiv.Perm (Fin 7)) (h2 : π * π = 1)
    (hA : indFun π ⟨{0, 1, 2}, by decide⟩ = ⟨{3, 4, 5}, by decide⟩) (hB : indFun π ⟨{3, 4, 5}, by decide⟩ = ⟨{0, 1, 2}, by decide⟩) :
    π = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5) ∨ π = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (2 : Fin 7) 4) ∨ π = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 5) ∨ π = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (2 : Fin 7) 3) ∨ π = (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 4) ∨ π = (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3) := by
  have hi : ∀ x, π (π x) = x := fun x => by
    have := congrArg (fun g : Equiv.Perm (Fin 7) => g x) h2
    simpa [Equiv.Perm.mul_apply] using this
  have mA : ∀ x ∈ (⟨{0, 1, 2}, by decide⟩ : K).1, π x ∈ (⟨{3, 4, 5}, by decide⟩ : K).1 := fun x hx => by
    rw [← hA]; exact Finset.mem_map_of_mem π.toEmbedding hx
  have mB : ∀ x ∈ (⟨{3, 4, 5}, by decide⟩ : K).1, π x ∈ (⟨{0, 1, 2}, by decide⟩ : K).1 := fun x hx => by
    rw [← hB]; exact Finset.mem_map_of_mem π.toEmbedding hx
  have v0 : π 0 = 3 ∨ π 0 = 4 ∨ π 0 = 5 := by
    have h := mA 0 (by decide)
    generalize π 0 = y at h ⊢
    revert y; decide
  have v1 : π 1 = 3 ∨ π 1 = 4 ∨ π 1 = 5 := by
    have h := mA 1 (by decide)
    generalize π 1 = y at h ⊢
    revert y; decide
  have v2 : π 2 = 3 ∨ π 2 = 4 ∨ π 2 = 5 := by
    have h := mA 2 (by decide)
    generalize π 2 = y at h ⊢
    revert y; decide
  have hc : π 6 = 6 := by
    have hnA : π 6 ∉ (⟨{0, 1, 2}, by decide⟩ : K).1 := fun h => absurd (hi 6 ▸ mA _ h) (by decide)
    have hnB : π 6 ∉ (⟨{3, 4, 5}, by decide⟩ : K).1 := fun h => absurd (hi 6 ▸ mB _ h) (by decide)
    generalize π 6 = y at hnA hnB ⊢
    revert y; decide
  rcases v0 with h0 | h0 | h0 <;> rcases v1 with h1 | h1 | h1 <;> rcases v2 with h2' | h2' | h2'
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 2
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (h2'.trans (by decide)) (g0.trans (by decide)) (g1.trans (by decide)) (g2.trans (by decide)) (hc.trans (by decide))))
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 2
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (h2'.trans (by decide)) (g0.trans (by decide)) (g2.trans (by decide)) (g1.trans (by decide)) (hc.trans (by decide)))))
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 2
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (h2'.trans (by decide)) (g1.trans (by decide)) (g0.trans (by decide)) (g2.trans (by decide)) (hc.trans (by decide))))))
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 2
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (h2'.trans (by decide)) (g2.trans (by decide)) (g0.trans (by decide)) (g1.trans (by decide)) (hc.trans (by decide)))))))
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 2
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (h2'.trans (by decide)) (g1.trans (by decide)) (g2.trans (by decide)) (g0.trans (by decide)) (hc.trans (by decide))))))))
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 2
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (h2'.trans (by decide)) (g2.trans (by decide)) (g1.trans (by decide)) (g0.trans (by decide)) (hc.trans (by decide))))))))
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)

lemma cls_e015_234 (π : Equiv.Perm (Fin 7)) (h2 : π * π = 1)
    (hA : indFun π ⟨{0, 1, 5}, by decide⟩ = ⟨{2, 3, 4}, by decide⟩) (hB : indFun π ⟨{2, 3, 4}, by decide⟩ = ⟨{0, 1, 5}, by decide⟩) :
    π = (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (4 : Fin 7) 5) ∨ π = (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5) ∨ π = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (4 : Fin 7) 5) ∨ π = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5) ∨ π = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 5) ∨ π = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 5) := by
  have hi : ∀ x, π (π x) = x := fun x => by
    have := congrArg (fun g : Equiv.Perm (Fin 7) => g x) h2
    simpa [Equiv.Perm.mul_apply] using this
  have mA : ∀ x ∈ (⟨{0, 1, 5}, by decide⟩ : K).1, π x ∈ (⟨{2, 3, 4}, by decide⟩ : K).1 := fun x hx => by
    rw [← hA]; exact Finset.mem_map_of_mem π.toEmbedding hx
  have mB : ∀ x ∈ (⟨{2, 3, 4}, by decide⟩ : K).1, π x ∈ (⟨{0, 1, 5}, by decide⟩ : K).1 := fun x hx => by
    rw [← hB]; exact Finset.mem_map_of_mem π.toEmbedding hx
  have v0 : π 0 = 2 ∨ π 0 = 3 ∨ π 0 = 4 := by
    have h := mA 0 (by decide)
    generalize π 0 = y at h ⊢
    revert y; decide
  have v1 : π 1 = 2 ∨ π 1 = 3 ∨ π 1 = 4 := by
    have h := mA 1 (by decide)
    generalize π 1 = y at h ⊢
    revert y; decide
  have v2 : π 5 = 2 ∨ π 5 = 3 ∨ π 5 = 4 := by
    have h := mA 5 (by decide)
    generalize π 5 = y at h ⊢
    revert y; decide
  have hc : π 6 = 6 := by
    have hnA : π 6 ∉ (⟨{0, 1, 5}, by decide⟩ : K).1 := fun h => absurd (hi 6 ▸ mA _ h) (by decide)
    have hnB : π 6 ∉ (⟨{2, 3, 4}, by decide⟩ : K).1 := fun h => absurd (hi 6 ▸ mB _ h) (by decide)
    generalize π 6 = y at hnA hnB ⊢
    revert y; decide
  rcases v0 with h0 | h0 | h0 <;> rcases v1 with h1 | h1 | h1 <;> rcases v2 with h2' | h2' | h2'
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 5
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g0.trans (by decide)) (g1.trans (by decide)) (g2.trans (by decide)) (h2'.trans (by decide)) (hc.trans (by decide))))
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 5
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g0.trans (by decide)) (g2.trans (by decide)) (g1.trans (by decide)) (h2'.trans (by decide)) (hc.trans (by decide)))))
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 5
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g1.trans (by decide)) (g0.trans (by decide)) (g2.trans (by decide)) (h2'.trans (by decide)) (hc.trans (by decide))))))
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 5
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g2.trans (by decide)) (g0.trans (by decide)) (g1.trans (by decide)) (h2'.trans (by decide)) (hc.trans (by decide)))))))
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 5
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g1.trans (by decide)) (g2.trans (by decide)) (g0.trans (by decide)) (h2'.trans (by decide)) (hc.trans (by decide))))))))
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 5
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g2.trans (by decide)) (g1.trans (by decide)) (g0.trans (by decide)) (h2'.trans (by decide)) (hc.trans (by decide))))))))
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)

lemma cls_e014_236 (π : Equiv.Perm (Fin 7)) (h2 : π * π = 1)
    (hA : indFun π ⟨{0, 1, 4}, by decide⟩ = ⟨{2, 3, 6}, by decide⟩) (hB : indFun π ⟨{2, 3, 6}, by decide⟩ = ⟨{0, 1, 4}, by decide⟩) :
    π = (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (4 : Fin 7) 6) ∨ π = (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (3 : Fin 7) 4) ∨ π = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (4 : Fin 7) 6) ∨ π = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 4) ∨ π = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 4) ∨ π = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 4) := by
  have hi : ∀ x, π (π x) = x := fun x => by
    have := congrArg (fun g : Equiv.Perm (Fin 7) => g x) h2
    simpa [Equiv.Perm.mul_apply] using this
  have mA : ∀ x ∈ (⟨{0, 1, 4}, by decide⟩ : K).1, π x ∈ (⟨{2, 3, 6}, by decide⟩ : K).1 := fun x hx => by
    rw [← hA]; exact Finset.mem_map_of_mem π.toEmbedding hx
  have mB : ∀ x ∈ (⟨{2, 3, 6}, by decide⟩ : K).1, π x ∈ (⟨{0, 1, 4}, by decide⟩ : K).1 := fun x hx => by
    rw [← hB]; exact Finset.mem_map_of_mem π.toEmbedding hx
  have v0 : π 0 = 2 ∨ π 0 = 3 ∨ π 0 = 6 := by
    have h := mA 0 (by decide)
    generalize π 0 = y at h ⊢
    revert y; decide
  have v1 : π 1 = 2 ∨ π 1 = 3 ∨ π 1 = 6 := by
    have h := mA 1 (by decide)
    generalize π 1 = y at h ⊢
    revert y; decide
  have v2 : π 4 = 2 ∨ π 4 = 3 ∨ π 4 = 6 := by
    have h := mA 4 (by decide)
    generalize π 4 = y at h ⊢
    revert y; decide
  have hc : π 5 = 5 := by
    have hnA : π 5 ∉ (⟨{0, 1, 4}, by decide⟩ : K).1 := fun h => absurd (hi 5 ▸ mA _ h) (by decide)
    have hnB : π 5 ∉ (⟨{2, 3, 6}, by decide⟩ : K).1 := fun h => absurd (hi 5 ▸ mB _ h) (by decide)
    generalize π 5 = y at hnA hnB ⊢
    revert y; decide
  rcases v0 with h0 | h0 | h0 <;> rcases v1 with h1 | h1 | h1 <;> rcases v2 with h2' | h2' | h2'
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 4
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g0.trans (by decide)) (g1.trans (by decide)) (h2'.trans (by decide)) (hc.trans (by decide)) (g2.trans (by decide))))
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 4
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g0.trans (by decide)) (g2.trans (by decide)) (h2'.trans (by decide)) (hc.trans (by decide)) (g1.trans (by decide)))))
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 4
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g1.trans (by decide)) (g0.trans (by decide)) (h2'.trans (by decide)) (hc.trans (by decide)) (g2.trans (by decide))))))
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 4
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g2.trans (by decide)) (g0.trans (by decide)) (h2'.trans (by decide)) (hc.trans (by decide)) (g1.trans (by decide)))))))
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 4
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g1.trans (by decide)) (g2.trans (by decide)) (h2'.trans (by decide)) (hc.trans (by decide)) (g0.trans (by decide))))))))
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 4
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g2.trans (by decide)) (g1.trans (by decide)) (h2'.trans (by decide)) (hc.trans (by decide)) (g0.trans (by decide))))))))
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)

lemma cls_e013_246 (π : Equiv.Perm (Fin 7)) (h2 : π * π = 1)
    (hA : indFun π ⟨{0, 1, 3}, by decide⟩ = ⟨{2, 4, 6}, by decide⟩) (hB : indFun π ⟨{2, 4, 6}, by decide⟩ = ⟨{0, 1, 3}, by decide⟩) :
    π = (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 6) ∨ π = (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (3 : Fin 7) 4) ∨ π = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 6) ∨ π = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 3) ∨ π = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 4) ∨ π = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3) := by
  have hi : ∀ x, π (π x) = x := fun x => by
    have := congrArg (fun g : Equiv.Perm (Fin 7) => g x) h2
    simpa [Equiv.Perm.mul_apply] using this
  have mA : ∀ x ∈ (⟨{0, 1, 3}, by decide⟩ : K).1, π x ∈ (⟨{2, 4, 6}, by decide⟩ : K).1 := fun x hx => by
    rw [← hA]; exact Finset.mem_map_of_mem π.toEmbedding hx
  have mB : ∀ x ∈ (⟨{2, 4, 6}, by decide⟩ : K).1, π x ∈ (⟨{0, 1, 3}, by decide⟩ : K).1 := fun x hx => by
    rw [← hB]; exact Finset.mem_map_of_mem π.toEmbedding hx
  have v0 : π 0 = 2 ∨ π 0 = 4 ∨ π 0 = 6 := by
    have h := mA 0 (by decide)
    generalize π 0 = y at h ⊢
    revert y; decide
  have v1 : π 1 = 2 ∨ π 1 = 4 ∨ π 1 = 6 := by
    have h := mA 1 (by decide)
    generalize π 1 = y at h ⊢
    revert y; decide
  have v2 : π 3 = 2 ∨ π 3 = 4 ∨ π 3 = 6 := by
    have h := mA 3 (by decide)
    generalize π 3 = y at h ⊢
    revert y; decide
  have hc : π 5 = 5 := by
    have hnA : π 5 ∉ (⟨{0, 1, 3}, by decide⟩ : K).1 := fun h => absurd (hi 5 ▸ mA _ h) (by decide)
    have hnB : π 5 ∉ (⟨{2, 4, 6}, by decide⟩ : K).1 := fun h => absurd (hi 5 ▸ mB _ h) (by decide)
    generalize π 5 = y at hnA hnB ⊢
    revert y; decide
  rcases v0 with h0 | h0 | h0 <;> rcases v1 with h1 | h1 | h1 <;> rcases v2 with h2' | h2' | h2'
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 3
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g0.trans (by decide)) (h2'.trans (by decide)) (g1.trans (by decide)) (hc.trans (by decide)) (g2.trans (by decide))))
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 3
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g0.trans (by decide)) (h2'.trans (by decide)) (g2.trans (by decide)) (hc.trans (by decide)) (g1.trans (by decide)))))
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 3
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g1.trans (by decide)) (h2'.trans (by decide)) (g0.trans (by decide)) (hc.trans (by decide)) (g2.trans (by decide))))))
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 3
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g2.trans (by decide)) (h2'.trans (by decide)) (g0.trans (by decide)) (hc.trans (by decide)) (g1.trans (by decide)))))))
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 3
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g1.trans (by decide)) (h2'.trans (by decide)) (g2.trans (by decide)) (hc.trans (by decide)) (g0.trans (by decide))))))))
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 3
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g2.trans (by decide)) (h2'.trans (by decide)) (g1.trans (by decide)) (hc.trans (by decide)) (g0.trans (by decide))))))))
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)

lemma cls_e013_245 (π : Equiv.Perm (Fin 7)) (h2 : π * π = 1)
    (hA : indFun π ⟨{0, 1, 3}, by decide⟩ = ⟨{2, 4, 5}, by decide⟩) (hB : indFun π ⟨{2, 4, 5}, by decide⟩ = ⟨{0, 1, 3}, by decide⟩) :
    π = (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5) ∨ π = (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 4) ∨ π = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 5) ∨ π = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (2 : Fin 7) 3) ∨ π = (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 4) ∨ π = (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3) := by
  have hi : ∀ x, π (π x) = x := fun x => by
    have := congrArg (fun g : Equiv.Perm (Fin 7) => g x) h2
    simpa [Equiv.Perm.mul_apply] using this
  have mA : ∀ x ∈ (⟨{0, 1, 3}, by decide⟩ : K).1, π x ∈ (⟨{2, 4, 5}, by decide⟩ : K).1 := fun x hx => by
    rw [← hA]; exact Finset.mem_map_of_mem π.toEmbedding hx
  have mB : ∀ x ∈ (⟨{2, 4, 5}, by decide⟩ : K).1, π x ∈ (⟨{0, 1, 3}, by decide⟩ : K).1 := fun x hx => by
    rw [← hB]; exact Finset.mem_map_of_mem π.toEmbedding hx
  have v0 : π 0 = 2 ∨ π 0 = 4 ∨ π 0 = 5 := by
    have h := mA 0 (by decide)
    generalize π 0 = y at h ⊢
    revert y; decide
  have v1 : π 1 = 2 ∨ π 1 = 4 ∨ π 1 = 5 := by
    have h := mA 1 (by decide)
    generalize π 1 = y at h ⊢
    revert y; decide
  have v2 : π 3 = 2 ∨ π 3 = 4 ∨ π 3 = 5 := by
    have h := mA 3 (by decide)
    generalize π 3 = y at h ⊢
    revert y; decide
  have hc : π 6 = 6 := by
    have hnA : π 6 ∉ (⟨{0, 1, 3}, by decide⟩ : K).1 := fun h => absurd (hi 6 ▸ mA _ h) (by decide)
    have hnB : π 6 ∉ (⟨{2, 4, 5}, by decide⟩ : K).1 := fun h => absurd (hi 6 ▸ mB _ h) (by decide)
    generalize π 6 = y at hnA hnB ⊢
    revert y; decide
  rcases v0 with h0 | h0 | h0 <;> rcases v1 with h1 | h1 | h1 <;> rcases v2 with h2' | h2' | h2'
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 3
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g0.trans (by decide)) (h2'.trans (by decide)) (g1.trans (by decide)) (g2.trans (by decide)) (hc.trans (by decide))))
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 3
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g0.trans (by decide)) (h2'.trans (by decide)) (g2.trans (by decide)) (g1.trans (by decide)) (hc.trans (by decide)))))
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 3
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g1.trans (by decide)) (h2'.trans (by decide)) (g0.trans (by decide)) (g2.trans (by decide)) (hc.trans (by decide))))))
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 3
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g2.trans (by decide)) (h2'.trans (by decide)) (g0.trans (by decide)) (g1.trans (by decide)) (hc.trans (by decide)))))))
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 3
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g1.trans (by decide)) (h2'.trans (by decide)) (g2.trans (by decide)) (g0.trans (by decide)) (hc.trans (by decide))))))))
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 3
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (g2.trans (by decide)) (h2'.trans (by decide)) (g1.trans (by decide)) (g0.trans (by decide)) (hc.trans (by decide))))))))
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)

lemma cls_e012_346 (π : Equiv.Perm (Fin 7)) (h2 : π * π = 1)
    (hA : indFun π ⟨{0, 1, 2}, by decide⟩ = ⟨{3, 4, 6}, by decide⟩) (hB : indFun π ⟨{3, 4, 6}, by decide⟩ = ⟨{0, 1, 2}, by decide⟩) :
    π = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 6) ∨ π = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 4) ∨ π = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 6) ∨ π = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 3) ∨ π = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 4) ∨ π = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3) := by
  have hi : ∀ x, π (π x) = x := fun x => by
    have := congrArg (fun g : Equiv.Perm (Fin 7) => g x) h2
    simpa [Equiv.Perm.mul_apply] using this
  have mA : ∀ x ∈ (⟨{0, 1, 2}, by decide⟩ : K).1, π x ∈ (⟨{3, 4, 6}, by decide⟩ : K).1 := fun x hx => by
    rw [← hA]; exact Finset.mem_map_of_mem π.toEmbedding hx
  have mB : ∀ x ∈ (⟨{3, 4, 6}, by decide⟩ : K).1, π x ∈ (⟨{0, 1, 2}, by decide⟩ : K).1 := fun x hx => by
    rw [← hB]; exact Finset.mem_map_of_mem π.toEmbedding hx
  have v0 : π 0 = 3 ∨ π 0 = 4 ∨ π 0 = 6 := by
    have h := mA 0 (by decide)
    generalize π 0 = y at h ⊢
    revert y; decide
  have v1 : π 1 = 3 ∨ π 1 = 4 ∨ π 1 = 6 := by
    have h := mA 1 (by decide)
    generalize π 1 = y at h ⊢
    revert y; decide
  have v2 : π 2 = 3 ∨ π 2 = 4 ∨ π 2 = 6 := by
    have h := mA 2 (by decide)
    generalize π 2 = y at h ⊢
    revert y; decide
  have hc : π 5 = 5 := by
    have hnA : π 5 ∉ (⟨{0, 1, 2}, by decide⟩ : K).1 := fun h => absurd (hi 5 ▸ mA _ h) (by decide)
    have hnB : π 5 ∉ (⟨{3, 4, 6}, by decide⟩ : K).1 := fun h => absurd (hi 5 ▸ mB _ h) (by decide)
    generalize π 5 = y at hnA hnB ⊢
    revert y; decide
  rcases v0 with h0 | h0 | h0 <;> rcases v1 with h1 | h1 | h1 <;> rcases v2 with h2' | h2' | h2'
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 2
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (h2'.trans (by decide)) (g0.trans (by decide)) (g1.trans (by decide)) (hc.trans (by decide)) (g2.trans (by decide))))
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 2
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (h2'.trans (by decide)) (g0.trans (by decide)) (g2.trans (by decide)) (hc.trans (by decide)) (g1.trans (by decide)))))
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 2
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (h2'.trans (by decide)) (g1.trans (by decide)) (g0.trans (by decide)) (hc.trans (by decide)) (g2.trans (by decide))))))
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 2
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (h2'.trans (by decide)) (g2.trans (by decide)) (g0.trans (by decide)) (hc.trans (by decide)) (g1.trans (by decide)))))))
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 2
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (h2'.trans (by decide)) (g1.trans (by decide)) (g2.trans (by decide)) (hc.trans (by decide)) (g0.trans (by decide))))))))
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 2
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (h2'.trans (by decide)) (g2.trans (by decide)) (g1.trans (by decide)) (hc.trans (by decide)) (g0.trans (by decide))))))))
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)

lemma cls_e012_356 (π : Equiv.Perm (Fin 7)) (h2 : π * π = 1)
    (hA : indFun π ⟨{0, 1, 2}, by decide⟩ = ⟨{3, 5, 6}, by decide⟩) (hB : indFun π ⟨{3, 5, 6}, by decide⟩ = ⟨{0, 1, 2}, by decide⟩) :
    π = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (2 : Fin 7) 6) ∨ π = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 5) ∨ π = (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 6) ∨ π = (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 3) ∨ π = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 5) ∨ π = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (2 : Fin 7) 3) := by
  have hi : ∀ x, π (π x) = x := fun x => by
    have := congrArg (fun g : Equiv.Perm (Fin 7) => g x) h2
    simpa [Equiv.Perm.mul_apply] using this
  have mA : ∀ x ∈ (⟨{0, 1, 2}, by decide⟩ : K).1, π x ∈ (⟨{3, 5, 6}, by decide⟩ : K).1 := fun x hx => by
    rw [← hA]; exact Finset.mem_map_of_mem π.toEmbedding hx
  have mB : ∀ x ∈ (⟨{3, 5, 6}, by decide⟩ : K).1, π x ∈ (⟨{0, 1, 2}, by decide⟩ : K).1 := fun x hx => by
    rw [← hB]; exact Finset.mem_map_of_mem π.toEmbedding hx
  have v0 : π 0 = 3 ∨ π 0 = 5 ∨ π 0 = 6 := by
    have h := mA 0 (by decide)
    generalize π 0 = y at h ⊢
    revert y; decide
  have v1 : π 1 = 3 ∨ π 1 = 5 ∨ π 1 = 6 := by
    have h := mA 1 (by decide)
    generalize π 1 = y at h ⊢
    revert y; decide
  have v2 : π 2 = 3 ∨ π 2 = 5 ∨ π 2 = 6 := by
    have h := mA 2 (by decide)
    generalize π 2 = y at h ⊢
    revert y; decide
  have hc : π 4 = 4 := by
    have hnA : π 4 ∉ (⟨{0, 1, 2}, by decide⟩ : K).1 := fun h => absurd (hi 4 ▸ mA _ h) (by decide)
    have hnB : π 4 ∉ (⟨{3, 5, 6}, by decide⟩ : K).1 := fun h => absurd (hi 4 ▸ mB _ h) (by decide)
    generalize π 4 = y at hnA hnB ⊢
    revert y; decide
  rcases v0 with h0 | h0 | h0 <;> rcases v1 with h1 | h1 | h1 <;> rcases v2 with h2' | h2' | h2'
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 2
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (h2'.trans (by decide)) (g0.trans (by decide)) (hc.trans (by decide)) (g1.trans (by decide)) (g2.trans (by decide))))
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 2
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (h2'.trans (by decide)) (g0.trans (by decide)) (hc.trans (by decide)) (g2.trans (by decide)) (g1.trans (by decide)))))
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 2
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (h2'.trans (by decide)) (g1.trans (by decide)) (hc.trans (by decide)) (g0.trans (by decide)) (g2.trans (by decide))))))
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 2
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (h2'.trans (by decide)) (g2.trans (by decide)) (hc.trans (by decide)) (g0.trans (by decide)) (g1.trans (by decide)))))))
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 2
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (h2'.trans (by decide)) (g1.trans (by decide)) (hc.trans (by decide)) (g2.trans (by decide)) (g0.trans (by decide))))))))
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · have g0 := hi 0; have g1 := hi 1; have g2 := hi 2
    rw [h0] at g0; rw [h1] at g1; rw [h2'] at g2
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ext7 _ _ (h0.trans (by decide)) (h1.trans (by decide)) (h2'.trans (by decide)) (g2.trans (by decide)) (hc.trans (by decide)) (g1.trans (by decide)) (g0.trans (by decide))))))))
  · exact absurd (π.injective (h1.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h2'.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)

/-! ### The generated case analysis -/

set_option maxHeartbeats 0 in
lemma core (p : kneser73.edgeSet → Equiv.Perm (Fin 7)) (hG : Good p)
    (h0 : p e012_345 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) : False := by
  obtain ⟨hL, hI, hE⟩ := hG
  rcases cls_e015_234 (p e015_234) (hI _) (hE _ _ _ rfl) (hE _ _ _ (Sym2.eq_swap)) with cr_0 | cr_1 | cr_2 | cr_3 | cr_4 | cr_5
  · -- branch
    have h := hL e015_234 e012_345
    rw [h0] at h; rw [cr_0] at h
    rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e015_234 = e015_234 from by decide, cr_0] at h
    exact absurd h (by decide)
  · -- branch
    rcases cls_e014_236 (p e014_236) (hI _) (hE _ _ _ rfl) (hE _ _ _ (Sym2.eq_swap)) with cr_1_0 | cr_1_1 | cr_1_2 | cr_1_3 | cr_1_4 | cr_1_5
    · -- branch
      have dr_1_0_0 : p e023_156 = (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 6) := by
        have h := hL e012_345 e014_236
        rw [cr_1_0] at h; rw [h0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (4 : Fin 7) 6)) e012_345 = e023_156 from by decide] at h
        rw [h]; decide
      have dr_1_0_1 : p e016_235 = (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 6) := by
        have h := hL e015_234 e014_236
        rw [cr_1_0] at h; rw [cr_1] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (4 : Fin 7) 6)) e015_234 = e016_235 from by decide] at h
        rw [h]; decide
      have dr_1_0_2 : p e025_346 = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5) := by
        have h := hL e016_235 e012_345
        rw [h0] at h; rw [dr_1_0_1] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e016_235 = e025_346 from by decide] at h
        rw [h]; decide
      have h := hL e023_156 e015_234
      rw [cr_1] at h; rw [dr_1_0_0] at h
      rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5)) e023_156 = e025_346 from by decide, dr_1_0_2] at h
      exact absurd h (by decide)
    · -- branch
      have dr_1_1_0 : p e056_124 = (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (4 : Fin 7) 6) := by
        have h := hL e014_236 e015_234
        rw [cr_1] at h; rw [cr_1_1] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5)) e014_236 = e056_124 from by decide] at h
        rw [h]; decide
      have dr_1_1_1 : p e056_134 = (Equiv.swap (0 : Fin 7) 1 * Equiv.swap (3 : Fin 7) 5 * Equiv.swap (4 : Fin 7) 6) := by
        have h := hL e014_236 e012_345
        rw [h0] at h; rw [cr_1_1] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e014_236 = e056_134 from by decide] at h
        rw [h]; decide
      have dr_1_1_2 : p e026_345 = (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (2 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 6) := by
        have h := hL e012_345 e014_236
        rw [cr_1_1] at h; rw [h0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (3 : Fin 7) 4)) e012_345 = e026_345 from by decide] at h
        rw [h]; decide
      have dr_1_1_3 : p e124_356 = (Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (4 : Fin 7) 5) := by
        have h := hL e026_345 e056_134
        rw [dr_1_1_1] at h; rw [dr_1_1_2] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 1 * Equiv.swap (3 : Fin 7) 5 * Equiv.swap (4 : Fin 7) 6)) e026_345 = e124_356 from by decide] at h
        rw [h]; decide
      have h := hL e056_134 e056_124
      rw [dr_1_1_0] at h; rw [dr_1_1_1] at h
      rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (4 : Fin 7) 6)) e056_134 = e124_356 from by decide, dr_1_1_3] at h
      exact absurd h (by decide)
    · -- branch
      have dr_1_2_0 : p e056_123 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (2 : Fin 7) 6) := by
        have h := hL e012_345 e014_236
        rw [cr_1_2] at h; rw [h0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (4 : Fin 7) 6)) e012_345 = e056_123 from by decide] at h
        rw [h]; decide
      have dr_1_2_1 : p e045_236 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 4 * Equiv.swap (5 : Fin 7) 6) := by
        have h := hL e056_123 e012_345
        rw [h0] at h; rw [dr_1_2_0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e056_123 = e045_236 from by decide] at h
        rw [h]; decide
      have h := hL e056_123 e015_234
      rw [cr_1] at h; rw [dr_1_2_0] at h
      rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5)) e056_123 = e045_236 from by decide, dr_1_2_1] at h
      exact absurd h (by decide)
    · -- branch
      have dr_1_3_0 : p e056_134 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (4 : Fin 7) 6) := by
        have h := hL e014_236 e012_345
        rw [h0] at h; rw [cr_1_3] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e014_236 = e056_134 from by decide] at h
        rw [h]; decide
      have dr_1_3_1 : p e024_356 = (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (3 : Fin 7) 4) := by
        have h := hL e015_234 e014_236
        rw [cr_1_3] at h; rw [cr_1] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 4)) e015_234 = e024_356 from by decide] at h
        rw [h]; decide
      have dr_1_3_2 : p e026_135 = (Equiv.swap (0 : Fin 7) 1 * Equiv.swap (2 : Fin 7) 3 * Equiv.swap (5 : Fin 7) 6) := by
        have h := hL e024_356 e012_345
        rw [h0] at h; rw [dr_1_3_1] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e024_356 = e026_135 from by decide] at h
        rw [h]; decide
      have h := hL e056_134 e014_236
      rw [cr_1_3] at h; rw [dr_1_3_0] at h
      rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 4)) e056_134 = e026_135 from by decide, dr_1_3_2] at h
      exact absurd h (by decide)
    · -- branch
      have dr_1_4_0 : p e056_134 = (Equiv.swap (0 : Fin 7) 1 * Equiv.swap (3 : Fin 7) 6 * Equiv.swap (4 : Fin 7) 5) := by
        have h := hL e014_236 e012_345
        rw [h0] at h; rw [cr_1_4] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e014_236 = e056_134 from by decide] at h
        rw [h]; decide
      have dr_1_4_1 : p e134_256 = (Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 3 * Equiv.swap (4 : Fin 7) 5) := by
        have h := hL e015_234 e014_236
        rw [cr_1_4] at h; rw [cr_1] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 4)) e015_234 = e134_256 from by decide] at h
        rw [h]; decide
      have dr_1_4_2 : p e056_234 = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (3 : Fin 7) 5) := by
        have h := hL e056_134 e014_236
        rw [cr_1_4] at h; rw [dr_1_4_0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 4)) e056_134 = e056_234 from by decide] at h
        rw [h]; decide
      have h := hL e134_256 e056_134
      rw [dr_1_4_0] at h; rw [dr_1_4_1] at h
      rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 1 * Equiv.swap (3 : Fin 7) 6 * Equiv.swap (4 : Fin 7) 5)) e134_256 = e056_234 from by decide, dr_1_4_2] at h
      exact absurd h (by decide)
    · -- branch
      have dr_1_5_0 : p e125_346 = (Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 3 * Equiv.swap (4 : Fin 7) 5) := by
        have h := hL e012_345 e014_236
        rw [cr_1_5] at h; rw [h0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 4)) e012_345 = e125_346 from by decide] at h
        rw [h]; decide
      have dr_1_5_1 : p e056_124 = (Equiv.swap (0 : Fin 7) 1 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (4 : Fin 7) 5) := by
        have h := hL e014_236 e015_234
        rw [cr_1] at h; rw [cr_1_5] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5)) e014_236 = e056_124 from by decide] at h
        rw [h]; decide
      have dr_1_5_2 : p e046_235 = (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 6 * Equiv.swap (4 : Fin 7) 5) := by
        have h := hL e125_346 e056_124
        rw [dr_1_5_1] at h; rw [dr_1_5_0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 1 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (4 : Fin 7) 5)) e125_346 = e046_235 from by decide] at h
        rw [h]; decide
      have h := hL e015_234 e125_346
      rw [dr_1_5_0] at h; rw [cr_1] at h
      rw [show edgeImage kneser73 (ind (Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 3 * Equiv.swap (4 : Fin 7) 5)) e015_234 = e046_235 from by decide, dr_1_5_2] at h
      exact absurd h (by decide)
  · -- branch
    rcases cls_e013_246 (p e013_246) (hI _) (hE _ _ _ rfl) (hE _ _ _ (Sym2.eq_swap)) with cr_2_0 | cr_2_1 | cr_2_2 | cr_2_3 | cr_2_4 | cr_2_5
    · -- branch
      have dr_2_0_0 : p e024_156 = (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 6) := by
        have h := hL e012_345 e013_246
        rw [cr_2_0] at h; rw [h0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 6)) e012_345 = e024_156 from by decide] at h
        rw [h]; decide
      have dr_2_0_1 : p e135_246 = (Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3 * Equiv.swap (5 : Fin 7) 6) := by
        have h := hL e024_156 e012_345
        rw [h0] at h; rw [dr_2_0_0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e024_156 = e135_246 from by decide] at h
        rw [h]; decide
      have h := hL e024_156 e015_234
      rw [cr_2] at h; rw [dr_2_0_0] at h
      rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (4 : Fin 7) 5)) e024_156 = e135_246 from by decide, dr_2_0_1] at h
      exact absurd h (by decide)
    · -- branch
      have dr_2_1_0 : p e034_156 = (Equiv.swap (0 : Fin 7) 1 * Equiv.swap (3 : Fin 7) 5 * Equiv.swap (4 : Fin 7) 6) := by
        have h := hL e013_246 e012_345
        rw [h0] at h; rw [cr_2_1] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e013_246 = e034_156 from by decide] at h
        rw [h]; decide
      have dr_2_1_1 : p e034_256 = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5) := by
        have h := hL e015_234 e013_246
        rw [cr_2_1] at h; rw [cr_2] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (3 : Fin 7) 4)) e015_234 = e034_256 from by decide] at h
        rw [h]; decide
      have dr_2_1_2 : p e156_234 = (Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (4 : Fin 7) 5) := by
        have h := hL e034_156 e013_246
        rw [cr_2_1] at h; rw [dr_2_1_0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (3 : Fin 7) 4)) e034_156 = e156_234 from by decide] at h
        rw [h]; decide
      have h := hL e034_256 e034_156
      rw [dr_2_1_0] at h; rw [dr_2_1_1] at h
      rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 1 * Equiv.swap (3 : Fin 7) 5 * Equiv.swap (4 : Fin 7) 6)) e034_256 = e156_234 from by decide, dr_2_1_2] at h
      exact absurd h (by decide)
    · -- branch
      have dr_2_2_0 : p e056_124 = (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (4 : Fin 7) 6) := by
        have h := hL e012_345 e013_246
        rw [cr_2_2] at h; rw [h0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 6)) e012_345 = e056_124 from by decide] at h
        rw [h]; decide
      have dr_2_2_1 : p e016_245 = (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (4 : Fin 7) 6) := by
        have h := hL e015_234 e013_246
        rw [cr_2_2] at h; rw [cr_2] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 6)) e015_234 = e016_245 from by decide] at h
        rw [h]; decide
      have dr_2_2_2 : p e125_346 = (Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 3 * Equiv.swap (4 : Fin 7) 5) := by
        have h := hL e016_245 e012_345
        rw [h0] at h; rw [dr_2_2_1] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e016_245 = e125_346 from by decide] at h
        rw [h]; decide
      have h := hL e056_124 e015_234
      rw [cr_2] at h; rw [dr_2_2_0] at h
      rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (4 : Fin 7) 5)) e056_124 = e125_346 from by decide, dr_2_2_2] at h
      exact absurd h (by decide)
    · -- branch
      have dr_2_3_0 : p e025_346 = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5) := by
        have h := hL e012_345 e013_246
        rw [cr_2_3] at h; rw [h0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 3)) e012_345 = e025_346 from by decide] at h
        rw [h]; decide
      have dr_2_3_1 : p e023_156 = (Equiv.swap (0 : Fin 7) 1 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (3 : Fin 7) 5) := by
        have h := hL e013_246 e015_234
        rw [cr_2] at h; rw [cr_2_3] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (4 : Fin 7) 5)) e013_246 = e023_156 from by decide] at h
        rw [h]; decide
      have dr_2_3_2 : p e136_245 = (Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 5 * Equiv.swap (4 : Fin 7) 6) := by
        have h := hL e025_346 e023_156
        rw [dr_2_3_1] at h; rw [dr_2_3_0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 1 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (3 : Fin 7) 5)) e025_346 = e136_245 from by decide] at h
        rw [h]; decide
      have h := hL e015_234 e025_346
      rw [dr_2_3_0] at h; rw [cr_2] at h
      rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5)) e015_234 = e136_245 from by decide, dr_2_3_2] at h
      exact absurd h (by decide)
    · -- branch
      have dr_2_4_0 : p e023_156 = (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 6) := by
        have h := hL e013_246 e015_234
        rw [cr_2] at h; rw [cr_2_4] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (4 : Fin 7) 5)) e013_246 = e023_156 from by decide] at h
        rw [h]; decide
      have dr_2_4_1 : p e034_156 = (Equiv.swap (0 : Fin 7) 1 * Equiv.swap (3 : Fin 7) 6 * Equiv.swap (4 : Fin 7) 5) := by
        have h := hL e013_246 e012_345
        rw [h0] at h; rw [cr_2_4] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e013_246 = e034_156 from by decide] at h
        rw [h]; decide
      have dr_2_4_2 : p e126_345 = (Equiv.swap (1 : Fin 7) 5 * Equiv.swap (2 : Fin 7) 3 * Equiv.swap (4 : Fin 7) 6) := by
        have h := hL e012_345 e013_246
        rw [cr_2_4] at h; rw [h0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 4)) e012_345 = e126_345 from by decide] at h
        rw [h]; decide
      have dr_2_4_3 : p e023_456 = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (3 : Fin 7) 5) := by
        have h := hL e126_345 e034_156
        rw [dr_2_4_1] at h; rw [dr_2_4_2] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 1 * Equiv.swap (3 : Fin 7) 6 * Equiv.swap (4 : Fin 7) 5)) e126_345 = e023_456 from by decide] at h
        rw [h]; decide
      have h := hL e034_156 e023_156
      rw [dr_2_4_0] at h; rw [dr_2_4_1] at h
      rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 6)) e034_156 = e023_456 from by decide, dr_2_4_3] at h
      exact absurd h (by decide)
    · -- branch
      have dr_2_5_0 : p e034_156 = (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 6) := by
        have h := hL e013_246 e012_345
        rw [h0] at h; rw [cr_2_5] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e013_246 = e034_156 from by decide] at h
        rw [h]; decide
      have dr_2_5_1 : p e123_456 = (Equiv.swap (1 : Fin 7) 5 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (3 : Fin 7) 4) := by
        have h := hL e015_234 e013_246
        rw [cr_2_5] at h; rw [cr_2] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3)) e015_234 = e123_456 from by decide] at h
        rw [h]; decide
      have dr_2_5_2 : p e045_126 = (Equiv.swap (0 : Fin 7) 1 * Equiv.swap (2 : Fin 7) 4 * Equiv.swap (5 : Fin 7) 6) := by
        have h := hL e123_456 e012_345
        rw [h0] at h; rw [dr_2_5_1] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e123_456 = e045_126 from by decide] at h
        rw [h]; decide
      have h := hL e034_156 e013_246
      rw [cr_2_5] at h; rw [dr_2_5_0] at h
      rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3)) e034_156 = e045_126 from by decide, dr_2_5_2] at h
      exact absurd h (by decide)
  · -- branch
    rcases cls_e013_245 (p e013_245) (hI _) (hE _ _ _ rfl) (hE _ _ _ (Sym2.eq_swap)) with cr_3_0 | cr_3_1 | cr_3_2 | cr_3_3 | cr_3_4 | cr_3_5
    · -- branch
      rcases cls_e012_346 (p e012_346) (hI _) (hE _ _ _ rfl) (hE _ _ _ (Sym2.eq_swap)) with cr_3_0_0 | cr_3_0_1 | cr_3_0_2 | cr_3_0_3 | cr_3_0_4 | cr_3_0_5
      · -- branch
        have dr_3_0_0_0 : p e024_156 = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5) := by
          have h := hL e012_346 e013_245
          rw [cr_3_0] at h; rw [cr_3_0_0] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5)) e012_346 = e024_156 from by decide] at h
          rw [h]; decide
        have dr_3_0_0_1 : p e016_345 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (5 : Fin 7) 6) := by
          have h := hL e012_346 e012_345
          rw [h0] at h; rw [cr_3_0_0] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e012_346 = e016_345 from by decide] at h
          rw [h]; decide
        have dr_3_0_0_2 : p e123_456 = (Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (3 : Fin 7) 5) := by
          have h := hL e024_156 e016_345
          rw [dr_3_0_0_1] at h; rw [dr_3_0_0_0] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (5 : Fin 7) 6)) e024_156 = e123_456 from by decide] at h
          rw [h]; decide
        have h := hL e012_345 e024_156
        rw [dr_3_0_0_0] at h; rw [h0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e012_345 = e123_456 from by decide, dr_3_0_0_2] at h
        exact absurd h (by decide)
      · -- branch
        have dr_3_0_1_0 : p e024_156 = (Equiv.swap (0 : Fin 7) 1 * Equiv.swap (2 : Fin 7) 5 * Equiv.swap (4 : Fin 7) 6) := by
          have h := hL e012_346 e013_245
          rw [cr_3_0] at h; rw [cr_3_0_1] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5)) e012_346 = e024_156 from by decide] at h
          rw [h]; decide
        have dr_3_0_1_1 : p e016_345 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (4 : Fin 7) 6) := by
          have h := hL e012_346 e012_345
          rw [h0] at h; rw [cr_3_0_1] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e012_346 = e016_345 from by decide] at h
          rw [h]; decide
        have dr_3_0_1_2 : p e024_135 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5) := by
          have h := hL e012_345 e013_245
          rw [cr_3_0] at h; rw [h0] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5)) e012_345 = e024_135 from by decide] at h
          rw [h]; decide
        have dr_3_0_1_3 : p e015_236 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (5 : Fin 7) 6) := by
          have h := hL e024_135 e016_345
          rw [dr_3_0_1_1] at h; rw [dr_3_0_1_2] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (4 : Fin 7) 6)) e024_135 = e015_236 from by decide] at h
          rw [h]; decide
        have h := hL e012_345 e024_156
        rw [dr_3_0_1_0] at h; rw [h0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 1 * Equiv.swap (2 : Fin 7) 5 * Equiv.swap (4 : Fin 7) 6)) e012_345 = e015_236 from by decide, dr_3_0_1_3] at h
        exact absurd h (by decide)
      · -- branch
        have dr_3_0_2_0 : p e016_345 = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (5 : Fin 7) 6) := by
          have h := hL e012_346 e012_345
          rw [h0] at h; rw [cr_3_0_2] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e012_346 = e016_345 from by decide] at h
          rw [h]; decide
        have h := hL e015_234 e012_346
        rw [cr_3_0_2] at h; rw [cr_3] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 6)) e015_234 = e016_345 from by decide, dr_3_0_2_0] at h
        exact absurd h (by decide)
      · -- branch
        have dr_3_0_3_0 : p e025_346 = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5) := by
          have h := hL e012_345 e012_346
          rw [cr_3_0_3] at h; rw [h0] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 3)) e012_345 = e025_346 from by decide] at h
          rw [h]; decide
        have dr_3_0_3_1 : p e035_246 = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 4) := by
          have h := hL e013_245 e012_346
          rw [cr_3_0_3] at h; rw [cr_3_0] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 3)) e013_245 = e035_246 from by decide] at h
          rw [h]; decide
        have dr_3_0_3_2 : p e023_156 = (Equiv.swap (0 : Fin 7) 1 * Equiv.swap (2 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 6) := by
          have h := hL e035_246 e012_345
          rw [h0] at h; rw [dr_3_0_3_1] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e035_246 = e023_156 from by decide] at h
          rw [h]; decide
        have h := hL e025_346 e013_245
        rw [cr_3_0] at h; rw [dr_3_0_3_0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5)) e025_346 = e023_156 from by decide, dr_3_0_3_2] at h
        exact absurd h (by decide)
      · -- branch
        have dr_3_0_4_0 : p e024_135 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5) := by
          have h := hL e012_345 e013_245
          rw [cr_3_0] at h; rw [h0] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5)) e012_345 = e024_135 from by decide] at h
          rw [h]; decide
        have dr_3_0_4_1 : p e024_156 = (Equiv.swap (0 : Fin 7) 1 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (4 : Fin 7) 5) := by
          have h := hL e012_346 e013_245
          rw [cr_3_0] at h; rw [cr_3_0_4] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5)) e012_346 = e024_156 from by decide] at h
          rw [h]; decide
        have dr_3_0_4_2 : p e135_246 = (Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 4 * Equiv.swap (5 : Fin 7) 6) := by
          have h := hL e024_156 e012_345
          rw [h0] at h; rw [dr_3_0_4_1] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e024_156 = e135_246 from by decide] at h
          rw [h]; decide
        have h := hL e024_135 e012_346
        rw [cr_3_0_4] at h; rw [dr_3_0_4_0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 4)) e024_135 = e135_246 from by decide, dr_3_0_4_2] at h
        exact absurd h (by decide)
      · -- branch
        have dr_3_0_5_0 : p e024_156 = (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 6) := by
          have h := hL e012_346 e013_245
          rw [cr_3_0] at h; rw [cr_3_0_5] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5)) e012_346 = e024_156 from by decide] at h
          rw [h]; decide
        have dr_3_0_5_1 : p e135_246 = (Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 6) := by
          have h := hL e013_245 e012_346
          rw [cr_3_0_5] at h; rw [cr_3_0] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3)) e013_245 = e135_246 from by decide] at h
          rw [h]; decide
        have h := hL e024_156 e012_345
        rw [h0] at h; rw [dr_3_0_5_0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e024_156 = e135_246 from by decide, dr_3_0_5_1] at h
        exact absurd h (by decide)
    · -- branch
      rcases cls_e012_346 (p e012_346) (hI _) (hE _ _ _ rfl) (hE _ _ _ (Sym2.eq_swap)) with cr_3_1_0 | cr_3_1_1 | cr_3_1_2 | cr_3_1_3 | cr_3_1_4 | cr_3_1_5
      · -- branch
        have dr_3_1_0_0 : p e025_346 = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5) := by
          have h := hL e012_346 e013_245
          rw [cr_3_1] at h; rw [cr_3_1_0] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 4)) e012_346 = e025_346 from by decide] at h
          rw [h]; decide
        have dr_3_1_0_1 : p e016_345 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (5 : Fin 7) 6) := by
          have h := hL e012_346 e012_345
          rw [h0] at h; rw [cr_3_1_0] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e012_346 = e016_345 from by decide] at h
          rw [h]; decide
        have dr_3_1_0_2 : p e016_235 = (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 6) := by
          have h := hL e025_346 e012_345
          rw [h0] at h; rw [dr_3_1_0_0] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e025_346 = e016_235 from by decide] at h
          rw [h]; decide
        have h := hL e016_345 e025_346
        rw [dr_3_1_0_0] at h; rw [dr_3_1_0_1] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5)) e016_345 = e016_235 from by decide, dr_3_1_0_2] at h
        exact absurd h (by decide)
      · -- branch
        have dr_3_1_1_0 : p e025_346 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 4 * Equiv.swap (5 : Fin 7) 6) := by
          have h := hL e012_346 e013_245
          rw [cr_3_1] at h; rw [cr_3_1_1] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 4)) e012_346 = e025_346 from by decide] at h
          rw [h]; decide
        have h := hL e012_345 e012_346
        rw [cr_3_1_1] at h; rw [h0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 4)) e012_345 = e025_346 from by decide, dr_3_1_1_0] at h
        exact absurd h (by decide)
      · -- branch
        have dr_3_1_2_0 : p e016_345 = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (5 : Fin 7) 6) := by
          have h := hL e012_346 e012_345
          rw [h0] at h; rw [cr_3_1_2] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e012_346 = e016_345 from by decide] at h
          rw [h]; decide
        have h := hL e015_234 e012_346
        rw [cr_3_1_2] at h; rw [cr_3] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 6)) e015_234 = e016_345 from by decide, dr_3_1_2_0] at h
        exact absurd h (by decide)
      · -- branch
        have dr_3_1_3_0 : p e025_346 = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3 * Equiv.swap (5 : Fin 7) 6) := by
          have h := hL e012_346 e013_245
          rw [cr_3_1] at h; rw [cr_3_1_3] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 4)) e012_346 = e025_346 from by decide] at h
          rw [h]; decide
        have h := hL e012_345 e012_346
        rw [cr_3_1_3] at h; rw [h0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 3)) e012_345 = e025_346 from by decide, dr_3_1_3_0] at h
        exact absurd h (by decide)
      · -- branch
        have dr_3_1_4_0 : p e016_345 = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 6) := by
          have h := hL e012_346 e012_345
          rw [h0] at h; rw [cr_3_1_4] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e012_346 = e016_345 from by decide] at h
          rw [h]; decide
        have dr_3_1_4_1 : p e025_346 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (4 : Fin 7) 5) := by
          have h := hL e012_346 e013_245
          rw [cr_3_1] at h; rw [cr_3_1_4] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 4)) e012_346 = e025_346 from by decide] at h
          rw [h]; decide
        have dr_3_1_4_2 : p e012_456 = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 5) := by
          have h := hL e025_346 e012_346
          rw [cr_3_1_4] at h; rw [dr_3_1_4_1] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 4)) e025_346 = e012_456 from by decide] at h
          rw [h]; decide
        have h := hL e013_245 e016_345
        rw [dr_3_1_4_0] at h; rw [cr_3_1] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 6)) e013_245 = e012_456 from by decide, dr_3_1_4_2] at h
        exact absurd h (by decide)
      · -- branch
        have dr_3_1_5_0 : p e025_346 = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (3 : Fin 7) 5) := by
          have h := hL e012_346 e013_245
          rw [cr_3_1] at h; rw [cr_3_1_5] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 4)) e012_346 = e025_346 from by decide] at h
          rw [h]; decide
        have dr_3_1_5_1 : p e016_345 = (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 6) := by
          have h := hL e012_346 e012_345
          rw [h0] at h; rw [cr_3_1_5] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e012_346 = e016_345 from by decide] at h
          rw [h]; decide
        have dr_3_1_5_2 : p e025_134 = (Equiv.swap (0 : Fin 7) 1 * Equiv.swap (2 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5) := by
          have h := hL e012_345 e013_245
          rw [cr_3_1] at h; rw [h0] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 4)) e012_345 = e025_134 from by decide] at h
          rw [h]; decide
        have dr_3_1_5_3 : p e025_146 = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (4 : Fin 7) 5) := by
          have h := hL e025_134 e016_345
          rw [dr_3_1_5_1] at h; rw [dr_3_1_5_2] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 6)) e025_134 = e025_146 from by decide] at h
          rw [h]; decide
        have h := hL e012_346 e025_346
        rw [dr_3_1_5_0] at h; rw [cr_3_1_5] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (3 : Fin 7) 5)) e012_346 = e025_146 from by decide, dr_3_1_5_3] at h
        exact absurd h (by decide)
    · -- branch
      have h := hL e015_234 e013_245
      rw [cr_3_2] at h; rw [cr_3] at h
      rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 5)) e015_234 = e015_234 from by decide, cr_3] at h
      exact absurd h (by decide)
    · -- branch
      have h := hL e012_345 e013_245
      rw [cr_3_3] at h; rw [h0] at h
      rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (2 : Fin 7) 3)) e012_345 = e012_345 from by decide, h0] at h
      exact absurd h (by decide)
    · -- branch
      rcases cls_e012_346 (p e012_346) (hI _) (hE _ _ _ rfl) (hE _ _ _ (Sym2.eq_swap)) with cr_3_4_0 | cr_3_4_1 | cr_3_4_2 | cr_3_4_3 | cr_3_4_4 | cr_3_4_5
      · -- branch
        have dr_3_4_0_0 : p e125_346 = (Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 3 * Equiv.swap (4 : Fin 7) 5) := by
          have h := hL e012_346 e013_245
          rw [cr_3_4] at h; rw [cr_3_4_0] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 4)) e012_346 = e125_346 from by decide] at h
          rw [h]; decide
        have dr_3_4_0_1 : p e016_345 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (5 : Fin 7) 6) := by
          have h := hL e012_346 e012_345
          rw [h0] at h; rw [cr_3_4_0] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e012_346 = e016_345 from by decide] at h
          rw [h]; decide
        have dr_3_4_0_2 : p e016_245 = (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (4 : Fin 7) 6) := by
          have h := hL e125_346 e012_345
          rw [h0] at h; rw [dr_3_4_0_0] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e125_346 = e016_245 from by decide] at h
          rw [h]; decide
        have h := hL e016_345 e125_346
        rw [dr_3_4_0_0] at h; rw [dr_3_4_0_1] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 3 * Equiv.swap (4 : Fin 7) 5)) e016_345 = e016_245 from by decide, dr_3_4_0_2] at h
        exact absurd h (by decide)
      · -- branch
        have dr_3_4_1_0 : p e125_346 = (Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (4 : Fin 7) 5) := by
          have h := hL e012_346 e013_245
          rw [cr_3_4] at h; rw [cr_3_4_1] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 4)) e012_346 = e125_346 from by decide] at h
          rw [h]; decide
        have dr_3_4_1_1 : p e036_245 = (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 5 * Equiv.swap (4 : Fin 7) 6) := by
          have h := hL e013_245 e012_346
          rw [cr_3_4_1] at h; rw [cr_3_4] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 4)) e013_245 = e036_245 from by decide] at h
          rw [h]; decide
        have dr_3_4_1_2 : p e036_125 = (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (3 : Fin 7) 5) := by
          have h := hL e036_245 e012_345
          rw [h0] at h; rw [dr_3_4_1_1] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e036_245 = e036_125 from by decide] at h
          rw [h]; decide
        have h := hL e012_346 e125_346
        rw [dr_3_4_1_0] at h; rw [cr_3_4_1] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (4 : Fin 7) 5)) e012_346 = e036_125 from by decide, dr_3_4_1_2] at h
        exact absurd h (by decide)
      · -- branch
        have dr_3_4_2_0 : p e016_345 = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (5 : Fin 7) 6) := by
          have h := hL e012_346 e012_345
          rw [h0] at h; rw [cr_3_4_2] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e012_346 = e016_345 from by decide] at h
          rw [h]; decide
        have h := hL e015_234 e012_346
        rw [cr_3_4_2] at h; rw [cr_3] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 6)) e015_234 = e016_345 from by decide, dr_3_4_2_0] at h
        exact absurd h (by decide)
      · -- branch
        have dr_3_4_3_0 : p e125_346 = (Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (3 : Fin 7) 5) := by
          have h := hL e012_346 e013_245
          rw [cr_3_4] at h; rw [cr_3_4_3] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 4)) e012_346 = e125_346 from by decide] at h
          rw [h]; decide
        have dr_3_4_3_1 : p e016_345 = (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (4 : Fin 7) 6) := by
          have h := hL e012_346 e012_345
          rw [h0] at h; rw [cr_3_4_3] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e012_346 = e016_345 from by decide] at h
          rw [h]; decide
        have dr_3_4_3_2 : p e023_456 = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5) := by
          have h := hL e015_234 e012_346
          rw [cr_3_4_3] at h; rw [cr_3] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 3)) e015_234 = e023_456 from by decide] at h
          rw [h]; decide
        have dr_3_4_3_3 : p e046_125 = (Equiv.swap (0 : Fin 7) 1 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (4 : Fin 7) 5) := by
          have h := hL e023_456 e016_345
          rw [dr_3_4_3_1] at h; rw [dr_3_4_3_2] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (4 : Fin 7) 6)) e023_456 = e046_125 from by decide] at h
          rw [h]; decide
        have h := hL e012_346 e125_346
        rw [dr_3_4_3_0] at h; rw [cr_3_4_3] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (3 : Fin 7) 5)) e012_346 = e046_125 from by decide, dr_3_4_3_3] at h
        exact absurd h (by decide)
      · -- branch
        have dr_3_4_4_0 : p e125_346 = (Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 4 * Equiv.swap (5 : Fin 7) 6) := by
          have h := hL e012_346 e013_245
          rw [cr_3_4] at h; rw [cr_3_4_4] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 4)) e012_346 = e125_346 from by decide] at h
          rw [h]; decide
        have h := hL e012_345 e012_346
        rw [cr_3_4_4] at h; rw [h0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 4)) e012_345 = e125_346 from by decide, dr_3_4_4_0] at h
        exact absurd h (by decide)
      · -- branch
        have dr_3_4_5_0 : p e125_346 = (Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3 * Equiv.swap (5 : Fin 7) 6) := by
          have h := hL e012_346 e013_245
          rw [cr_3_4] at h; rw [cr_3_4_5] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 4)) e012_346 = e125_346 from by decide] at h
          rw [h]; decide
        have h := hL e012_345 e012_346
        rw [cr_3_4_5] at h; rw [h0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3)) e012_345 = e125_346 from by decide, dr_3_4_5_0] at h
        exact absurd h (by decide)
    · -- branch
      rcases cls_e012_346 (p e012_346) (hI _) (hE _ _ _ rfl) (hE _ _ _ (Sym2.eq_swap)) with cr_3_5_0 | cr_3_5_1 | cr_3_5_2 | cr_3_5_3 | cr_3_5_4 | cr_3_5_5
      · -- branch
        have dr_3_5_0_0 : p e126_345 = (Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 6) := by
          have h := hL e012_346 e013_245
          rw [cr_3_5] at h; rw [cr_3_5_0] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3)) e012_346 = e126_345 from by decide] at h
          rw [h]; decide
        have dr_3_5_0_1 : p e034_125 = (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3) := by
          have h := hL e013_245 e012_345
          rw [h0] at h; rw [cr_3_5] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e013_245 = e034_125 from by decide] at h
          rw [h]; decide
        have dr_3_5_0_2 : p e016_345 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (5 : Fin 7) 6) := by
          have h := hL e012_346 e012_345
          rw [h0] at h; rw [cr_3_5_0] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e012_346 = e016_345 from by decide] at h
          rw [h]; decide
        have dr_3_5_0_3 : p e016_245 = (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 6) := by
          have h := hL e126_345 e016_345
          rw [dr_3_5_0_2] at h; rw [dr_3_5_0_0] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (5 : Fin 7) 6)) e126_345 = e016_245 from by decide] at h
          rw [h]; decide
        have h := hL e034_125 e126_345
        rw [dr_3_5_0_0] at h; rw [dr_3_5_0_1] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 6)) e034_125 = e016_245 from by decide, dr_3_5_0_3] at h
        exact absurd h (by decide)
      · -- branch
        have dr_3_5_1_0 : p e024_356 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (4 : Fin 7) 5) := by
          have h := hL e015_234 e012_346
          rw [cr_3_5_1] at h; rw [cr_3] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 4)) e015_234 = e024_356 from by decide] at h
          rw [h]; decide
        have dr_3_5_1_1 : p e026_135 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (5 : Fin 7) 6) := by
          have h := hL e024_356 e012_345
          rw [h0] at h; rw [dr_3_5_1_0] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e024_356 = e026_135 from by decide] at h
          rw [h]; decide
        have h := hL e024_356 e013_245
        rw [cr_3_5] at h; rw [dr_3_5_1_0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3)) e024_356 = e026_135 from by decide, dr_3_5_1_1] at h
        exact absurd h (by decide)
      · -- branch
        have dr_3_5_2_0 : p e016_345 = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (5 : Fin 7) 6) := by
          have h := hL e012_346 e012_345
          rw [h0] at h; rw [cr_3_5_2] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e012_346 = e016_345 from by decide] at h
          rw [h]; decide
        have h := hL e015_234 e012_346
        rw [cr_3_5_2] at h; rw [cr_3] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 6)) e015_234 = e016_345 from by decide, dr_3_5_2_0] at h
        exact absurd h (by decide)
      · -- branch
        have dr_3_5_3_0 : p e025_346 = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5) := by
          have h := hL e012_345 e012_346
          rw [cr_3_5_3] at h; rw [h0] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 3)) e012_345 = e025_346 from by decide] at h
          rw [h]; decide
        have dr_3_5_3_1 : p e023_456 = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 5) := by
          have h := hL e015_234 e012_346
          rw [cr_3_5_3] at h; rw [cr_3] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 3)) e015_234 = e023_456 from by decide] at h
          rw [h]; decide
        have dr_3_5_3_2 : p e035_126 = (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 6) := by
          have h := hL e023_456 e012_345
          rw [h0] at h; rw [dr_3_5_3_1] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e023_456 = e035_126 from by decide] at h
          rw [h]; decide
        have h := hL e025_346 e013_245
        rw [cr_3_5] at h; rw [dr_3_5_3_0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3)) e025_346 = e035_126 from by decide, dr_3_5_3_2] at h
        exact absurd h (by decide)
      · -- branch
        have dr_3_5_4_0 : p e034_125 = (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3) := by
          have h := hL e013_245 e012_345
          rw [h0] at h; rw [cr_3_5] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e013_245 = e034_125 from by decide] at h
          rw [h]; decide
        have dr_3_5_4_1 : p e126_345 = (Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 4 * Equiv.swap (5 : Fin 7) 6) := by
          have h := hL e012_346 e013_245
          rw [cr_3_5] at h; rw [cr_3_5_4] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3)) e012_346 = e126_345 from by decide] at h
          rw [h]; decide
        have h := hL e034_125 e012_346
        rw [cr_3_5_4] at h; rw [dr_3_5_4_0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 4)) e034_125 = e126_345 from by decide, dr_3_5_4_1] at h
        exact absurd h (by decide)
      · -- branch
        have dr_3_5_5_0 : p e016_345 = (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 6) := by
          have h := hL e012_346 e012_345
          rw [h0] at h; rw [cr_3_5_5] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e012_346 = e016_345 from by decide] at h
          rw [h]; decide
        have dr_3_5_5_1 : p e126_345 = (Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3 * Equiv.swap (5 : Fin 7) 6) := by
          have h := hL e012_346 e013_245
          rw [cr_3_5] at h; rw [cr_3_5_5] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3)) e012_346 = e126_345 from by decide] at h
          rw [h]; decide
        have dr_3_5_5_2 : p e123_456 = (Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (3 : Fin 7) 5) := by
          have h := hL e015_234 e012_346
          rw [cr_3_5_5] at h; rw [cr_3] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3)) e015_234 = e123_456 from by decide] at h
          rw [h]; decide
        have dr_3_5_5_3 : p e016_234 = (Equiv.swap (0 : Fin 7) 2 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 6) := by
          have h := hL e123_456 e013_245
          rw [cr_3_5] at h; rw [dr_3_5_5_2] at h
          rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3)) e123_456 = e016_234 from by decide] at h
          rw [h]; decide
        have h := hL e126_345 e016_345
        rw [dr_3_5_5_0] at h; rw [dr_3_5_5_1] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 6)) e126_345 = e016_234 from by decide, dr_3_5_5_3] at h
        exact absurd h (by decide)
  · -- branch
    have h := hL e015_234 e012_345
    rw [h0] at h; rw [cr_4] at h
    rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e015_234 = e015_234 from by decide, cr_4] at h
    exact absurd h (by decide)
  · -- branch
    rcases cls_e012_356 (p e012_356) (hI _) (hE _ _ _ rfl) (hE _ _ _ (Sym2.eq_swap)) with cr_5_0 | cr_5_1 | cr_5_2 | cr_5_3 | cr_5_4 | cr_5_5
    · -- branch
      have dr_5_0_0 : p e126_345 = (Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3 * Equiv.swap (5 : Fin 7) 6) := by
        have h := hL e012_356 e015_234
        rw [cr_5] at h; rw [cr_5_0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 5)) e012_356 = e126_345 from by decide] at h
        rw [h]; decide
      have dr_5_0_1 : p e014_356 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (4 : Fin 7) 5) := by
        have h := hL e012_345 e012_356
        rw [cr_5_0] at h; rw [h0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (2 : Fin 7) 6)) e012_345 = e014_356 from by decide] at h
        rw [h]; decide
      have dr_5_0_2 : p e014_256 = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (4 : Fin 7) 5) := by
        have h := hL e126_345 e012_356
        rw [cr_5_0] at h; rw [dr_5_0_0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (2 : Fin 7) 6)) e126_345 = e014_256 from by decide] at h
        rw [h]; decide
      have h := hL e014_356 e126_345
      rw [dr_5_0_0] at h; rw [dr_5_0_1] at h
      rw [show edgeImage kneser73 (ind (Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3 * Equiv.swap (5 : Fin 7) 6)) e014_356 = e014_256 from by decide, dr_5_0_2] at h
      exact absurd h (by decide)
    · -- branch
      have dr_5_1_0 : p e126_345 = (Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 6) := by
        have h := hL e012_356 e015_234
        rw [cr_5] at h; rw [cr_5_1] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 5)) e012_356 = e126_345 from by decide] at h
        rw [h]; decide
      have dr_5_1_1 : p e024_356 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 5 * Equiv.swap (4 : Fin 7) 6) := by
        have h := hL e012_345 e012_356
        rw [cr_5_1] at h; rw [h0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 5)) e012_345 = e024_356 from by decide] at h
        rw [h]; decide
      have dr_5_1_2 : p e015_236 = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 5) := by
        have h := hL e024_356 e126_345
        rw [dr_5_1_0] at h; rw [dr_5_1_1] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 6)) e024_356 = e015_236 from by decide] at h
        rw [h]; decide
      have dr_5_1_3 : p e045_236 = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 4) := by
        have h := hL e015_234 e012_356
        rw [cr_5_1] at h; rw [cr_5] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 5)) e015_234 = e045_236 from by decide] at h
        rw [h]; decide
      have dr_5_1_4 : p e026_345 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 5 * Equiv.swap (4 : Fin 7) 6) := by
        have h := hL e012_356 e012_345
        rw [h0] at h; rw [cr_5_1] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e012_356 = e026_345 from by decide] at h
        rw [h]; decide
      have dr_5_1_5 : p e056_234 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 5 * Equiv.swap (4 : Fin 7) 6) := by
        have h := hL e026_345 e045_236
        rw [dr_5_1_3] at h; rw [dr_5_1_4] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 4)) e026_345 = e056_234 from by decide] at h
        rw [h]; decide
      have h := hL e015_236 e012_345
      rw [h0] at h; rw [dr_5_1_2] at h
      rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e015_236 = e056_234 from by decide, dr_5_1_5] at h
      exact absurd h (by decide)
    · -- branch
      have dr_5_2_0 : p e026_345 = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3 * Equiv.swap (5 : Fin 7) 6) := by
        have h := hL e012_356 e012_345
        rw [h0] at h; rw [cr_5_2] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e012_356 = e026_345 from by decide] at h
        rw [h]; decide
      have dr_5_2_1 : p e126_345 = (Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 4 * Equiv.swap (5 : Fin 7) 6) := by
        have h := hL e012_356 e015_234
        rw [cr_5] at h; rw [cr_5_2] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 5)) e012_356 = e126_345 from by decide] at h
        rw [h]; decide
      have dr_5_2_2 : p e026_135 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (5 : Fin 7) 6) := by
        have h := hL e126_345 e026_345
        rw [dr_5_2_0] at h; rw [dr_5_2_1] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3 * Equiv.swap (5 : Fin 7) 6)) e126_345 = e026_135 from by decide] at h
        rw [h]; decide
      have dr_5_2_3 : p e134_256 = (Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 5 * Equiv.swap (4 : Fin 7) 6) := by
        have h := hL e012_356 e026_345
        rw [dr_5_2_0] at h; rw [cr_5_2] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 3 * Equiv.swap (5 : Fin 7) 6)) e012_356 = e134_256 from by decide] at h
        rw [h]; decide
      have dr_5_2_4 : p e013_256 = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 5) := by
        have h := hL e134_256 e015_234
        rw [cr_5] at h; rw [dr_5_2_3] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 5)) e134_256 = e013_256 from by decide] at h
        rw [h]; decide
      have h := hL e026_135 e012_356
      rw [cr_5_2] at h; rw [dr_5_2_2] at h
      rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 6)) e026_135 = e013_256 from by decide, dr_5_2_4] at h
      exact absurd h (by decide)
    · -- branch
      have dr_5_3_0 : p e126_345 = (Equiv.swap (1 : Fin 7) 5 * Equiv.swap (2 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 6) := by
        have h := hL e012_356 e015_234
        rw [cr_5] at h; rw [cr_5_3] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 5)) e012_356 = e126_345 from by decide] at h
        rw [h]; decide
      have dr_5_3_1 : p e024_356 = (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 5 * Equiv.swap (4 : Fin 7) 6) := by
        have h := hL e012_345 e012_356
        rw [cr_5_3] at h; rw [h0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 3)) e012_345 = e024_356 from by decide] at h
        rw [h]; decide
      have dr_5_3_2 : p e024_136 = (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 2 * Equiv.swap (3 : Fin 7) 4) := by
        have h := hL e126_345 e012_356
        rw [cr_5_3] at h; rw [dr_5_3_0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 5 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 3)) e126_345 = e024_136 from by decide] at h
        rw [h]; decide
      have h := hL e024_356 e126_345
      rw [dr_5_3_0] at h; rw [dr_5_3_1] at h
      rw [show edgeImage kneser73 (ind (Equiv.swap (1 : Fin 7) 5 * Equiv.swap (2 : Fin 7) 4 * Equiv.swap (3 : Fin 7) 6)) e024_356 = e024_136 from by decide, dr_5_3_2] at h
      exact absurd h (by decide)
    · -- branch
      have dr_5_4_0 : p e026_345 = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5 * Equiv.swap (3 : Fin 7) 6) := by
        have h := hL e012_356 e012_345
        rw [h0] at h; rw [cr_5_4] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e012_356 = e026_345 from by decide] at h
        rw [h]; decide
      have dr_5_4_1 : p e145_236 = (Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 5 * Equiv.swap (4 : Fin 7) 6) := by
        have h := hL e015_234 e012_356
        rw [cr_5_4] at h; rw [cr_5] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 5)) e015_234 = e145_236 from by decide] at h
        rw [h]; decide
      have dr_5_4_2 : p e056_124 = (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 6 * Equiv.swap (2 : Fin 7) 5) := by
        have h := hL e145_236 e012_345
        rw [h0] at h; rw [dr_5_4_1] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5)) e145_236 = e056_124 from by decide] at h
        rw [h]; decide
      have h := hL e026_345 e012_356
      rw [cr_5_4] at h; rw [dr_5_4_0] at h
      rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 5)) e026_345 = e056_124 from by decide, dr_5_4_2] at h
      exact absurd h (by decide)
    · -- branch
      have dr_5_5_0 : p e126_345 = (Equiv.swap (1 : Fin 7) 5 * Equiv.swap (2 : Fin 7) 3 * Equiv.swap (4 : Fin 7) 6) := by
        have h := hL e012_356 e015_234
        rw [cr_5] at h; rw [cr_5_5] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 4 * Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 5)) e012_356 = e126_345 from by decide] at h
        rw [h]; decide
      have dr_5_5_1 : p e124_356 = (Equiv.swap (1 : Fin 7) 3 * Equiv.swap (2 : Fin 7) 6 * Equiv.swap (4 : Fin 7) 5) := by
        have h := hL e012_345 e012_356
        rw [cr_5_5] at h; rw [h0] at h
        rw [show edgeImage kneser73 (ind (Equiv.swap (0 : Fin 7) 6 * Equiv.swap (1 : Fin 7) 5 * Equiv.swap (2 : Fin 7) 3)) e012_345 = e124_356 from by decide] at h
        rw [h]; decide
      have h := hL e124_356 e126_345
      rw [dr_5_5_0] at h; rw [dr_5_5_1] at h
      rw [show edgeImage kneser73 (ind (Equiv.swap (1 : Fin 7) 5 * Equiv.swap (2 : Fin 7) 3 * Equiv.swap (4 : Fin 7) 6)) e124_356 = e124_356 from by decide, dr_5_5_1] at h
      exact absurd h (by decide)

lemma not_good (p : kneser73.edgeSet → Equiv.Perm (Fin 7)) (hG : Good p) : False := by
  obtain ⟨hL, hI, hE⟩ := hG
  rcases cls_e012_345 (p e012_345) (hI _) (hE _ _ _ rfl) (hE _ _ _ (Sym2.eq_swap)) with w0 | w1 | w2 | w3 | w4 | w5
  · apply core _ (good_conj (1 : Equiv.Perm (Fin 7)) ⟨hL, hI, hE⟩)
    show (1 : Equiv.Perm (Fin 7)) * p (edgeImage kneser73 (ind (1 : Equiv.Perm (Fin 7))⁻¹) e012_345) * (1 : Equiv.Perm (Fin 7))⁻¹ = _
    rw [show edgeImage kneser73 (ind (1 : Equiv.Perm (Fin 7))⁻¹) e012_345 = e012_345 from by decide, w0]
    decide
  · apply core _ (good_conj (Equiv.swap (4 : Fin 7) 5) ⟨hL, hI, hE⟩)
    show (Equiv.swap (4 : Fin 7) 5) * p (edgeImage kneser73 (ind (Equiv.swap (4 : Fin 7) 5)⁻¹) e012_345) * (Equiv.swap (4 : Fin 7) 5)⁻¹ = _
    rw [show edgeImage kneser73 (ind (Equiv.swap (4 : Fin 7) 5)⁻¹) e012_345 = e012_345 from by decide, w1]
    decide
  · apply core _ (good_conj (Equiv.swap (3 : Fin 7) 4) ⟨hL, hI, hE⟩)
    show (Equiv.swap (3 : Fin 7) 4) * p (edgeImage kneser73 (ind (Equiv.swap (3 : Fin 7) 4)⁻¹) e012_345) * (Equiv.swap (3 : Fin 7) 4)⁻¹ = _
    rw [show edgeImage kneser73 (ind (Equiv.swap (3 : Fin 7) 4)⁻¹) e012_345 = e012_345 from by decide, w2]
    decide
  · apply core _ (good_conj (Equiv.swap (3 : Fin 7) 5 * Equiv.swap (5 : Fin 7) 4) ⟨hL, hI, hE⟩)
    show (Equiv.swap (3 : Fin 7) 5 * Equiv.swap (5 : Fin 7) 4) * p (edgeImage kneser73 (ind (Equiv.swap (3 : Fin 7) 5 * Equiv.swap (5 : Fin 7) 4)⁻¹) e012_345) * (Equiv.swap (3 : Fin 7) 5 * Equiv.swap (5 : Fin 7) 4)⁻¹ = _
    rw [show edgeImage kneser73 (ind (Equiv.swap (3 : Fin 7) 5 * Equiv.swap (5 : Fin 7) 4)⁻¹) e012_345 = e012_345 from by decide, w3]
    decide
  · apply core _ (good_conj (Equiv.swap (3 : Fin 7) 4 * Equiv.swap (4 : Fin 7) 5) ⟨hL, hI, hE⟩)
    show (Equiv.swap (3 : Fin 7) 4 * Equiv.swap (4 : Fin 7) 5) * p (edgeImage kneser73 (ind (Equiv.swap (3 : Fin 7) 4 * Equiv.swap (4 : Fin 7) 5)⁻¹) e012_345) * (Equiv.swap (3 : Fin 7) 4 * Equiv.swap (4 : Fin 7) 5)⁻¹ = _
    rw [show edgeImage kneser73 (ind (Equiv.swap (3 : Fin 7) 4 * Equiv.swap (4 : Fin 7) 5)⁻¹) e012_345 = e012_345 from by decide, w4]
    decide
  · apply core _ (good_conj (Equiv.swap (3 : Fin 7) 5) ⟨hL, hI, hE⟩)
    show (Equiv.swap (3 : Fin 7) 5) * p (edgeImage kneser73 (ind (Equiv.swap (3 : Fin 7) 5)⁻¹) e012_345) * (Equiv.swap (3 : Fin 7) 5)⁻¹ = _
    rw [show edgeImage kneser73 (ind (Equiv.swap (3 : Fin 7) 5)⁻¹) e012_345 = e012_345 from by decide, w5]
    decide

/-! ### Connectivity, edge and vertex witnesses -/

def s0 : K := ⟨{0, 1, 2}, by decide⟩

lemma diam3 : ∀ s : K, s = s0 ∨ Disjoint s0.1 s.1 ∨ (∃ a : K, Disjoint s0.1 a.1 ∧ Disjoint a.1 s.1) ∨
    (∃ a b : K, Disjoint s0.1 a.1 ∧ Disjoint a.1 b.1 ∧ Disjoint b.1 s.1) := by
  decide

lemma connected : kneser73.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨s0, fun s => ?_⟩
  have adj : ∀ x y : K, Disjoint x.1 y.1 → kneser73.Reachable x y := fun x y h =>
    SimpleGraph.Adj.reachable (G := kneser73) h
  rcases diam3 s with rfl | h | ⟨a, h1, h2⟩ | ⟨a, b, h1, h2, h3⟩
  · rfl
  · exact adj _ _ h
  · exact (adj _ _ h1).trans (adj _ _ h2)
  · exact ((adj _ _ h1).trans (adj _ _ h2)).trans (adj _ _ h3)

/-- Pair the points of `A` with those of `B` in increasing order. -/
def pairPerm (A B : K) : Equiv.Perm (Fin 7) :=
  let a := (List.finRange 7).filter (fun q => decide (q ∈ A.1))
  let b := (List.finRange 7).filter (fun q => decide (q ∈ B.1))
  Equiv.swap (a.getD 0 0) (b.getD 0 0) * Equiv.swap (a.getD 1 0) (b.getD 1 0) *
    Equiv.swap (a.getD 2 0) (b.getD 2 0)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
lemma pairPerm_ok : ∀ A B : K, Disjoint A.1 B.1 →
    pairPerm A B * pairPerm A B = 1 ∧ indFun (pairPerm A B) A = B ∧ indFun (pairPerm A B) B = A := by
  decide

/-- A double transposition on the complement of `U`. -/
def dblPerm (U : K) : Equiv.Perm (Fin 7) :=
  let c := (List.finRange 7).filter (fun q => decide (q ∉ U.1))
  Equiv.swap (c.getD 0 0) (c.getD 1 0) * Equiv.swap (c.getD 2 0) (c.getD 3 0)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
lemma dblPerm_ok : ∀ U : K, dblPerm U * dblPerm U = 1 ∧ indFun (dblPerm U) U = U ∧
    (∀ W : K, Disjoint U.1 W.1 → indFun (dblPerm U) W ≠ W) ∧ ∃ W : K, Disjoint U.1 W.1 := by
  decide

lemma eig : IsEIG kneser73 := by
  intro e
  obtain ⟨⟨A, B⟩, hAB⟩ := Quot.exists_rep e.val
  have hadj : Disjoint A.1 B.1 := by
    have := e.property
    rw [← hAB] at this
    exact this
  obtain ⟨h2, hA, hB⟩ := pairPerm_ok A B hadj
  refine ⟨ind (pairPerm A B), ?_, ?_, ?_⟩
  · rw [← map_mul, h2, map_one]
  · intro h1
    have : (ind (pairPerm A B)).val A = A := by rw [h1]; rfl
    rw [ind_apply, hA] at this
    rw [this] at hadj
    exact absurd (Finset.disjoint_self_iff_empty _ |>.mp hadj) (by
      intro h; have := A.2; rw [h] at this; simp at this)
  · intro u v huv
    rw [← hAB, Sym2.eq_iff] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hA, hB⟩
    · exact ⟨hB, hA⟩

lemma vig : IsVIG kneser73 := by
  intro U
  obtain ⟨h2, hU, hmove, W, hW⟩ := dblPerm_ok U
  refine ⟨ind (dblPerm U), ?_, ?_, hU, fun w hw => hmove w hw⟩
  · rw [← map_mul, h2, map_one]
  · intro h1
    apply hmove W hW
    rw [← ind_apply, h1]
    rfl

lemma no_edge_system : ¬ HasSystem kneser73 IndexKind.edge := by
  rintro ⟨σ, hσ⟩
  obtain ⟨p, hp⟩ := good_of_system σ hσ
  exact not_good p hp

end RSGPaper.Thm35

open RSGPaper RSGPaper.Thm35 in
theorem solution :
    kneser73.Connected ∧ IsEIG kneser73 ∧ IsVIG kneser73 ∧
      ¬ HasSystem kneser73 IndexKind.edge ∧ ¬ IsRSG kneser73 := by
  refine ⟨connected, eig, vig, no_edge_system, ?_⟩
  rintro ⟨σ, hvalid, hloos⟩
  apply no_edge_system
  refine ⟨fun e => σ (.inr e), fun e => hvalid (.inr e), fun f e => hloos (.inr f) (.inr e)⟩
