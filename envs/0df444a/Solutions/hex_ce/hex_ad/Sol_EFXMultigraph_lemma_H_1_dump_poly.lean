-- Prove2me | solution 1 for EFXMultigraph.lemma_H_1_dump_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:23:52.914971+00:00
-- url     : https://prove2.me/submissions/555ec6e0-5e63-4fc1-b381-fd4160339324

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_c4.hex_06.Thm_EFXMultigraph_observation_2_1
import Theorems.hex_02.hex_94.Thm_EFXMultigraph_lemma_2_8
import Theorems.hex_18.hex_66.Thm_EFXMultigraph_observation_2_11
import Theorems.hex_3c.hex_b1.Thm_EFXMultigraph_observation_2_12

set_option autoImplicit false
set_option linter.unusedVariables false

open Classical



namespace EFXMultigraph
namespace PKG_H

variable {n m : ℕ}

lemma mem_Eij {Γ : Multigraph n m} {i j : Fin n} {g : Fin m} :
    g ∈ Γ.Eij i j ↔ Γ.ends g = s(i, j) := by simp [Multigraph.Eij]

lemma mem_E {Γ : Multigraph n m} {i : Fin n} {g : Fin m} :
    g ∈ Γ.E i ↔ i ∈ Γ.ends g := by simp [Multigraph.E]

lemma Eij_comm (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j = Γ.Eij j i := by
  ext g; simp [mem_Eij, Sym2.eq_swap]

lemma Eij_self (Γ : Multigraph n m) (i : Fin n) : Γ.Eij i i = ∅ := by
  ext g; simp only [mem_Eij, Finset.notMem_empty, iff_false]
  intro h; exact Γ.loopless g (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)

lemma Eij_sub_E (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j ⊆ Γ.E i := by
  intro g hg; rw [mem_Eij] at hg; rw [mem_E, hg]; exact Sym2.mem_mk_left i j

lemma Eij_sub_E' (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j ⊆ Γ.E j := by
  rw [Eij_comm]; exact Eij_sub_E Γ j i

lemma Eij_eq_of_mem {Γ : Multigraph n m} {a b c d : Fin n} {g : Fin m}
    (h1 : g ∈ Γ.Eij a b) (h2 : g ∈ Γ.Eij c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [mem_Eij] at h1 h2; rw [h1] at h2; exact Sym2.eq_iff.1 h2

lemma Eij_right_eq {Γ : Multigraph n m} {i j k : Fin n} {g : Fin m}
    (h1 : g ∈ Γ.Eij i j) (h2 : g ∈ Γ.Eij i k) : j = k := by
  rcases Eij_eq_of_mem h1 h2 with h | h
  · exact h.2
  · exact h.2.trans h.1

lemma Eij_disj (Γ : Multigraph n m) {i j k : Fin n} (hjk : j ≠ k) :
    Disjoint (Γ.Eij i j) (Γ.Eij i k) :=
  Finset.disjoint_left.2 fun _ h1 h2 => hjk (Eij_right_eq h1 h2)

lemma E_eq_biUnion (Γ : Multigraph n m) (i : Fin n) :
    Γ.E i = (Finset.univ.erase i).biUnion (Γ.Eij i) := by
  ext g
  simp only [mem_E, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, mem_Eij]
  constructor
  · intro h
    refine ⟨Sym2.Mem.other h, ?_, (Sym2.other_spec h).symm⟩
    intro he
    apply Γ.loopless g
    have := Sym2.other_spec h
    rw [← this, he]; exact Sym2.mk_isDiag_iff.2 rfl
  · rintro ⟨j, -, hj⟩; rw [hj]; exact Sym2.mem_mk_left i j

section Units

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma a_sub (i j : Fin n) : U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_left

lemma b_sub (i j : Fin n) : U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_right

lemma a_sub' (i j : Fin n) : U.a i j ⊆ I.graph.Eij j i := by
  rw [Eij_comm]; exact a_sub U i j

lemma b_sub' (i j : Fin n) : U.b i j ⊆ I.graph.Eij j i := by
  rw [Eij_comm]; exact b_sub U i j

lemma b_eq (i j : Fin n) : U.b i j = I.graph.Eij i j \ U.a i j := by
  rw [← U.cover i j, Finset.union_sdiff_left]
  exact (Finset.sdiff_eq_self_of_disjoint (U.disjoint i j).symm).symm

lemma a_eq (i j : Fin n) : U.a i j = I.graph.Eij i j \ U.b i j := by
  rw [← U.cover i j, Finset.union_sdiff_right]
  exact (Finset.sdiff_eq_self_of_disjoint (U.disjoint i j)).symm

/-- the four unit bundles of the block `E_{c,d}` -/
def IsUnitOf (c d : Fin n) (B : Finset (Fin m)) : Prop :=
  B = U.a c d ∨ B = U.b c d ∨ B = U.a d c ∨ B = U.b d c

lemma IsUnitOf.symm {c d : Fin n} {B : Finset (Fin m)} (h : IsUnitOf U c d B) :
    IsUnitOf U d c B := by
  unfold IsUnitOf at *; tauto

lemma IsUnitOf.sub {c d : Fin n} {B : Finset (Fin m)} (h : IsUnitOf U c d B) :
    B ⊆ I.graph.Eij c d := by
  rcases h with h | h | h | h <;> subst h
  · exact a_sub U c d
  · exact b_sub U c d
  · exact a_sub' U d c
  · exact b_sub' U d c

lemma v_b_le_a (i j : Fin n) : I.v i (U.b i j) ≤ I.v i (U.a i j) := U.a_ge_b i j
lemma v_aji_le (i j : Fin n) : I.v i (U.a j i) ≤ I.v i (U.a i j) :=
  le_trans (le_max_left _ _) (U.balanced i j).1
lemma v_bji_le (i j : Fin n) : I.v i (U.b j i) ≤ I.v i (U.a i j) :=
  le_trans (le_max_right _ _) (U.balanced i j).1
lemma v_bij_le_aji (i j : Fin n) : I.v i (U.b i j) ≤ I.v i (U.a j i) :=
  le_trans (U.balanced i j).2 (min_le_left _ _)
lemma v_bij_le_bji (i j : Fin n) : I.v i (U.b i j) ≤ I.v i (U.b j i) :=
  le_trans (U.balanced i j).2 (min_le_right _ _)

lemma v_unit_le {c d : Fin n} {B : Finset (Fin m)} (h : IsUnitOf U c d B) :
    I.v c (B) ≤ I.v c (U.a c d) := by
  rcases h with h | h | h | h <;> subst h
  · exact le_rfl
  · exact v_b_le_a U c d
  · exact v_aji_le U c d
  · exact v_bji_le U c d

end Units

section Blockwise

variable {I : MultigraphInstance n m}

lemma v_mono (i : Fin n) {S T : Finset (Fin m)} (h : S ⊆ T) : I.v i S ≤ I.v i T :=
  I.mono i S T h

lemma v_empty_le (i : Fin n) (S : Finset (Fin m)) : I.v i ∅ ≤ I.v i S :=
  I.mono i ∅ S (Finset.empty_subset S)

/-- Iterated Observation 2.1 over the blocks `E_{x,j}`. -/
lemma blockwise (hI : I.Cancelable) (x : Fin n) (J : Finset (Fin n))
    (S T : Fin n → Finset (Fin m))
    (hS : ∀ j ∈ J, S j ⊆ I.graph.Eij x j) (hT : ∀ j ∈ J, T j ⊆ I.graph.Eij x j)
    (hle : ∀ j ∈ J, I.v x (S j) ≤ I.v x (T j)) :
    I.v x (J.biUnion S) ≤ I.v x (J.biUnion T) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.biUnion_insert, Finset.biUnion_insert]
    apply observation_2_1 I.toFairDivisionInstance x (hI x)
    · exact hle j (Finset.mem_insert_self j J)
    · exact ih (fun k hk => hS k (Finset.mem_insert_of_mem hk))
        (fun k hk => hT k (Finset.mem_insert_of_mem hk))
        (fun k hk => hle k (Finset.mem_insert_of_mem hk))
    · rw [Finset.disjoint_left]
      intro g hg hg2
      have hgj : g ∈ I.graph.Eij x j := by
        rcases Finset.mem_union.1 hg with h | h
        · exact hS j (Finset.mem_insert_self j J) h
        · exact hT j (Finset.mem_insert_self j J) h
      have : ∃ k ∈ J, g ∈ I.graph.Eij x k := by
        rcases Finset.mem_union.1 hg2 with h | h
        · obtain ⟨k, hk, hgk⟩ := Finset.mem_biUnion.1 h
          exact ⟨k, hk, hS k (Finset.mem_insert_of_mem hk) hgk⟩
        · obtain ⟨k, hk, hgk⟩ := Finset.mem_biUnion.1 h
          exact ⟨k, hk, hT k (Finset.mem_insert_of_mem hk) hgk⟩
      obtain ⟨k, hk, hgk⟩ := this
      have := Eij_right_eq hgj hgk
      subst this; exact hj hk

lemma v_eq_blocks (x : Fin n) (Z : Finset (Fin m)) :
    I.v x Z = I.v x ((Finset.univ.erase x).biUnion fun j => Z ∩ I.graph.Eij x j) := by
  rw [I.supported x Z]
  congr 1
  rw [E_eq_biUnion, Finset.inter_biUnion]

/-- No envy through blocks: if every block of `Z` is dominated by a block `T j` and the union of
the `T j` is worth at most `w` for `x`, then `Z` is worth at most `w` for `x`. -/
lemma le_of_blocks (hI : I.Cancelable) (x : Fin n) (Z : Finset (Fin m))
    (T : Fin n → Finset (Fin m)) (hT : ∀ j, j ≠ x → T j ⊆ I.graph.Eij x j)
    (hle : ∀ j, j ≠ x → I.v x (Z ∩ I.graph.Eij x j) ≤ I.v x (T j)) (w : ℝ)
    (hw : I.v x ((Finset.univ.erase x).biUnion T) ≤ w) : I.v x Z ≤ w := by
  rw [v_eq_blocks x Z]
  refine le_trans (blockwise hI x _ _ T (fun j _ => Finset.inter_subset_right)
    (fun j hj => hT j (Finset.ne_of_mem_erase hj)) (fun j hj => hle j (Finset.ne_of_mem_erase hj))) hw

end Blockwise

end PKG_H
end EFXMultigraph




namespace EFXMultigraph
namespace PKG_H

variable {n m : ℕ}

/-! ## The dumping allocation of Lemma H.1 -/

/-- the parent of a resented agent (some agent resenting her) -/
noncomputable def par (R : Fin n → Fin n → Prop) (y : Fin n) : Fin n :=
  if h : ∃ z, R z y then h.choose else y

/-- a root different from `s` that resents somebody (exists when main case D does not apply) -/
noncomputable def rstar (R : Fin n → Fin n → Prop) (s : Fin n) : Fin n :=
  if h : ∃ z, z ≠ s ∧ ∃ w, R z w then h.choose else s

/-- the receiver of the good `g ∈ E_{x,y}` in the dumping phase -/
noncomputable def own (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (s : Fin n) (R : Fin n → Fin n → Prop) (x y : Fin n) (g : Fin m) : Fin n :=
  if ¬ (∃ z, R z x) ∧ ¬ (∃ z, R z y) then
    (if (X x ∩ Γ.Eij x y).Nonempty then (if g ∈ X x then x else y)
     else if (X y ∩ Γ.Eij x y).Nonempty then (if g ∈ X y then y else x)
     else (if g ∈ a x y then x else y))
  else if ¬ (∃ z, R z x) then
    (if par R y = x then (if g ∈ a y x then y else x) else (if g ∈ a x y then x else par R y))
  else if ¬ (∃ z, R z y) then
    (if par R x = y then (if g ∈ a x y then x else y) else (if g ∈ a y x then y else par R x))
  else
    (if par R x = par R y then
       (if par R x = s then (if g ∈ a x y then s else rstar R s)
        else (if g ∈ a x y then par R x else s))
     else if par R x ≠ s then (if g ∈ a x y then s else par R x)
     else (if g ∈ a y x then s else par R y))

noncomputable def owner (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (s : Fin n) (R : Fin n → Fin n → Prop) (g : Fin m) : Fin n :=
  own Γ a X s R (Quot.out (Γ.ends g)).1 (Quot.out (Γ.ends g)).2 g

noncomputable def dumpAlloc (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (s : Fin n) (R : Fin n → Fin n → Prop) : Alloc n m :=
  fun z => Finset.univ.filter fun g => owner Γ a X s R g = z

lemma mem_dump {Γ : Multigraph n m} {a : Fin n → Fin n → Finset (Fin m)} {X : Alloc n m}
    {s : Fin n} {R : Fin n → Fin n → Prop} {z : Fin n} {g : Fin m} :
    g ∈ dumpAlloc Γ a X s R z ↔ owner Γ a X s R g = z := by
  simp [dumpAlloc]

lemma owner_cases {Γ : Multigraph n m} {a : Fin n → Fin n → Finset (Fin m)} {X : Alloc n m}
    {s : Fin n} {R : Fin n → Fin n → Prop} {c d : Fin n} :
    ∃ c' d', ((c' = c ∧ d' = d) ∨ (c' = d ∧ d' = c)) ∧
      ∀ g ∈ Γ.Eij c d, owner Γ a X s R g = own Γ a X s R c' d' g := by
  refine ⟨(Quot.out (s(c, d) : Sym2 (Fin n))).1, (Quot.out (s(c, d) : Sym2 (Fin n))).2, ?_, ?_⟩
  · have h := Quot.out_eq (s(c, d) : Sym2 (Fin n))
    have h2 : s((Quot.out (s(c, d) : Sym2 (Fin n))).1, (Quot.out (s(c, d) : Sym2 (Fin n))).2) =
        s(c, d) := h
    exact Sym2.eq_iff.1 h2
  · intro g hg
    rw [mem_Eij] at hg
    simp only [owner, hg]

/-! ## Structural facts about simple height-one allocations -/

section Facts

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m)

lemma par_spec {y : Fin n} (hy : IsResented U X y) : Resents U X (par (Resents U X) y) y := by
  have hy' : ∃ z, Resents U X z y := hy
  unfold par; rw [dif_pos hy']; exact hy'.choose_spec

lemma par_ne {y : Fin n} (hy : IsResented U X y) : par (Resents U X) y ≠ y :=
  (par_spec U X hy).1

lemma par_root (hX : IsHeightOne U X) {y : Fin n} (hy : IsResented U X y) :
    ¬ IsResented U X (par (Resents U X) y) := by
  rintro ⟨z, hz⟩; exact hX.2 _ _ _ hz (par_spec U X hy)

lemma X_child (hX : IsHeightOne U X) {y : Fin n} (hy : IsResented U X y) :
    X y = U.a y (par (Resents U X) y) :=
  hX.1.2.2.2 _ _ (par_spec U X hy)

lemma child_leaf (hX : IsHeightOne U X) {y : Fin n} (hy : IsResented U X y) (w : Fin n) :
    ¬ Resents U X y w := by
  intro h; obtain ⟨z, hz⟩ := hy; exact hX.2 _ _ _ hz h

lemma resenter_root (hX : IsHeightOne U X) {y w : Fin n} (h : Resents U X y w) :
    ¬ IsResented U X y := by
  rintro ⟨z, hz⟩; exact hX.2 _ _ _ hz h

lemma par_eq (hI : I.Cancelable) (hX : IsBasic U X) {y z : Fin n} (h : Resents U X z y) :
    par (Resents U X) y = z :=
  observation_2_12 I hI U X hX y _ _ (par_spec U X ⟨z, h⟩) h

/-- every bundle of a simple allocation lies in one block and is a unit bundle of it -/
lemma bundle_block (hX : IsSimple U X) (c : Fin n) :
    X c = ∅ ∨ ∃ w, w ≠ c ∧ X c ⊆ I.graph.Eij c w ∧ IsUnitOf U c w (X c) := by
  rcases hX.2 c with h | ⟨w, hw, h | h⟩
  · exact Or.inl h
  · exact Or.inr ⟨w, hw, h ▸ a_sub U c w, Or.inl h⟩
  · exact Or.inr ⟨w, hw, h ▸ b_sub' U w c, Or.inr (Or.inr (Or.inr h))⟩

lemma bundle_in_block (hX : IsSimple U X) {c d : Fin n} (h : (X c ∩ I.graph.Eij c d).Nonempty) :
    X c ⊆ I.graph.Eij c d ∧ IsUnitOf U c d (X c) := by
  rcases bundle_block U X hX c with h0 | ⟨w, hw, hsub, hu⟩
  · rw [h0] at h; simp at h
  · obtain ⟨g, hg⟩ := h
    have := Eij_right_eq (hsub (Finset.mem_inter.1 hg).1) (Finset.mem_inter.1 hg).2
    subst this; exact ⟨hsub, hu⟩

lemma holder_end (hX : IsOrientation I.graph X) {z c d : Fin n} {g : Fin m} (hz : g ∈ X z)
    (hg : g ∈ I.graph.Eij c d) : z = c ∨ z = d := by
  have h1 := hX.2 z hz
  rw [mem_E] at h1; rw [mem_Eij] at hg; rw [hg] at h1
  exact Sym2.mem_iff.1 h1

lemma X_disj (hX : IsOrientation I.graph X) {c d : Fin n} (h : c ≠ d) : Disjoint (X c) (X d) :=
  hX.1 h

lemma mem_allocated {g : Fin m} : g ∈ allocated X ↔ ∃ z, g ∈ X z := by
  simp [allocated]

end Facts

end PKG_H
end EFXMultigraph




namespace EFXMultigraph
namespace PKG_H

variable {n m : ℕ}

lemma split_sub {E A : Finset (Fin m)} {f : Fin m → Fin n} {z1 z2 z : Fin n}
    (hf : ∀ g ∈ E, f g = if g ∈ A then z1 else z2) (h12 : z1 ≠ z2) :
    (z = z1 → ∀ g ∈ E, f g = z → g ∈ A) ∧ (z = z2 → ∀ g ∈ E, f g = z → g ∈ E \ A) ∧
      (z ≠ z1 → z ≠ z2 → ∀ g ∈ E, f g ≠ z) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl g hg hfg
    rw [hf g hg] at hfg; by_contra h; rw [if_neg h] at hfg; exact h12 hfg.symm
  · rintro rfl g hg hfg
    rw [hf g hg] at hfg
    refine Finset.mem_sdiff.2 ⟨hg, fun h => ?_⟩
    rw [if_pos h] at hfg; exact h12 hfg
  · intro h1 h2 g hg hfg
    rw [hf g hg] at hfg; split_ifs at hfg <;> [exact h1 hfg.symm; exact h2 hfg.symm]

section Own

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (s : Fin n)

lemma unit_compl {c d : Fin n} {B : Finset (Fin m)} (h : IsUnitOf U c d B) :
    IsUnitOf U c d (I.graph.Eij c d \ B) := by
  rcases h with h | h | h | h <;> subst h
  · right; left; exact (b_eq U c d).symm
  · left; exact (a_eq U c d).symm
  · right; right; right; rw [Eij_comm]; exact (b_eq U d c).symm
  · right; right; left; rw [Eij_comm]; exact (a_eq U d c).symm

/-- root–root blocks: one unit bundle `A` of the block goes to one end, the rest to the other. -/
lemma own_RR (hX : IsSimple U X) {c d : Fin n} (hcd : c ≠ d) (hc : ¬ IsResented U X c)
    (hd : ¬ IsResented U X d) :
    ∃ A, IsUnitOf U c d A ∧ ∀ g ∈ I.graph.Eij c d,
      own I.graph U.a X s (Resents U X) c d g = if g ∈ A then c else d := by
  have hc' : ¬ ∃ z, Resents U X z c := hc
  have hd' : ¬ ∃ z, Resents U X z d := hd
  by_cases h1 : (X c ∩ I.graph.Eij c d).Nonempty
  · refine ⟨X c, (bundle_in_block U X hX h1).2, fun g hg => ?_⟩
    unfold own; rw [if_pos ⟨hc', hd'⟩, if_pos h1]
  · by_cases h2 : (X d ∩ I.graph.Eij c d).Nonempty
    · have hb := bundle_in_block U X hX (c := d) (d := c) (by rwa [Eij_comm])
      refine ⟨I.graph.Eij c d \ X d, unit_compl U (by rw [Eij_comm] at *; exact hb.2.symm), ?_⟩
      intro g hg
      unfold own; rw [if_pos ⟨hc', hd'⟩, if_neg h1, if_pos h2]
      by_cases hgd : g ∈ X d
      · rw [if_pos hgd, if_neg (fun h => (Finset.mem_sdiff.1 h).2 hgd)]
      · rw [if_neg hgd, if_pos (Finset.mem_sdiff.2 ⟨hg, hgd⟩)]
    · refine ⟨U.a c d, Or.inl rfl, fun g hg => ?_⟩
      unfold own; rw [if_pos ⟨hc', hd'⟩, if_neg h1, if_neg h2]

lemma own_RR_keep (hX : IsBasic U X) {c d : Fin n} (hcd : c ≠ d) (hc : ¬ IsResented U X c)
    (hd : ¬ IsResented U X d) {g : Fin m} (hg : g ∈ X c) (hgE : g ∈ I.graph.Eij c d) :
    own I.graph U.a X s (Resents U X) c d g = c ∧ own I.graph U.a X s (Resents U X) d c g = c := by
  have hc' : ¬ ∃ z, Resents U X z c := hc
  have hd' : ¬ ∃ z, Resents U X z d := hd
  have hne : (X c ∩ I.graph.Eij c d).Nonempty := ⟨g, Finset.mem_inter.2 ⟨hg, hgE⟩⟩
  constructor
  · unfold own; rw [if_pos ⟨hc', hd'⟩, if_pos hne, if_pos hg]
  · have hgd : g ∉ X d := Finset.disjoint_left.1 (X_disj X hX.1 hcd) hg
    unfold own; rw [if_pos ⟨hd', hc'⟩]
    by_cases h1 : (X d ∩ I.graph.Eij d c).Nonempty
    · rw [if_pos h1, if_neg hgd]
    · rw [if_neg h1, if_pos (by rwa [Eij_comm] at hne), if_pos hg]

/-- the receiver of a good on a root–child edge (both orientations agree) -/
noncomputable def rcOwn (R : Fin n → Fin n → Prop) (c d : Fin n) (g : Fin m) : Fin n :=
  if par R d = c then (if g ∈ U.a d c then d else c) else (if g ∈ U.a c d then c else par R d)

lemma own_RC {c d : Fin n} (hc : ¬ IsResented U X c) (hd : IsResented U X d) (g : Fin m) :
    own I.graph U.a X s (Resents U X) c d g = rcOwn U (Resents U X) c d g ∧
      own I.graph U.a X s (Resents U X) d c g = rcOwn U (Resents U X) c d g := by
  have hc' : ¬ ∃ z, Resents U X z c := hc
  have hd' : ∃ z, Resents U X z d := hd
  constructor
  · unfold own rcOwn
    rw [if_neg (fun h => h.2 hd'), if_pos hc']
  · unfold own rcOwn
    rw [if_neg (fun h => h.1 hd'), if_neg (fun h => h hd'), if_pos hc']

/-- child–child blocks -/
lemma own_CC (hI : I.Cancelable) (hX : IsHeightOne U X)
    (hr : (∃ w, Resents U X s w) → rstar (Resents U X) s ≠ s ∧
      ∃ w, Resents U X (rstar (Resents U X) s) w)
    {c d : Fin n} (hcd : c ≠ d) (hc : IsResented U X c) (hd : IsResented U X d) (z : Fin n)
    (hzs : ¬ IsResented U X s) :
    (¬ IsResented U X z → ∃ B, IsUnitOf U c d B ∧
      ∀ g ∈ I.graph.Eij c d, own I.graph U.a X s (Resents U X) c d g = z → g ∈ B) ∧
    (z ≠ s → z ≠ par (Resents U X) c → ∃ B, (B = U.b c d ∨ B = U.b d c) ∧
      ∀ g ∈ I.graph.Eij c d, own I.graph U.a X s (Resents U X) c d g = z → g ∈ B) ∧
    (z ≠ s → z ≠ par (Resents U X) d → ∃ B, (B = U.b c d ∨ B = U.b d c) ∧
      ∀ g ∈ I.graph.Eij c d, own I.graph U.a X s (Resents U X) c d g = z → g ∈ B) ∧
    (z ≠ s → (∃ g ∈ I.graph.Eij c d, own I.graph U.a X s (Resents U X) c d g = z) →
      ∃ w, Resents U X z w) ∧
    (IsResented U X z → ∀ g ∈ I.graph.Eij c d, own I.graph U.a X s (Resents U X) c d g ≠ z) := by
  have hc' : ∃ z, Resents U X z c := hc
  have hd' : ∃ z, Resents U X z d := hd
  set p := par (Resents U X) c with hp
  set q := par (Resents U X) d with hq
  have hpc : Resents U X p c := par_spec U X hc
  have hqd : Resents U X q d := par_spec U X hd
  have hproot : ¬ IsResented U X p := resenter_root U X hX hpc
  have hqroot : ¬ IsResented U X q := resenter_root U X hX hqd
  have hown : ∀ g, own I.graph U.a X s (Resents U X) c d g =
      (if p = q then (if p = s then (if g ∈ U.a c d then s else rstar (Resents U X) s)
        else (if g ∈ U.a c d then p else s))
       else if p ≠ s then (if g ∈ U.a c d then s else p)
       else (if g ∈ U.a d c then s else q)) := by
    intro g; unfold own
    rw [if_neg (fun h => h.1 hc'), if_neg (fun h => h hc'), if_neg (fun h => h hd')]
  have hbcd : I.graph.Eij c d \ U.a c d = U.b c d := (b_eq U c d).symm
  have hbdc : I.graph.Eij c d \ U.a d c = U.b d c := by rw [Eij_comm]; exact (b_eq U d c).symm
  by_cases hpq : p = q
  · by_cases hps : p = s
    · have hrs := hr ⟨c, hps ▸ hpc⟩
      have hspl : ∀ g ∈ I.graph.Eij c d, own I.graph U.a X s (Resents U X) c d g =
          if g ∈ U.a c d then s else rstar (Resents U X) s := by
        intro g _; rw [hown g, if_pos hpq, if_pos hps]
      have hsp := split_sub (z := z) hspl hrs.1.symm
      have hrroot : ¬ IsResented U X (rstar (Resents U X) s) :=
        resenter_root U X hX hrs.2.choose_spec
      refine ⟨fun _ => ?_, fun hz1 hz2 => ?_, fun hz1 hz2 => ?_, fun hz1 ⟨g, hg, hgz⟩ => ?_,
        fun hzr g hg hgz => ?_⟩
      · by_cases h1 : z = s
        · exact ⟨_, Or.inl rfl, hsp.1 h1⟩
        · by_cases h2 : z = rstar (Resents U X) s
          · exact ⟨_, Or.inr (Or.inl rfl), by rw [← hbcd]; exact hsp.2.1 h2⟩
          · exact ⟨_, Or.inl rfl, fun g hg hgz => absurd hgz (hsp.2.2 h1 h2 g hg)⟩
      · by_cases h2 : z = rstar (Resents U X) s
        · exact ⟨_, Or.inl rfl, by rw [← hbcd]; exact hsp.2.1 h2⟩
        · exact ⟨_, Or.inl rfl, fun g hg hgz => absurd hgz (hsp.2.2 hz1 h2 g hg)⟩
      · by_cases h2 : z = rstar (Resents U X) s
        · exact ⟨_, Or.inl rfl, by rw [← hbcd]; exact hsp.2.1 h2⟩
        · exact ⟨_, Or.inl rfl, fun g hg hgz => absurd hgz (hsp.2.2 hz1 h2 g hg)⟩
      · by_cases h2 : z = rstar (Resents U X) s
        · rw [h2]; exact hrs.2
        · exact absurd hgz (hsp.2.2 hz1 h2 g hg)
      · rw [hspl g hg] at hgz; split_ifs at hgz
        · exact hzs (hgz ▸ hzr)
        · exact hrroot (hgz ▸ hzr)
    · have hspl : ∀ g ∈ I.graph.Eij c d, own I.graph U.a X s (Resents U X) c d g =
          if g ∈ U.a c d then p else s := by
        intro g _; rw [hown g, if_pos hpq, if_neg hps]
      have hsp := split_sub (z := z) hspl hps
      refine ⟨fun _ => ?_, fun hz1 hz2 => ?_, fun hz1 hz2 => ?_, fun hz1 ⟨g, hg, hgz⟩ => ?_,
        fun hzr g hg hgz => ?_⟩
      · by_cases h1 : z = p
        · exact ⟨_, Or.inl rfl, hsp.1 h1⟩
        · by_cases h2 : z = s
          · exact ⟨_, Or.inr (Or.inl rfl), by rw [← hbcd]; exact hsp.2.1 h2⟩
          · exact ⟨_, Or.inl rfl, fun g hg hgz => absurd hgz (hsp.2.2 h1 h2 g hg)⟩
      · exact ⟨_, Or.inl rfl, fun g hg hgz => absurd hgz (hsp.2.2 hz2 hz1 g hg)⟩
      · exact ⟨_, Or.inl rfl, fun g hg hgz => absurd hgz (hsp.2.2 (hpq ▸ hz2) hz1 g hg)⟩
      · by_cases h1 : z = p
        · rw [h1]; exact ⟨c, hpc⟩
        · exact absurd hgz (hsp.2.2 h1 hz1 g hg)
      · rw [hspl g hg] at hgz; split_ifs at hgz
        · exact hproot (hgz ▸ hzr)
        · exact hzs (hgz ▸ hzr)
  · by_cases hps : p ≠ s
    · have hspl : ∀ g ∈ I.graph.Eij c d, own I.graph U.a X s (Resents U X) c d g =
          if g ∈ U.a c d then s else p := by
        intro g _; rw [hown g, if_neg hpq, if_pos hps]
      have hsp := split_sub (z := z) hspl (Ne.symm hps)
      refine ⟨fun _ => ?_, fun hz1 hz2 => ?_, fun hz1 hz2 => ?_, fun hz1 ⟨g, hg, hgz⟩ => ?_,
        fun hzr g hg hgz => ?_⟩
      · by_cases h1 : z = s
        · exact ⟨_, Or.inl rfl, hsp.1 h1⟩
        · by_cases h2 : z = p
          · exact ⟨_, Or.inr (Or.inl rfl), by rw [← hbcd]; exact hsp.2.1 h2⟩
          · exact ⟨_, Or.inl rfl, fun g hg hgz => absurd hgz (hsp.2.2 h1 h2 g hg)⟩
      · exact ⟨_, Or.inl rfl, fun g hg hgz => absurd hgz (hsp.2.2 hz1 hz2 g hg)⟩
      · by_cases h2 : z = p
        · exact ⟨_, Or.inl rfl, by rw [← hbcd]; exact hsp.2.1 h2⟩
        · exact ⟨_, Or.inl rfl, fun g hg hgz => absurd hgz (hsp.2.2 hz1 h2 g hg)⟩
      · by_cases h1 : z = p
        · rw [h1]; exact ⟨c, hpc⟩
        · exact absurd hgz (hsp.2.2 hz1 h1 g hg)
      · rw [hspl g hg] at hgz; split_ifs at hgz
        · exact hzs (hgz ▸ hzr)
        · exact hproot (hgz ▸ hzr)
    · push Not at hps
      have hqs : q ≠ s := fun h => hpq (hps.trans h.symm)
      have hspl : ∀ g ∈ I.graph.Eij c d, own I.graph U.a X s (Resents U X) c d g =
          if g ∈ U.a d c then s else q := by
        intro g _; rw [hown g, if_neg hpq, if_neg (not_not.2 hps)]
      have hsp := split_sub (z := z) hspl (Ne.symm hqs)
      refine ⟨fun _ => ?_, fun hz1 hz2 => ?_, fun hz1 hz2 => ?_, fun hz1 ⟨g, hg, hgz⟩ => ?_,
        fun hzr g hg hgz => ?_⟩
      · by_cases h1 : z = s
        · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), hsp.1 h1⟩
        · by_cases h2 : z = q
          · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), by rw [← hbdc]; exact hsp.2.1 h2⟩
          · exact ⟨_, Or.inl rfl, fun g hg hgz => absurd hgz (hsp.2.2 h1 h2 g hg)⟩
      · by_cases h2 : z = q
        · exact ⟨_, Or.inr rfl, by rw [← hbdc]; exact hsp.2.1 h2⟩
        · exact ⟨_, Or.inl rfl, fun g hg hgz => absurd hgz (hsp.2.2 hz1 h2 g hg)⟩
      · exact ⟨_, Or.inl rfl, fun g hg hgz => absurd hgz (hsp.2.2 hz1 hz2 g hg)⟩
      · by_cases h1 : z = q
        · rw [h1]; exact ⟨d, hqd⟩
        · exact absurd hgz (hsp.2.2 hz1 h1 g hg)
      · rw [hspl g hg] at hgz; split_ifs at hgz
        · exact hzs (hgz ▸ hzr)
        · exact hqroot (hgz ▸ hzr)

end Own

end PKG_H
end EFXMultigraph




namespace EFXMultigraph
namespace PKG_H

variable {n m : ℕ}

section OwnerLevel

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (s : Fin n)


lemma ends_rep (g : Fin m) : ∃ c d, c ≠ d ∧ g ∈ I.graph.Eij c d := by
  obtain ⟨⟨c, d⟩, h⟩ := Quot.exists_rep (I.graph.ends g)
  have h' : I.graph.ends g = s(c, d) := h.symm
  refine ⟨c, d, fun hcd => I.graph.loopless g ?_, mem_Eij.2 h'⟩
  rw [h', hcd]; exact Sym2.mk_isDiag_iff.2 rfl

lemma O_RR (hX : IsSimple U X) {c d : Fin n} (hcd : c ≠ d) (hc : ¬ IsResented U X c)
    (hd : ¬ IsResented U X d) :
    (∀ z, z ≠ c → z ≠ d → ∀ g ∈ I.graph.Eij c d, (owner I.graph U.a X s (Resents U X)) g ≠ z) ∧
    (∀ z, ∃ B, IsUnitOf U c d B ∧ ∀ g ∈ I.graph.Eij c d, (owner I.graph U.a X s (Resents U X)) g = z → g ∈ B) ∧
    (∀ g, g ∈ X c → g ∈ I.graph.Eij c d → (owner I.graph U.a X s (Resents U X)) g = c) := by
  obtain ⟨c', d', hor, hown⟩ := owner_cases (Γ := I.graph) (a := U.a) (X := X) (s := s)
    (R := Resents U X) (c := c) (d := d)
  have key : ∃ A z1 z2, IsUnitOf U c d A ∧ ((z1 = c ∧ z2 = d) ∨ (z1 = d ∧ z2 = c)) ∧
      ∀ g ∈ I.graph.Eij c d, (owner I.graph U.a X s (Resents U X)) g = if g ∈ A then z1 else z2 := by
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨A, hA, hsp⟩ := own_RR U X s hX hcd hc hd
      exact ⟨A, c', d', hA, Or.inl ⟨rfl, rfl⟩, fun g hg => (hown g hg).trans (hsp g hg)⟩
    · obtain ⟨A, hA, hsp⟩ := own_RR U X s hX (Ne.symm hcd) hd hc
      exact ⟨A, c', d', hA.symm, Or.inr ⟨rfl, rfl⟩,
        fun g hg => (hown g hg).trans (hsp g (by rwa [Eij_comm]))⟩
  obtain ⟨A, z1, z2, hA, hz, hsp⟩ := key
  have h12 : z1 ≠ z2 := by rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hcd; exact Ne.symm hcd]
  refine ⟨fun z h1 h2 g hg => ?_, fun z => ?_, fun g hg hgE => ?_⟩
  · have := (split_sub (z := z) hsp h12).2.2
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this h1 h2 g hg
    · exact this h2 h1 g hg
  · have hs := split_sub (z := z) hsp h12
    by_cases h1 : z = z1
    · exact ⟨A, hA, hs.1 h1⟩
    · by_cases h2 : z = z2
      · exact ⟨_, unit_compl U hA, hs.2.1 h2⟩
      · exact ⟨A, hA, fun g hg hgz => absurd hgz (hs.2.2 h1 h2 g hg)⟩
  · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hown g hgE]; exact (own_RR_keep U X s hX.1 hcd hc hd hg hgE).1
    · rw [hown g hgE]; exact (own_RR_keep U X s hX.1 hcd hc hd hg hgE).2

lemma O_RC {c d : Fin n} (hc : ¬ IsResented U X c) (hd : IsResented U X d) :
    ∀ g ∈ I.graph.Eij c d, (owner I.graph U.a X s (Resents U X)) g = rcOwn U (Resents U X) c d g := by
  obtain ⟨c', d', hor, hown⟩ := owner_cases (Γ := I.graph) (a := U.a) (X := X) (s := s)
    (R := Resents U X) (c := c) (d := d)
  intro g hg
  rw [hown g hg]
  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (own_RC U X s hc hd g).1
  · exact (own_RC U X s hc hd g).2

lemma O_CC (hI : I.Cancelable) (hX : IsHeightOne U X)
    (hr : (∃ w, Resents U X s w) → rstar (Resents U X) s ≠ s ∧
      ∃ w, Resents U X (rstar (Resents U X) s) w)
    {c d : Fin n} (hcd : c ≠ d) (hc : IsResented U X c) (hd : IsResented U X d) (z : Fin n)
    (hzs : ¬ IsResented U X s) :
    (¬ IsResented U X z → ∃ B, IsUnitOf U c d B ∧ ∀ g ∈ I.graph.Eij c d, (owner I.graph U.a X s (Resents U X)) g = z → g ∈ B) ∧
    (z ≠ s → z ≠ par (Resents U X) c → ∃ B, (B = U.b c d ∨ B = U.b d c) ∧
      ∀ g ∈ I.graph.Eij c d, (owner I.graph U.a X s (Resents U X)) g = z → g ∈ B) ∧
    (z ≠ s → (∃ g ∈ I.graph.Eij c d, (owner I.graph U.a X s (Resents U X)) g = z) → ∃ w, Resents U X z w) ∧
    (IsResented U X z → ∀ g ∈ I.graph.Eij c d, (owner I.graph U.a X s (Resents U X)) g ≠ z) := by
  obtain ⟨c', d', hor, hown⟩ := owner_cases (Γ := I.graph) (a := U.a) (X := X) (s := s)
    (R := Resents U X) (c := c) (d := d)
  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := own_CC U X s hI hX hr hcd hc hd z hzs
    refine ⟨fun hz => ?_, fun hz1 hz2 => ?_, fun hz1 ⟨g, hg, hgz⟩ => ?_, fun hz g hg => ?_⟩
    · obtain ⟨B, hB, hsub⟩ := h1 hz
      exact ⟨B, hB, fun g hg hgz => hsub g hg (by rw [← hown g hg]; exact hgz)⟩
    · obtain ⟨B, hB, hsub⟩ := h2 hz1 hz2
      exact ⟨B, hB, fun g hg hgz => hsub g hg (by rw [← hown g hg]; exact hgz)⟩
    · exact h4 hz1 ⟨g, hg, by rw [← hown g hg]; exact hgz⟩
    · rw [hown g hg]; exact h5 hz g hg
  · have hg' : ∀ g, g ∈ I.graph.Eij d' c' → g ∈ I.graph.Eij c' d' := fun g hg => by
      rwa [Eij_comm]
    obtain ⟨h1, h2, h3, h4, h5⟩ := own_CC U X s hI hX hr (Ne.symm hcd) hd hc z hzs
    refine ⟨fun hz => ?_, fun hz1 hz2 => ?_, fun hz1 ⟨g, hg, hgz⟩ => ?_, fun hz g hg => ?_⟩
    · obtain ⟨B, hB, hsub⟩ := h1 hz
      exact ⟨B, hB.symm, fun g hg hgz => hsub g (hg' g hg) (by rw [← hown g hg]; exact hgz)⟩
    · obtain ⟨B, hB, hsub⟩ := h3 hz1 hz2
      exact ⟨B, hB.symm, fun g hg hgz => hsub g (hg' g hg) (by rw [← hown g hg]; exact hgz)⟩
    · exact h4 hz1 ⟨g, hg' g hg, by rw [← hown g hg]; exact hgz⟩
    · rw [hown g hg]; exact h5 hz g (hg' g hg)

end OwnerLevel

end PKG_H
end EFXMultigraph




namespace EFXMultigraph
namespace PKG_H

variable {n m : ℕ}

section Main

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (s t : Fin n)


lemma rstar_spec (hD : ¬ CondD U X) (hs : ∃ w, Resents U X s w) :
    rstar (Resents U X) s ≠ s ∧ ∃ w, Resents U X (rstar (Resents U X) s) w := by
  have h : ∃ z, z ≠ s ∧ ∃ w, Resents U X z w := by
    unfold CondD at hD; push Not at hD
    obtain ⟨p, p', hp, hp', hne⟩ := hD
    by_cases hps : p = s
    · exact ⟨p', fun h => hne (hps.trans h.symm), hp'⟩
    · exact ⟨p, hps, hp⟩
  unfold rstar; rw [dif_pos h]; exact h.choose_spec

lemma Aset_a {x j : Fin n} (hne : j ≠ x) (hxj : X x ∩ I.graph.Eij x j = ∅)
    (hjx : X j ∩ I.graph.Eij x j = ∅) : U.a x j ⊆ Aset U X x := by
  intro g hg; unfold Aset
  refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨j, ?_, hg⟩)
  simp [hne, hxj, hjx]

lemma Aset_b {x j : Fin n} (hne : j ≠ x) (hxj : X x ∩ I.graph.Eij x j = ∅)
    (hjx : (X j ∩ I.graph.Eij x j).Nonempty) : I.graph.Eij x j \ X j ⊆ Aset U X x := by
  intro g hg; unfold Aset
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, ?_, hg⟩)
  simp [hne, hxj, hjx]

lemma Dset_b {x j : Fin n} (hj : IsResented U X j) : U.b j x ⊆ Dset U X x := by
  intro g hg; unfold Dset
  exact Finset.mem_biUnion.2 ⟨j, by simp [resentedSet, hj], hg⟩

lemma L_child (hI : I.Cancelable) (hX : IsSimpleHeightOne U X) (hD : ¬ CondD U X)
    (hs : ¬ IsResented U X s) {z : Fin n} (hz : IsResented U X z) : (dumpAlloc I.graph U.a X s (Resents U X)) z = X z := by
  have hXc := X_child U X hX.2 hz
  ext g; rw [mem_dump]
  constructor
  · intro hgz
    obtain ⟨c, d, hcd, hg⟩ := ends_rep (I := I) g
    by_cases hc : IsResented U X c
    · by_cases hd : IsResented U X d
      · exact absurd hgz ((O_CC U X s hI hX.2 (rstar_spec U X s hD) hcd hc hd z hs).2.2.2 hz g hg)
      · rw [O_RC U X s hd hc g (by rwa [Eij_comm])] at hgz
        unfold rcOwn at hgz
        split_ifs at hgz with h1 h2 h3
        · subst hgz; rw [hXc, h1]; exact h2
        · exact absurd (hgz ▸ hz) hd
        · exact absurd (hgz ▸ hz) hd
        · exact absurd (hgz ▸ hz) (par_root U X hX.2 hc)
    · by_cases hd : IsResented U X d
      · rw [O_RC U X s hc hd g hg] at hgz
        unfold rcOwn at hgz
        split_ifs at hgz with h1 h2 h3
        · subst hgz; rw [hXc, h1]; exact h2
        · exact absurd (hgz ▸ hz) hc
        · exact absurd (hgz ▸ hz) hc
        · exact absurd (hgz ▸ hz) (par_root U X hX.2 hd)
      · have := (O_RR U X s hX.1 hcd hc hd).1 z (fun h => hc (h ▸ hz)) (fun h => hd (h ▸ hz)) g hg
        exact absurd hgz this
  · intro hg
    rw [hXc] at hg
    have hp := par_root U X hX.2 hz
    have hgE : g ∈ I.graph.Eij (par (Resents U X) z) z := a_sub' U _ _ hg
    rw [O_RC U X s hp hz g hgE]
    unfold rcOwn; rw [if_pos rfl, if_pos hg]

lemma L_mono (hX : IsSimpleHeightOne U X) {c : Fin n} (hc : ¬ IsResented U X c) :
    I.v c (X c) ≤ I.v c ((dumpAlloc I.graph U.a X s (Resents U X)) c) := by
  rcases hX.1.2 c with h0 | ⟨w, hw, hcw⟩
  · rw [h0]; exact v_empty_le c _
  · have hsub : X c ⊆ I.graph.Eij c w := by
      rcases hcw with h | h <;> rw [h]
      · exact a_sub U c w
      · exact b_sub' U w c
    have hunit : IsUnitOf U c w (X c) := by
      rcases hcw with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
    by_cases hwr : IsResented U X w
    · by_cases hpw : par (Resents U X) w = c
      · apply v_mono
        intro g hg
        rw [mem_dump, O_RC U X s hc hwr g (hsub hg)]
        have hgw : g ∉ U.a w c := by
          intro h
          have hXw : X w = U.a w c := by rw [X_child U X hX.2 hwr, hpw]
          exact Finset.disjoint_left.1 (X_disj X hX.1.1.1 (Ne.symm hw)) hg (hXw ▸ h)
        unfold rcOwn; rw [if_pos hpw, if_neg hgw]
      · refine le_trans (v_unit_le U hunit) (v_mono c ?_)
        intro g hg
        rw [mem_dump, O_RC U X s hc hwr g (a_sub U c w hg)]
        unfold rcOwn; rw [if_neg hpw, if_pos hg]
    · apply v_mono
      intro g hg
      rw [mem_dump]
      exact (O_RR U X s hX.1 (Ne.symm hw) hc hwr).2.2 g hg (hsub hg)

lemma L_mono' (hI : I.Cancelable) (hX : IsSimpleHeightOne U X) (hD : ¬ CondD U X)
    (hs : ¬ IsResented U X s) (c : Fin n) : I.v c (X c) ≤ I.v c ((dumpAlloc I.graph U.a X s (Resents U X)) c) := by
  by_cases hc : IsResented U X c
  · rw [L_child U X s hI hX hD hs hc]
  · exact L_mono U X s hX hc

end Main

end PKG_H
end EFXMultigraph




namespace EFXMultigraph
namespace PKG_H

variable {n m : ℕ}

section Envy

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (s t : Fin n)


/-- the part of `X'_y` in the block `E_{x,j}` -/
lemma inter_sub_of {y x j : Fin n} {B : Finset (Fin m)}
    (h : ∀ g ∈ I.graph.Eij x j, (owner I.graph U.a X s (Resents U X)) g = y → g ∈ B) : (dumpAlloc I.graph U.a X s (Resents U X)) y ∩ I.graph.Eij x j ⊆ B := by
  intro g hg
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hg
  exact h g h2 (mem_dump.1 h1)

lemma inter_empty_of {y x j : Fin n}
    (h : ∀ g ∈ I.graph.Eij x j, (owner I.graph U.a X s (Resents U X)) g ≠ y) : (dumpAlloc I.graph U.a X s (Resents U X)) y ∩ I.graph.Eij x j = ∅ := by
  ext g; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro h1 h2; exact h g h2 (mem_dump.1 h1)

/-- Root envying a root (no envy). -/
lemma N1 (hI : I.Cancelable) (hX : IsSimpleHeightOne U X) (hF : ¬ CondF U X)
    {x y : Fin n} (hxy : x ≠ y) (hx : ¬ IsResented U X x) (hy : ¬ IsResented U X y) :
    I.v x ((dumpAlloc I.graph U.a X s (Resents U X)) y) ≤ I.v x ((dumpAlloc I.graph U.a X s (Resents U X)) x) := by
  -- block facts
  have B1 : ∃ B, IsUnitOf U x y B ∧ (dumpAlloc I.graph U.a X s (Resents U X)) y ∩ I.graph.Eij x y ⊆ B := by
    obtain ⟨B, hB, h⟩ := (O_RR U X s hX.1 hxy hx hy).2.1 y
    exact ⟨B, hB, inter_sub_of U X s h⟩
  have B2 : ∀ j, j ≠ x → j ≠ y → ¬ IsResented U X j → (dumpAlloc I.graph U.a X s (Resents U X)) y ∩ I.graph.Eij x j = ∅ := by
    intro j hjx hjy hj
    exact inter_empty_of U X s ((O_RR U X s hX.1 (Ne.symm hjx) hx hj).1 y (Ne.symm hxy) (Ne.symm hjy))
  have B3 : ∀ j, IsResented U X j → par (Resents U X) j = y →
      (dumpAlloc I.graph U.a X s (Resents U X)) y ∩ I.graph.Eij x j ⊆ U.b x j ∧ U.a x j ⊆ (dumpAlloc I.graph U.a X s (Resents U X)) x := by
    intro j hj hpj
    have hpx : par (Resents U X) j ≠ x := fun h => hxy (h.symm.trans hpj)
    constructor
    · apply inter_sub_of U X s
      intro g hg hgy
      rw [O_RC U X s hx hj g hg] at hgy
      unfold rcOwn at hgy; rw [if_neg hpx] at hgy
      split_ifs at hgy with h1
      · exact absurd hgy hxy
      · rw [b_eq]; exact Finset.mem_sdiff.2 ⟨hg, h1⟩
    · intro g hg
      rw [mem_dump, O_RC U X s hx hj g (a_sub U x j hg)]
      unfold rcOwn; rw [if_neg hpx, if_pos hg]
  have B4 : ∀ j, j ≠ x → IsResented U X j → par (Resents U X) j ≠ y →
      (dumpAlloc I.graph U.a X s (Resents U X)) y ∩ I.graph.Eij x j = ∅ := by
    intro j hjx hj hpj
    apply inter_empty_of U X s
    intro g hg hgy
    rw [O_RC U X s hx hj g hg] at hgy
    unfold rcOwn at hgy
    split_ifs at hgy
    · exact hy (hgy ▸ hj)
    · exact hxy hgy
    · exact hxy hgy
    · exact hpj hgy
  -- the dominating blocks used in the second case
  let T : Fin n → Finset (Fin m) := fun j =>
    if j = y then U.a x y else if IsResented U X j ∧ par (Resents U X) j = y then U.b j x else ∅
  have hT : ∀ j, j ≠ x → T j ⊆ I.graph.Eij x j := by
    intro j hjx; simp only [T]
    split_ifs with h1 h2
    · subst h1; exact a_sub U x j
    · exact b_sub' U j x
    · exact Finset.empty_subset _
  have hTle : ∀ j, j ≠ x → I.v x ((dumpAlloc I.graph U.a X s (Resents U X)) y ∩ I.graph.Eij x j) ≤ I.v x (T j) := by
    intro j hjx
    simp only [T]
    split_ifs with h1 h2
    · subst h1
      obtain ⟨B, hB, hsub⟩ := B1
      exact le_trans (v_mono x hsub) (v_unit_le U hB)
    · exact le_trans (v_mono x (B3 j h2.1 h2.2).1) (v_bij_le_bji U x j)
    · by_cases hjr : IsResented U X j
      · have hpj : par (Resents U X) j ≠ y := fun h => h2 ⟨hjr, h⟩
        rw [B4 j hjx hjr hpj]
      · rw [B2 j hjx h1 hjr]
  have hTsub : (Finset.univ.erase x).biUnion T ⊆ U.a x y ∪ Dset U X x := by
    rw [Finset.biUnion_subset]
    intro j _
    simp only [T]
    split_ifs with h1 h2
    · exact Finset.subset_union_left
    · exact le_trans (Dset_b U X h2.1) Finset.subset_union_right
    · exact Finset.empty_subset _
  have hmono := L_mono U X s hX hx
  have hnr : I.v x (U.a x y) ≤ I.v x (X x) := by
    by_contra h; exact hy ⟨x, hxy, lt_of_not_ge h⟩
  by_cases hch : ∃ w, Resents U X y w
  · obtain ⟨w, hw⟩ := hch
    have hwr : IsResented U X w := ⟨y, hw⟩
    have hFi : Possesses I.graph X x y (U.a x y) ∨
        I.v x (U.a x y ∪ Dset U X x) ≤ I.v x (X x) := by
      by_contra hcon
      push Not at hcon
      apply hF
      refine ⟨w, y, x, ?_, hw, hx, hcon.1, hcon.2⟩
      have hwy : w ≠ y := hw.1.symm
      have hwx : w ≠ x := fun h => hx (h ▸ hwr)
      simp [hwy, hwx, Ne.symm hxy]
    rcases hFi with hP | hQ
    · -- x possesses a_{x,y}: compare blockwise with `X'_x`
      apply le_of_blocks hI x ((dumpAlloc I.graph U.a X s (Resents U X)) y) (fun j => (dumpAlloc I.graph U.a X s (Resents U X)) x ∩ I.graph.Eij x j)
        (fun j _ => Finset.inter_subset_right)
      · intro j hjx
        by_cases h1 : j = y
        · subst h1
          obtain ⟨B, hB, hsub⟩ := B1
          refine le_trans (v_mono x hsub) (le_trans (v_unit_le U hB) (v_mono x ?_))
          intro g hg
          have hgX : g ∈ X x ∩ I.graph.Eij x j := by rw [hP.2]; exact hg
          refine Finset.mem_inter.2 ⟨?_, (Finset.mem_inter.1 hgX).2⟩
          rw [mem_dump]
          exact (O_RR U X s hX.1 hxy hx hy).2.2 g (Finset.mem_inter.1 hgX).1
            (Finset.mem_inter.1 hgX).2
        · by_cases hjr : IsResented U X j
          · by_cases hpj : par (Resents U X) j = y
            · obtain ⟨h3, h4⟩ := B3 j hjr hpj
              exact le_trans (v_mono x h3) (le_trans (v_b_le_a U x j)
                (v_mono x (Finset.subset_inter h4 (a_sub U x j))))
            · rw [B4 j hjx hjr hpj]; exact v_empty_le x _
          · rw [B2 j hjx h1 hjr]; exact v_empty_le x _
      · rw [← v_eq_blocks x ((dumpAlloc I.graph U.a X s (Resents U X)) x)]
    · exact le_of_blocks hI x ((dumpAlloc I.graph U.a X s (Resents U X)) y) T hT hTle _
        (le_trans (v_mono x hTsub) (le_trans hQ hmono))
  · -- y resents nobody: only the block `E_{x,y}` contributes
    have hTsub' : (Finset.univ.erase x).biUnion T ⊆ U.a x y := by
      rw [Finset.biUnion_subset]
      intro j _
      simp only [T]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨j, h2.2 ▸ par_spec U X h2.1⟩ hch
      · exact Finset.empty_subset _
    exact le_of_blocks hI x ((dumpAlloc I.graph U.a X s (Resents U X)) y) T hT hTle _
      (le_trans (v_mono x hTsub') (le_trans hnr hmono))

end Envy

end PKG_H
end EFXMultigraph




namespace EFXMultigraph
namespace PKG_H

variable {n m : ℕ}

section Envy2

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (s t : Fin n)


lemma unitary_free (hX : IsSimpleHeightOne U X) (x : Fin n) {B : Finset (Fin m)} {i j : Fin n}
    (hij : i ≠ j) (hB : B = U.a i j ∨ B = U.b i j) (hfree : Disjoint B (allocated X)) :
    I.v x B ≤ I.v x (X x) :=
  (hX.1.1.2.1 x).2 B ⟨i, j, hij, hB⟩ hfree

lemma free_of {B : Finset (Fin m)} (h : ∀ g ∈ B, ∀ z, g ∉ X z) : Disjoint B (allocated X) := by
  rw [Finset.disjoint_left]; intro g hg hga
  obtain ⟨z, hz⟩ := (mem_allocated X).1 hga
  exact h g hg z hz

/-- the child's bundle lies in the block towards her parent -/
lemma child_block (hX : IsSimpleHeightOne U X) {x j : Fin n} (hx : IsResented U X x)
    (hj : j ≠ par (Resents U X) x) : X x ∩ I.graph.Eij x j = ∅ := by
  rw [X_child U X hX.2 hx]
  exact Finset.disjoint_iff_inter_eq_empty.1
    (Finset.disjoint_of_subset_left (a_sub U _ _) (Eij_disj I.graph (Ne.symm hj)))

lemma Fact (hI : I.Cancelable) (hX : IsSimpleHeightOne U X) {x y : Fin n}
    (hx : IsResented U X x) (hy : ¬ IsResented U X y) (hyr : y ≠ par (Resents U X) x) :
    I.v x (U.a y x) ≤ I.v x (X x) := by
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  have hxE := child_block U X hX hx hyr
  -- goods of `E_{x,y}` are held only by `x` or `y`, and `x` holds none
  have hholder : ∀ g ∈ I.graph.Eij x y, ∀ z, g ∈ X z → z = y := by
    intro g hg z hz
    rcases holder_end X hX.1.1.1 hz hg with h | h
    · subst h
      have : g ∈ X z ∩ I.graph.Eij z y := Finset.mem_inter.2 ⟨hz, hg⟩
      rw [hxE] at this; simp at this
    · exact h
  rcases hX.1.2 y with h0 | ⟨w, hw, hyw⟩
  · apply unitary_free U X hX x (Ne.symm hxy) (Or.inl rfl)
    apply free_of; intro g hg z hz
    have := hholder g (a_sub' U y x hg) z hz; subst this; rw [h0] at hz; simp at hz
  · by_cases hwx : w = x
    · subst hwx
      rcases hyw with h | h
      · -- `y` holds `a_{y,x}`: no envy in a basic allocation
        rw [← h]
        by_contra hlt; push Not at hlt
        exact child_leaf U X hX.2 hx y
          (lemma_2_8 I hI U X ⟨hX.1.1.1, hX.1.1.2.1⟩ y w hxy hlt)
      · -- `y` holds `b_{x,y}`: then `a_{x,y}` is free
        refine le_trans (v_aji_le U w y) (unitary_free U X hX w (Ne.symm (Ne.symm hxy))
          (Or.inl rfl) (free_of X fun g hg z hz => ?_))
        have := hholder g (a_sub U w y hg) z hz; subst this
        rw [h] at hz
        exact Finset.disjoint_left.1 (U.disjoint w z) hg hz
    · apply unitary_free U X hX x (Ne.symm hxy) (Or.inl rfl)
      apply free_of; intro g hg z hz
      have := hholder g (a_sub' U y x hg) z hz; subst this
      have hsub : X z ⊆ I.graph.Eij z w := by
        rcases hyw with h | h <;> rw [h]
        · exact a_sub U z w
        · exact b_sub' U w z
      exact hwx (Eij_right_eq (hsub hz) (a_sub U z x hg))

/-- A child does not envy a root. -/
lemma N2 (hI : I.Cancelable) (hX : IsSimpleHeightOne U X) (hst : IsSupportPair U X s t)
    (hC : ¬ CondC U X) (hD : ¬ CondD U X) (hE : ¬ CondE U X)
    {x y : Fin n} (hx : IsResented U X x) (hy : ¬ IsResented U X y) :
    I.v x ((dumpAlloc I.graph U.a X s (Resents U X)) y) ≤ I.v x ((dumpAlloc I.graph U.a X s (Resents U X)) x) := by
  have hs : ¬ IsResented U X s := hst.2.1
  have hr := rstar_spec U X s hD
  set r := par (Resents U X) x with hrdef
  have hrx : Resents U X r x := par_spec U X hx
  have hrroot : ¬ IsResented U X r := resenter_root U X hX.2 hrx
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  have hXDx : (dumpAlloc I.graph U.a X s (Resents U X)) x = X x := L_child U X s hI hX hD hs hx
  rw [hXDx]
  have hEx : I.v x (Aset U X x ∪ U.b r x) ≤ I.v x (X x) := by
    by_contra h; exact hE ⟨x, r, hrx, lt_of_not_ge h⟩
  -- blocks towards children
  have Bch : ∀ j, j ≠ x → IsResented U X j → ∀ z, ¬ IsResented U X z →
      I.v x ((dumpAlloc I.graph U.a X s (Resents U X)) z ∩ I.graph.Eij x j) ≤ I.v x (U.a x j) ∧ U.a x j ⊆ Aset U X x := by
    intro j hjx hj z hz
    obtain ⟨B, hB, hsub⟩ := (O_CC U X s hI hX.2 hr (Ne.symm hjx) hx hj z hs).1 hz
    refine ⟨le_trans (v_mono x (inter_sub_of U X s hsub)) (v_unit_le U hB), ?_⟩
    apply Aset_a U X hjx
    · exact child_block U X hX hx (fun h => hrroot (by rw [hrdef, ← h]; exact hj))
    · rw [Eij_comm]
      exact child_block U X hX hj (fun h => (resenter_root U X hX.2 (par_spec U X hj)) (h ▸ hx))
  -- the block `E_{x,j}` for a root `j`: receivers are `j` and `r` (or `x` if `j = r`)
  have Broot : ∀ j, ¬ IsResented U X j → ∀ g ∈ I.graph.Eij x j,
      (owner I.graph U.a X s (Resents U X)) g = rcOwn U (Resents U X) j x g := fun j hj g hg =>
    O_RC U X s hj hx g (by rwa [Eij_comm])
  by_cases hyr : y = r
  · -- the parent
    subst hyr
    let T : Fin n → Finset (Fin m) := fun j => if j = r then U.b r x else Aset U X x ∩ I.graph.Eij x j
    apply le_of_blocks hI x _ T
    · intro j hjx; simp only [T]; split_ifs with h
      · subst h; exact b_sub' U _ _
      · exact Finset.inter_subset_right
    · intro j hjx
      simp only [T]
      split_ifs with h
      · subst h
        refine le_trans (v_mono x ?_) (v_bij_le_bji U x _)
        apply inter_sub_of U X s
        intro g hg hgz
        rw [Broot _ hrroot g hg] at hgz
        unfold rcOwn at hgz; rw [if_pos rfl] at hgz
        split_ifs at hgz with h1
        · exact absurd hgz hxy
        · rw [b_eq]; exact Finset.mem_sdiff.2 ⟨hg, h1⟩
      · by_cases hj : IsResented U X j
        · obtain ⟨h1, h2⟩ := Bch j hjx hj _ hrroot
          exact le_trans h1 (v_mono x (Finset.subset_inter h2 (a_sub U x j)))
        · -- root `j ≠ r`: `r` receives `b_{j,x}`
          have hsub : (dumpAlloc I.graph U.a X s (Resents U X)) r ∩ I.graph.Eij x j ⊆ U.b j x := by
            apply inter_sub_of U X s
            intro g hg hgz
            rw [Broot j hj g hg] at hgz
            unfold rcOwn at hgz; rw [if_neg (fun h' => h (by rw [hrdef]; exact h'.symm))] at hgz
            split_ifs at hgz with h1
            · exact absurd hgz h
            · rw [b_eq, Eij_comm]; exact Finset.mem_sdiff.2 ⟨hg, h1⟩
          refine le_trans (v_mono x hsub) ?_
          have hxj : X x ∩ I.graph.Eij x j = ∅ := child_block U X hX hx h
          by_cases hjx' : (X j ∩ I.graph.Eij x j).Nonempty
          · have hjE := bundle_in_block U X hX.1 (c := j) (d := x) (by rwa [Eij_comm])
            refine le_trans ?_ (v_mono x (Finset.subset_inter (Aset_b U X hjx hxj hjx')
              Finset.sdiff_subset))
            rcases hX.1.2 j with h0 | ⟨w, hw, hjw⟩
            · rw [h0] at hjx'; simp at hjx'
            · have hwx : w = x := by
                obtain ⟨g, hg⟩ := hjx'
                have hsub : X j ⊆ I.graph.Eij j w := by
                  rcases hjw with h' | h' <;> rw [h']
                  · exact a_sub U j w
                  · exact b_sub' U w j
                exact Eij_right_eq (hsub (Finset.mem_inter.1 hg).1)
                  (by rw [Eij_comm]; exact (Finset.mem_inter.1 hg).2)
              subst hwx
              rcases hjw with h' | h'
              · rw [h', Eij_comm, ← b_eq]
              · rw [h', ← a_eq]; exact v_bji_le U w j
          · have hjx'' : X j ∩ I.graph.Eij x j = ∅ := Finset.not_nonempty_iff_eq_empty.1 hjx'
            exact le_trans (v_bji_le U x j) (v_mono x (Finset.subset_inter
              (Aset_a U X hjx hxj hjx'') (a_sub U x j)))
    · refine le_trans (v_mono x ?_) hEx
      rw [Finset.biUnion_subset]
      intro j _
      simp only [T]; split_ifs
      · exact Finset.subset_union_right
      · exact le_trans Finset.inter_subset_left Finset.subset_union_left
  · -- a root `y ≠ r`: it receives `a_{y,x}` from `E_{x,y}`
    have By : (dumpAlloc I.graph U.a X s (Resents U X)) y ∩ I.graph.Eij x y ⊆ U.a y x := by
      apply inter_sub_of U X s
      intro g hg hgz
      rw [Broot y hy g hg] at hgz
      unfold rcOwn at hgz; rw [if_neg (fun h => hyr h.symm)] at hgz
      split_ifs at hgz with h1
      · exact h1
      · exact absurd hgz.symm hyr
    have Bro : ∀ j, j ≠ x → j ≠ y → ¬ IsResented U X j → (dumpAlloc I.graph U.a X s (Resents U X)) y ∩ I.graph.Eij x j = ∅ := by
      intro j hjx hjy hj
      apply inter_empty_of U X s
      intro g hg hgz
      rw [Broot j hj g hg] at hgz
      unfold rcOwn at hgz
      split_ifs at hgz
      · exact hxy hgz
      · exact hjy hgz
      · exact hjy hgz
      · exact hyr hgz.symm
    by_cases hys : y = s
    · subst hys
      have hts : X y ∩ I.graph.Eij x y = ∅ := by
        have hsub : X y ⊆ I.graph.Eij y t := by
          rcases hst.2.2.2 with h | h <;> rw [h]
          · exact a_sub U y t
          · exact b_sub' U t y
        have htx : t ≠ x := fun h => hst.2.2.1 (h ▸ hx)
        rw [Eij_comm]
        exact Finset.disjoint_iff_inter_eq_empty.1
          (Finset.disjoint_of_subset_left hsub (Eij_disj I.graph htx))
      let T : Fin n → Finset (Fin m) := fun j => Aset U X x ∩ I.graph.Eij x j
      apply le_of_blocks hI x _ T (fun j _ => Finset.inter_subset_right)
      · intro j hjx
        by_cases hjy : j = y
        · subst hjy
          refine le_trans (v_mono x By) (le_trans (v_aji_le U x j) (v_mono x
            (Finset.subset_inter (Aset_a U X hjx (child_block U X hX hx hyr) hts) (a_sub U x j))))
        · by_cases hj : IsResented U X j
          · obtain ⟨h1, h2⟩ := Bch j hjx hj y hy
            exact le_trans h1 (v_mono x (Finset.subset_inter h2 (a_sub U x j)))
          · rw [Bro j hjx hjy hj]; exact v_empty_le x _
      · refine le_trans (v_mono x ?_) (le_trans (v_mono x Finset.subset_union_left) hEx)
        rw [Finset.biUnion_subset]; intro j _; exact Finset.inter_subset_left
    · by_cases hch : ∃ w, Resents U X y w
      · obtain ⟨w, hw⟩ := hch
        have hwr : IsResented U X w := ⟨y, hw⟩
        have hCi : I.v x (Dset U X x ∪ U.a x y) ≤ I.v x (X x) := by
          by_contra hlt; push Not at hlt
          apply hC
          refine ⟨w, x, y, r, ?_, hw, hrx, hlt⟩
          have hwx : w ≠ x := by
            intro h; subst h
            exact hyr (par_eq U X hI hX.1.1 hw).symm
          have hwy : w ≠ y := hw.1.symm
          have hwr' : w ≠ r := fun h => hrroot (h ▸ hwr)
          have hxr : x ≠ r := hrx.1.symm
          have hyr' : y ≠ r := hyr
          simp [hwx, hwy, hwr', hxy, hxr, hyr']
        let T : Fin n → Finset (Fin m) := fun j =>
          if j = y then U.a x y else if IsResented U X j then U.b j x else ∅
        apply le_of_blocks hI x _ T
        · intro j hjx; simp only [T]; split_ifs with h1 h2
          · subst h1; exact a_sub U x j
          · exact b_sub' U j x
          · exact Finset.empty_subset _
        · intro j hjx
          simp only [T]
          split_ifs with h1 h2
          · subst h1; exact le_trans (v_mono x By) (v_aji_le U x j)
          · obtain ⟨B, hB, hsub⟩ := (O_CC U X s hI hX.2 hr (Ne.symm hjx) hx h2 y hs).2.1 hys
              (fun h => hyr h)
            refine le_trans (v_mono x (inter_sub_of U X s hsub)) ?_
            rcases hB with h | h <;> rw [h]
            · exact v_bij_le_bji U x j
          · rw [Bro j hjx h1 h2]
        · refine le_trans (v_mono x ?_) hCi
          rw [Finset.biUnion_subset]; intro j _
          simp only [T]; split_ifs with h1 h2
          · exact Finset.subset_union_right
          · exact le_trans (Dset_b U X h2) Finset.subset_union_left
          · exact Finset.empty_subset _
      · -- `y` resents nobody: she gets nothing from children's edges
        let T : Fin n → Finset (Fin m) := fun j => if j = y then U.a y x else ∅
        apply le_of_blocks hI x _ T
        · intro j hjx; simp only [T]; split_ifs with h1
          · subst h1; exact a_sub' U j x
          · exact Finset.empty_subset _
        · intro j hjx
          simp only [T]
          split_ifs with h1
          · subst h1; exact v_mono x By
          · by_cases hj : IsResented U X j
            · have hemp : (dumpAlloc I.graph U.a X s (Resents U X)) y ∩ I.graph.Eij x j = ∅ := by
                apply inter_empty_of U X s
                intro g hg hgz
                exact hch ((O_CC U X s hI hX.2 hr (Ne.symm hjx) hx hj y hs).2.2.1 hys ⟨g, hg, hgz⟩)
              rw [hemp]
            · rw [Bro j hjx h1 hj]
        · have : (Finset.univ.erase x).biUnion T ⊆ U.a y x := by
            rw [Finset.biUnion_subset]; intro j _
            simp only [T]; split_ifs
            · exact le_rfl
            · exact Finset.empty_subset _
          exact le_trans (v_mono x this) (Fact U X hI hX hx hy hyr)

end Envy2

end PKG_H
end EFXMultigraph




namespace EFXMultigraph
namespace PKG_H

variable {n m : ℕ}

section Final

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (s t : Fin n)


theorem dump_completeEFX (hI : I.Cancelable) (hX : IsSimpleHeightOne U X)
    (hst : IsSupportPair U X s t)
    (hC : ¬ CondC U X) (hD : ¬ CondD U X) (hE : ¬ CondE U X) (hF : ¬ CondF U X) :
    IsCompleteEFX I.v (dumpAlloc I.graph U.a X s (Resents U X)) := by
  have hs : ¬ IsResented U X s := hst.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro g hi hj
    rw [mem_dump] at hi hj
    exact hij (hi.symm.trans hj)
  · ext g
    simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨_, mem_dump.2 rfl⟩
  · intro x y hxy hse
    obtain ⟨g, hg, hlt⟩ := hse
    by_cases hy : IsResented U X y
    · rw [L_child U X s hI hX hD hs hy] at hg hlt
      have hm := L_mono' U X s hI hX hD hs x
      exact observation_2_11 I hI U X hX.1.1 x y hxy ⟨g, hg, lt_of_le_of_lt hm hlt⟩
    · have hne : I.v x ((dumpAlloc I.graph U.a X s (Resents U X)) y) ≤ I.v x ((dumpAlloc I.graph U.a X s (Resents U X)) x) := by
        by_cases hx : IsResented U X x
        · exact N2 U X s t hI hX hst hC hD hE hx hy
        · exact N1 U X s hI hX hF hxy hx hy
      exact absurd (lt_of_lt_of_le hlt (v_mono x (Finset.erase_subset g _))) (not_lt.2 hne)

end Final

/-! ## The program -/

/-- the value queries needed to know the resent relation -/
noncomputable def resentQueries {n m : ℕ} (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) :
    List (Fin n × Finset (Fin m)) :=
  (List.finRange n).map (fun u => (u, X u)) ++
    (List.finRange n).flatMap (fun u => (List.finRange n).map (fun w => (u, a u w)))

lemma resentQueries_length {n m : ℕ} (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) :
    (resentQueries a X).length = n + n * n := by
  simp [resentQueries, List.length_flatMap, List.sum_replicate]

/-- the resent relation computed from a table of values -/
def resentTab {n m : ℕ} (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (w : Fin n → Finset (Fin m) → ℝ) (u v : Fin n) : Prop :=
  u ≠ v ∧ w u (X u) < w u (a u v)

lemma resentTab_eq {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) :
    resentTab U.a X (OracleProg.restrictTo (resentQueries U.a X) I.v) = Resents U X := by
  funext u v
  have h1 : (u, X u) ∈ resentQueries U.a X := by simp [resentQueries]
  have h2 : (u, U.a u v) ∈ resentQueries U.a X := by simp [resentQueries]
  simp only [resentTab, Resents, OracleProg.restrictTo_of_mem h1, OracleProg.restrictTo_of_mem h2]

end PKG_H

open PKG_H in
theorem H_dump_poly_solution :
    PolyTimeEFXFrom fun n m I U X =>
      IsSimpleHeightOne U X ∧ ¬ CondC U X ∧ ¬ CondD U X ∧ ¬ CondE U X ∧ ¬ CondF U X ∧
        ∃ s t, IsSupportPair U X s t := by
  have h4 : PolyTimeEFXFrom4 (fun n m I U X s t _ _ =>
      IsSimpleHeightOne U X ∧ ¬ CondC U X ∧ ¬ CondD U X ∧ ¬ CondE U X ∧ ¬ CondF U X ∧
        IsSupportPair U X s t) := by
    refine ⟨fun n m Γ a b X s t _ _ => OracleProg.bind (OracleProg.ask (resentQueries a X))
      (fun w => OracleProg.ret (dumpAlloc Γ a X s (resentTab a X w))),
      Polynomial.X + Polynomial.X ^ 2, ?_⟩
    intro n m I U X s t _ _ hI ⟨hX, hC, hD, hE, hF, hst⟩
    constructor
    · simp only [OracleProg.eval_bind, OracleProg.eval_ask, OracleProg.eval_ret]
      rw [resentTab_eq U X]
      exact dump_completeEFX U X s t hI hX hst hC hD hE hF
    · simp only [OracleProg.queries_bind, OracleProg.queries_ask, OracleProg.queries_ret,
        resentQueries_length, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow]
      nlinarith
  refine (PolyTimeEFXFrom4.exists h4).mono ?_
  rintro n m I U X hI ⟨hX, hC, hD, hE, hF, s, t, hst⟩
  exact ⟨s, t, s, s, hX, hC, hD, hE, hF, hst⟩

end EFXMultigraph

open EFXMultigraph in
theorem solution :
    PolyTimeEFXFrom fun n m I U X =>
      IsSimpleHeightOne U X ∧ ¬ CondC U X ∧ ¬ CondD U X ∧ ¬ CondE U X ∧ ¬ CondF U X ∧
        ∃ s t, IsSupportPair U X s t :=
  EFXMultigraph.H_dump_poly_solution
