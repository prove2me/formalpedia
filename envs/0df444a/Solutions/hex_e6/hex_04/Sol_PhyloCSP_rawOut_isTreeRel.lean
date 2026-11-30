-- Prove2me | solution 1 for PhyloCSP.rawOut_isTreeRel
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:39:42.31524+00:00
-- url     : https://prove2.me/submissions/11ebfe6b-e353-4b7b-903e-075d867caabc

import Mathlib
import Definitions.hex_aa.hex_50.Def_PhyloCSP_rawOut
import Definitions.hex_80.hex_ec.Def_PhyloCSP_IsTreeRel

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PhyloCSP.BTAux
open PhyloCSP PhyloCSP.Template

section Tree
variable {X : Type} [Fintype X] [LinearOrder X] {C : X → X → X → Bool}

theorem mem_cl {a b z : X} : z ∈ clusterOf C a b ↔ (z = a ∨ z = b ∨ C z a b = false) := by
  simp [clusterOf]

theorem mem_cl_right (a b : X) : b ∈ clusterOf C a b := by simp [clusterOf]

theorem t_false (hT : IsTreeRel C) {x y z : X} (h : C x y z = true) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨?_, ?_, ?_⟩ <;> intro he
  · rw [hT.2.2.2 x y z (Or.inl he)] at h; exact absurd h (by simp)
  · rw [hT.2.2.2 x y z (Or.inr (Or.inl he))] at h; exact absurd h (by simp)
  · rw [hT.2.2.2 x y z (Or.inr (Or.inr he))] at h; exact absurd h (by simp)

theorem t_symm (hT : IsTreeRel C) (x y z : X) : C x y z = C x z y := by
  by_cases h : x ≠ y ∧ x ≠ z ∧ y ≠ z
  · have := hT.1 x y z h
    cases hx : C x y z <;> cases hy : C x z y <;> simp_all
  · have h' : (x = y ∨ x = z ∨ y = z) := by tauto
    rw [hT.2.2.2 x y z h', hT.2.2.2 x z y (by tauto)]

theorem t_out (hT : IsTreeRel C) {x y z : X} (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    C x y z = true ∨ C y x z = true ∨ C z x y = true := (hT.2.1 x y z h).1

theorem t_ex12 (hT : IsTreeRel C) {x y z : X} (h : C x y z = true) : C y x z = false := by
  have hd := t_false hT h
  have := (hT.2.1 x y z hd).2.1
  cases hc : C y x z <;> simp_all

theorem t_ex13 (hT : IsTreeRel C) {x y z : X} (h : C x y z = true) : C z x y = false := by
  have hd := t_false hT h
  have := (hT.2.1 x y z hd).2.2.1
  cases hc : C z x y <;> simp_all

theorem cl_symm (hT : IsTreeRel C) (a b : X) : clusterOf C a b = clusterOf C b a := by
  ext z; simp only [mem_cl, t_symm hT z a b]; tauto

theorem i0 (hT : IsTreeRel C) {z a b w : X} (hz : C z a b = true) (hw : w ∈ clusterOf C a b)
    (hwa : w ≠ a) : C z a w = true := by
  obtain ⟨hza, hzb, hab⟩ := t_false hT hz
  by_cases hwb : w = b
  · subst hwb; exact hz
  rcases mem_cl.1 hw with h | h | h
  · exact absurd h hwa
  · exact absurd h hwb
  have hzw : z ≠ w := by rintro rfl; rw [hz] at h; exact absurd h (by simp)
  have h3 := hT.2.2.1 z b a w ⟨hzb, hza, hzw, Ne.symm hab, Ne.symm hwb, Ne.symm hwa⟩
    (by rw [t_symm hT]; exact hz)
  rw [t_symm hT w b a, h] at h3
  simp only [Bool.false_eq_true, or_false] at h3
  rw [t_symm hT]; exact h3

theorem cl_sub (hT : IsTreeRel C) {a b u v : X} (hab : a ≠ b) (hu : u ∈ clusterOf C a b)
    (hv : v ∈ clusterOf C a b) (huv : u ≠ v) : clusterOf C u v ⊆ clusterOf C a b := by
  intro z hz
  by_contra hn
  rw [mem_cl] at hn
  have hza : z ≠ a := fun h => hn (Or.inl h)
  have hzb : z ≠ b := fun h => hn (Or.inr (Or.inl h))
  have hzab : C z a b = true := by
    cases h : C z a b
    · exact absurd (Or.inr (Or.inr h)) hn
    · rfl
  have hzu : z ≠ u := by rintro rfl; exact hn (mem_cl.1 hu)
  have hzv : z ≠ v := by rintro rfl; exact hn (mem_cl.1 hv)
  have key : C z u v = true := by
    by_cases hua : u = a
    · subst hua
      exact i0 hT hzab hv (Ne.symm huv)
    by_cases hva : v = a
    · subst hva
      rw [t_symm hT]; exact i0 hT hzab hu huv
    have h1 := i0 hT hzab hu hua
    have h2 := i0 hT hzab hv hva
    have h3 := hT.2.2.1 z a u v ⟨hza, hzu, hzv, Ne.symm hua, Ne.symm hva, huv⟩ h1
    have h4 := hT.2.2.1 z a v u ⟨hza, hzv, hzu, Ne.symm hva, Ne.symm hua, Ne.symm huv⟩ h2
    rcases h3 with h3 | h3
    · rw [t_symm hT]; exact h3
    rcases h4 with h4 | h4
    · exact h4
    exfalso
    rw [t_symm hT] at h3 h4
    exact (hT.2.1 u v a ⟨huv, hua, hva⟩).2.1 ⟨h4, h3⟩
  rcases mem_cl.1 hz with h | h | h
  · exact hzu h
  · exact hzv h
  · rw [key] at h; exact absurd h (by simp)

theorem cl_eq_of_out (hT : IsTreeRel C) {x y z : X} (h : C x y z = true) :
    clusterOf C x y = clusterOf C x z := by
  obtain ⟨hxy, hxz, hyz⟩ := t_false hT h
  have hy : y ∈ clusterOf C x z := mem_cl.2 (Or.inr (Or.inr (t_ex12 hT h)))
  have hz : z ∈ clusterOf C x y := mem_cl.2 (Or.inr (Or.inr (t_ex13 hT h)))
  apply subset_antisymm
  · exact cl_sub hT hxz (mem_clusterOf_left C x z) hy hxy
  · exact cl_sub hT hxy (mem_clusterOf_left C x y) hz hxz

theorem cl_ssub_of_out (hT : IsTreeRel C) {x y z : X} (h : C x y z = true) :
    clusterOf C y z ⊆ clusterOf C x y ∧ clusterOf C y z ≠ clusterOf C x y := by
  obtain ⟨hxy, hxz, hyz⟩ := t_false hT h
  have hz : z ∈ clusterOf C x y := mem_cl.2 (Or.inr (Or.inr (t_ex13 hT h)))
  refine ⟨cl_sub hT hxy (mem_cl_right x y) hz hyz, ?_⟩
  intro he
  have : x ∈ clusterOf C y z := he ▸ mem_clusterOf_left C x y
  rcases mem_cl.1 this with h' | h' | h'
  · exact hxy h'
  · exact hxz h'
  · rw [h] at h'; exact absurd h' (by simp)

/-- Same side relation inside a cluster `K`. -/
def SS (C : X → X → X → Bool) (K : Finset X) (x y : X) : Prop :=
  x = y ∨ clusterOf C x y ≠ K

instance (C : X → X → X → Bool) (K : Finset X) (x y : X) : Decidable (SS C K x y) := by
  unfold SS; infer_instance

theorem ss_symm (hT : IsTreeRel C) {K : Finset X} {x y : X} : SS C K x y ↔ SS C K y x := by
  unfold SS; rw [cl_symm hT x y]; constructor <;> rintro (h | h) <;> first | exact Or.inl h.symm | exact Or.inr h

theorem ss_trans (hT : IsTreeRel C) {K : Finset X} (hK : ∃ a b, a ≠ b ∧ K = clusterOf C a b)
    {x y z : X} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    SS C K x y → SS C K y z → SS C K x z := by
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
  rcases t_out hT ⟨hxy, hxz, hyz⟩ with h | h | h
  · exact h1 ((cl_eq_of_out hT h).trans h3)
  · have e1 := cl_ssub_of_out hT h
    have e2 : clusterOf C y x ⊆ clusterOf C a b := cl_sub hT hab hy hx (Ne.symm hxy)
    exact e1.2 (subset_antisymm e1.1 (h3 ▸ e2))
  · have e := cl_eq_of_out hT h
    rw [cl_symm hT z x, h3, cl_symm hT z y] at e
    exact h2 e.symm

theorem ss_two (hT : IsTreeRel C) {K : Finset X} {x y z : X} :
    ¬ SS C K x y → ¬ SS C K y z → SS C K x z := by
  intro h1 h2
  unfold SS at h1 h2
  push Not at h1 h2
  obtain ⟨hxy, h1⟩ := h1
  obtain ⟨hyz, h2⟩ := h2
  by_cases hxz : x = z
  · exact Or.inl hxz
  right
  intro h3
  rcases t_out hT ⟨hxy, hxz, hyz⟩ with h | h | h
  · exact (cl_ssub_of_out hT h).2 (h2.trans h1.symm)
  · have e := (cl_ssub_of_out hT h).2
    rw [cl_symm hT y x, h1, h3] at e
    exact e rfl
  · have e := (cl_ssub_of_out hT h).2
    rw [cl_symm hT z x, h1, h3] at e
    exact e rfl

theorem ss_xor (hT : IsTreeRel C) {K : Finset X} (hK : ∃ a b, a ≠ b ∧ K = clusterOf C a b)
    {x a b : X} (hx : x ∈ K) (ha : a ∈ K) (hb : b ∈ K) :
    SS C K x b ↔ (SS C K x a ↔ SS C K a b) := by
  by_cases hab : SS C K a b
  · simp only [hab, iff_true]
    constructor
    · intro hxb; exact ss_trans hT hK hx hb ha hxb ((ss_symm hT).1 hab)
    · intro hxa; exact ss_trans hT hK hx ha hb hxa hab
  · simp only [hab, iff_false]
    constructor
    · intro hxb hxa; exact hab (ss_trans hT hK ha hx hb ((ss_symm hT).1 hxa) hxb)
    · intro hxa; exact ss_two hT hxa hab

theorem oms_iff (hT : IsTreeRel C) {x y : X} (hxy : x ≠ y) :
    OnMinSide C x y ↔
      SS C (clusterOf C x y) x ((clusterOf C x y).min' ⟨x, mem_clusterOf_left C x y⟩) := by
  have hm := Finset.min'_mem (clusterOf C x y) ⟨x, mem_clusterOf_left C x y⟩
  unfold OnMinSide SS
  generalize (clusterOf C x y).min' ⟨x, mem_clusterOf_left C x y⟩ = m at hm ⊢
  by_cases hxm : x = m
  · simp [hxm]
  by_cases hym : y = m
  · subst hym; simp [hxm]
  have hmf : C m x y = false := by
    rcases mem_cl.1 hm with h | h | h
    · exact absurd h.symm hxm
    · exact absurd h.symm hym
    · exact h
  simp only [hxm, false_or, hym, ne_eq, not_false_eq_true, true_and]
  constructor
  · intro h
    have := (cl_ssub_of_out hT h).2
    rwa [cl_symm hT y x] at this
  · intro h
    rcases t_out hT ⟨hxy, hxm, hym⟩ with h' | h' | h'
    · exact absurd (cl_eq_of_out hT h').symm h
    · exact h'
    · rw [hmf] at h'; exact absurd h' (by simp)

theorem oms_iff' (hT : IsTreeRel C) {x y : X} (hxy : x ≠ y) (K : Finset X)
    (hK : clusterOf C x y = K) (hne : K.Nonempty) :
    OnMinSide C x y ↔ SS C K x (K.min' hne) := by
  subst hK; exact oms_iff hT hxy

theorem intnode_ne (K : IntNode C) : K.1.Nonempty := by
  obtain ⟨a, b, _, h⟩ := K.2
  exact ⟨a, h ▸ mem_clusterOf_left C a b⟩

theorem not_ss_self (hT : IsTreeRel C) {x y : X} (hxy : x ≠ y) :
    ¬ SS C (clusterOf C x y) x y := by
  unfold SS; push Not; exact ⟨hxy, rfl⟩

theorem cb_swap (hT : IsTreeRel C) (s : IntNode C → Bool) {x y : X} (hxy : x ≠ y) :
    CatBefore C s y x ↔ ¬ CatBefore C s x y := by
  have hK : ∃ a b, a ≠ b ∧ clusterOf C x y = clusterOf C a b := ⟨x, y, hxy, rfl⟩
  have hne : (clusterOf C x y).Nonempty := ⟨x, mem_clusterOf_left C x y⟩
  have h1 := oms_iff' hT hxy (clusterOf C x y) rfl hne
  have h2 := oms_iff' hT (Ne.symm hxy) (clusterOf C x y) (cl_symm hT y x) hne
  have hm := Finset.min'_mem _ hne
  have h4 := ss_xor hT hK (mem_cl_right x y) (mem_clusterOf_left C x y) hm
  have h3 : ¬ SS C (clusterOf C x y) y x := fun h => not_ss_self hT hxy ((ss_symm hT).1 h)
  have hs : s ⟨clusterOf C y x, y, x, Ne.symm hxy, rfl⟩ = s ⟨clusterOf C x y, x, y, hxy, rfl⟩ :=
    congrArg s (Subtype.ext (cl_symm hT y x))
  unfold CatBefore
  constructor
  · rintro ⟨_, hh⟩ ⟨_, hh'⟩
    rw [hs, h2, h4] at hh
    rw [h1] at hh'
    tauto
  · intro hn
    refine ⟨Ne.symm hxy, ?_⟩
    rw [hs, h2, h4]
    have : ¬ (SS C (clusterOf C x y) x ((clusterOf C x y).min' hne) ↔
        s ⟨clusterOf C x y, x, y, hxy, rfl⟩ = true) := fun hh => hn ⟨hxy, by rw [h1]; exact hh⟩
    tauto

theorem cb_total (hT : IsTreeRel C) (s : IntNode C → Bool) {x y : X} (hxy : x ≠ y) :
    CatBefore C s x y ∨ CatBefore C s y x := by
  rw [cb_swap hT s hxy]; tauto

theorem cb_trans (hT : IsTreeRel C) (s : IntNode C → Bool) {x y z : X} :
    CatBefore C s x y → CatBefore C s y z → CatBefore C s x z := by
  rintro ⟨hxy, h1⟩ ⟨hyz, h2⟩
  by_cases hxz : x = z
  · subst hxz
    exact absurd ⟨hxy, h1⟩ ((cb_swap hT s hxy).1 ⟨hyz, h2⟩)
  refine ⟨hxz, ?_⟩
  rcases t_out hT ⟨hxy, hxz, hyz⟩ with h | h | h
  · -- x | y z
    have e := cl_eq_of_out hT h
    have hne : (clusterOf C x y).Nonempty := ⟨x, mem_clusterOf_left C x y⟩
    rw [oms_iff' hT hxy _ rfl hne] at h1
    rw [oms_iff' hT hxz _ e.symm hne]
    have hs : s ⟨clusterOf C x z, x, z, hxz, rfl⟩ = s ⟨clusterOf C x y, x, y, hxy, rfl⟩ :=
      congrArg s (Subtype.ext e.symm)
    rw [hs]; exact h1
  · -- y | x z
    exfalso
    have e := cl_eq_of_out hT h
    have e' : clusterOf C y z = clusterOf C x y := by rw [← e, cl_symm hT y x]
    have hK : ∃ a b, a ≠ b ∧ clusterOf C x y = clusterOf C a b := ⟨x, y, hxy, rfl⟩
    have hne : (clusterOf C x y).Nonempty := ⟨x, mem_clusterOf_left C x y⟩
    rw [oms_iff' hT hxy _ rfl hne] at h1
    rw [oms_iff' hT hyz _ e' hne] at h2
    have hs : s ⟨clusterOf C y z, y, z, hyz, rfl⟩ = s ⟨clusterOf C x y, x, y, hxy, rfl⟩ :=
      congrArg s (Subtype.ext e')
    rw [hs] at h2
    have hm := Finset.min'_mem _ hne
    have h4 := ss_xor hT hK (mem_cl_right x y) (mem_clusterOf_left C x y) hm
    have h3 : ¬ SS C (clusterOf C x y) y x := fun h => not_ss_self hT hxy ((ss_symm hT).1 h)
    rw [h4] at h2
    tauto
  · -- z | x y
    have e := cl_eq_of_out hT h
    have e' : clusterOf C y z = clusterOf C x z := by
      rw [cl_symm hT y z, ← e, cl_symm hT z x]
    have hK : ∃ a b, a ≠ b ∧ clusterOf C x z = clusterOf C a b := ⟨x, z, hxz, rfl⟩
    have hne : (clusterOf C x z).Nonempty := ⟨x, mem_clusterOf_left C x z⟩
    rw [oms_iff' hT hyz _ e' hne] at h2
    rw [oms_iff' hT hxz _ rfl hne]
    have hs : s ⟨clusterOf C y z, y, z, hyz, rfl⟩ = s ⟨clusterOf C x z, x, z, hxz, rfl⟩ :=
      congrArg s (Subtype.ext e')
    rw [hs] at h2
    have hm := Finset.min'_mem _ hne
    have hy : y ∈ clusterOf C x z := e' ▸ mem_clusterOf_left C y z
    have h4 := ss_xor hT hK (mem_clusterOf_left C x z) hy hm
    have h3 : SS C (clusterOf C x z) x y := by
      right
      have := (cl_ssub_of_out hT h).2
      rwa [cl_symm hT z x] at this
    rw [h4]
    simp only [h3, true_iff]
    exact h2

end Tree

section Tmpl
variable (B : Template)

theorem anc_add (j k : ℕ) (v : Fin B.n) : B.anc (j + k) v = (B.anc k v).bind (B.anc j) := by
  induction j with
  | zero =>
    rw [Nat.zero_add]
    cases B.anc k v <;> rfl
  | succ j ih =>
    rw [show j + 1 + k = (j + k) + 1 by omega]
    simp only [Template.anc, ih, Option.bind_assoc]

theorem anc_le {k : ℕ} {v w : Fin B.n} (h : B.anc k v = some w) : w.val + k ≤ v.val := by
  induction k generalizing w with
  | zero =>
    simp only [Template.anc, Option.some.injEq] at h
    subst h; simp
  | succ k ih =>
    simp only [Template.anc] at h
    cases hk : B.anc k v with
    | none => rw [hk] at h; simp at h
    | some u =>
      rw [hk] at h
      have h' : B.parent u = some w := by simpa using h
      have h2 : w.val < u.val := B.parent_lt u w h'
      have := ih hk
      omega

theorem aob_iff {w v : Fin B.n} : B.AtOrBelow w v ↔ ∃ k : ℕ, B.anc k v = some w := by
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    have := anc_le B hk
    have := v.isLt
    exact ⟨⟨k, by omega⟩, hk⟩

theorem aob_refl (w : Fin B.n) : B.AtOrBelow w w := (aob_iff B).2 ⟨0, rfl⟩

theorem aob_trans {a b c : Fin B.n} (h1 : B.AtOrBelow a b) (h2 : B.AtOrBelow b c) :
    B.AtOrBelow a c := by
  obtain ⟨j, hj⟩ := (aob_iff B).1 h1
  obtain ⟨k, hk⟩ := (aob_iff B).1 h2
  exact (aob_iff B).2 ⟨j + k, by rw [anc_add, hk]; exact hj⟩

theorem aob_le {a b : Fin B.n} (h : B.AtOrBelow a b) : a.val ≤ b.val := by
  obtain ⟨k, hk⟩ := (aob_iff B).1 h; have := anc_le B hk; omega

theorem aob_antisymm {a b : Fin B.n} (h1 : B.AtOrBelow a b) (h2 : B.AtOrBelow b a) : a = b :=
  Fin.ext (le_antisymm (aob_le B h1) (aob_le B h2))

theorem aob_comp {a b v : Fin B.n} (h1 : B.AtOrBelow a v) (h2 : B.AtOrBelow b v) :
    B.AtOrBelow a b ∨ B.AtOrBelow b a := by
  obtain ⟨j, hj⟩ := (aob_iff B).1 h1
  obtain ⟨k, hk⟩ := (aob_iff B).1 h2
  rcases le_total j k with hjk | hjk
  · right; refine (aob_iff B).2 ⟨k - j, ?_⟩
    have := anc_add B (k - j) j v
    rw [show k - j + j = k by omega, hk, hj] at this
    exact this.symm
  · left; refine (aob_iff B).2 ⟨j - k, ?_⟩
    have := anc_add B (j - k) k v
    rw [show j - k + k = j by omega, hk, hj] at this
    exact this.symm

theorem anc_one (v : Fin B.n) : B.anc 1 v = B.parent v := rfl

theorem aob_root : ∀ (m : ℕ) (v : Fin B.n), v.val = m → B.AtOrBelow ⟨0, B.n_pos⟩ v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v hv
    cases hp : B.parent v with
    | none =>
      have h0 := (B.parent_eq_none_iff v).1 hp
      have : v = ⟨0, B.n_pos⟩ := Fin.ext h0
      subst this; exact aob_refl B _
    | some u =>
      have hu : u.val < v.val := B.parent_lt v u hp
      obtain ⟨k, hk⟩ := (aob_iff B).1 (ih u.val (by omega) u rfl)
      refine (aob_iff B).2 ⟨k + 1, ?_⟩
      rw [anc_add, anc_one, hp]; exact hk

theorem aob_child {w v : Fin B.n} (h : B.AtOrBelow w v) (hne : v ≠ w) :
    ∃ c, B.parent c = some w ∧ B.AtOrBelow c v := by
  obtain ⟨k, hk⟩ := (aob_iff B).1 h
  cases k with
  | zero => simp only [Template.anc, Option.some.injEq] at hk; exact absurd hk hne
  | succ k =>
    simp only [Template.anc] at hk
    cases hc : B.anc k v with
    | none => rw [hc] at hk; simp at hk
    | some c =>
      rw [hc] at hk
      exact ⟨c, by simpa using hk, (aob_iff B).2 ⟨k, hc⟩⟩

theorem aob_strict_parent {a b w : Fin B.n} (h : B.AtOrBelow a b) (hab : a ≠ b)
    (hb : B.parent b = some w) : B.AtOrBelow a w := by
  obtain ⟨k, hk⟩ := (aob_iff B).1 h
  cases k with
  | zero => simp only [Template.anc, Option.some.injEq] at hk; exact absurd hk.symm hab
  | succ k =>
    rw [anc_add B k 1, anc_one, hb] at hk
    exact (aob_iff B).2 ⟨k, hk⟩

theorem aob_leaf (u : B.Leaf) {v : Fin B.n} (h : B.AtOrBelow u.1 v) : v = u.1 := by
  by_contra hne
  obtain ⟨c, hc, -⟩ := aob_child B h hne
  exact u.2 c hc

theorem sib {w c1 c2 v : Fin B.n} (h1 : B.parent c1 = some w) (h2 : B.parent c2 = some w)
    (hne : c1 ≠ c2) (hv1 : B.AtOrBelow c1 v) (hv2 : B.AtOrBelow c2 v) : False := by
  rcases aob_comp B hv1 hv2 with h | h
  · have := aob_le B (aob_strict_parent B h hne h2)
    have h' : w.val < c1.val := B.parent_lt c1 w h1
    omega
  · have := aob_le B (aob_strict_parent B h (Ne.symm hne) h1)
    have h' : w.val < c2.val := B.parent_lt c2 w h2
    omega

theorem ne_root_of_parent {v w : Fin B.n} (h : B.parent v = some w) : v.val ≠ 0 := by
  intro h0
  have := (B.parent_eq_none_iff v).2 h0
  rw [this] at h; simp at h

end Tmpl

section Bel
variable {X : Type} [Fintype X] [LinearOrder X] (B : Template) {C : X → X → X → Bool}
  (ξ : X → B.Loc) (r : IntNode C → B.Edge → Bool)

def home : B.Loc → Fin B.n := Sum.elim (fun u => u.1) (fun e => e.1)

def BelowP (w : Fin B.n) : Finset X :=
  Finset.univ.filter (fun x => B.AtOrBelow w (home B (ξ x)))

theorem mem_BelowP {w : Fin B.n} {x : X} :
    x ∈ BelowP B ξ w ↔ B.AtOrBelow w (home B (ξ x)) := by
  simp [BelowP]

theorem mem_Below {w : Fin B.n} {x : X} :
    x ∈ Below B ξ w ↔
      B.AtOrBelow w (home B (ξ x)) ∧ ∀ e : B.Edge, ξ x = Sum.inr e → e.1 ≠ w := by
  unfold Below
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rcases hq : ξ x with u | e
  · simp [home, locBelow]
  · simp only [locBelow, Sum.elim_inr, decide_eq_true_eq, home, Sum.inr.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, fun e' he => he ▸ h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2 e rfl, h1⟩

theorem below_sub_P (w : Fin B.n) : Below B ξ w ⊆ BelowP B ξ w := by
  intro x hx
  rw [mem_BelowP]; exact ((mem_Below B ξ).1 hx).1

theorem P_cases {w : Fin B.n} {x : X} (hx : x ∈ BelowP B ξ w) :
    x ∈ Below B ξ w ∨ ∃ e : B.Edge, e.1 = w ∧ ξ x = Sum.inr e := by
  by_cases h : ∃ e : B.Edge, e.1 = w ∧ ξ x = Sum.inr e
  · exact Or.inr h
  · left
    rw [mem_Below]
    refine ⟨(mem_BelowP B ξ).1 hx, fun e he he' => h ⟨e, he', he⟩⟩

theorem P_cases' {e : B.Edge} {x : X} (hx : x ∈ BelowP B ξ e.1) :
    x ∈ Below B ξ e.1 ∨ ξ x = Sum.inr e := by
  rcases P_cases B ξ hx with h | ⟨e', he', h⟩
  · exact Or.inl h
  · right; rw [h, Subtype.ext he']

theorem P_strict {w v : Fin B.n} (h : B.AtOrBelow w v) (hne : v ≠ w) :
    BelowP B ξ v ⊆ Below B ξ w := by
  intro x hx
  rw [mem_BelowP] at hx
  rw [mem_Below]
  refine ⟨aob_trans B h hx, fun e he hew => ?_⟩
  rw [he] at hx
  simp only [home, Sum.elim_inr] at hx
  rw [hew] at hx
  exact hne (aob_antisymm B hx h)

theorem leaf_below (u : B.Leaf) {x : X} : x ∈ Below B ξ u.1 ↔ ξ x = Sum.inl u := by
  rw [mem_Below]
  constructor
  · rintro ⟨h1, h2⟩
    have := aob_leaf B u h1
    rcases hq : ξ x with u' | e
    · rw [hq] at this; simp only [home, Sum.elim_inl] at this
      rw [Subtype.ext this]
    · rw [hq] at this; simp only [home, Sum.elim_inr] at this
      exact absurd this (h2 e hq)
  · intro h
    rw [h]
    exact ⟨aob_refl B _, fun e he => by simp at he⟩

theorem inr_not_below {e : B.Edge} {x : X} (h : ξ x = Sum.inr e) : x ∉ Below B ξ e.1 := by
  rw [mem_Below]; rintro ⟨-, h2⟩; exact h2 e h rfl

theorem inr_mem_P {e : B.Edge} {x : X} (h : ξ x = Sum.inr e) : x ∈ BelowP B ξ e.1 := by
  rw [mem_BelowP, h]; exact aob_refl B _

theorem mem_ES {e : B.Edge} {x' t : X} :
    t ∈ edgeSuffix B C ξ r e x' ↔
      (ξ t = Sum.inr e ∧ (t = x' ∨ CatBefore C (fun v => r v e) x' t)) ∨ t ∈ Below B ξ e.1 := by
  simp only [edgeSuffix, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

theorem ES_sub_P (e : B.Edge) (x' : X) : edgeSuffix B C ξ r e x' ⊆ BelowP B ξ e.1 := by
  intro t ht
  rcases (mem_ES B ξ r).1 ht with ⟨h, -⟩ | h
  · exact inr_mem_P B ξ h
  · exact below_sub_P B ξ _ h

theorem below_sub_ES (e : B.Edge) (x' : X) : Below B ξ e.1 ⊆ edgeSuffix B C ξ r e x' :=
  fun t ht => (mem_ES B ξ r).2 (Or.inr ht)

theorem self_ES {e : B.Edge} {t : X} (h : ξ t = Sum.inr e) : t ∈ edgeSuffix B C ξ r e t :=
  (mem_ES B ξ r).2 (Or.inl ⟨h, Or.inl rfl⟩)

theorem after_ES {e : B.Edge} {t s : X} (h : ξ s = Sum.inr e)
    (hc : CatBefore C (fun v => r v e) t s) : s ∈ edgeSuffix B C ξ r e t :=
  (mem_ES B ξ r).2 (Or.inl ⟨h, Or.inr hc⟩)

theorem notin_ES (hT : IsTreeRel C) {e : B.Edge} {a t : X} (h : ξ a = Sum.inr e)
    (hc : CatBefore C (fun v => r v e) a t) : a ∉ edgeSuffix B C ξ r e t := by
  intro ha
  rcases (mem_ES B ξ r).1 ha with ⟨-, h1 | h1⟩ | h1
  · exact hc.1 h1
  · exact (cb_swap hT _ hc.1).1 h1 hc
  · exact inr_not_below B ξ h h1

end Bel

section Main
variable {X : Type} [Fintype X] [LinearOrder X] (B : Template) {C : X → X → X → Bool}
  (ξ : X → B.Loc) (r : IntNode C → B.Edge → Bool)

theorem rawOut_symm (hT : IsTreeRel C) {x y z : X} (h : rawOut B C ξ r x y z) :
    rawOut B C ξ r x z y := by
  obtain ⟨hxy, hxz, hyz, h⟩ := h
  refine ⟨hxz, hxy, Ne.symm hyz, ?_⟩
  rcases h with ⟨w, h1, h2, h3⟩ | ⟨e, x', h0, h1, h2, h3⟩ | ⟨u, h1, h2, h3, h4⟩
  · exact Or.inl ⟨w, h2, h1, h3⟩
  · exact Or.inr (Or.inl ⟨e, x', h0, h2, h1, h3⟩)
  · exact Or.inr (Or.inr ⟨u, h1, h3, h2, by rw [t_symm hT]; exact h4⟩)

theorem compat (hT : IsTreeRel C) (x y z w : X)
    (hd : x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w) (h : rawOut B C ξ r x y z) :
    rawOut B C ξ r x w z ∨ rawOut B C ξ r w y z := by
  obtain ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩ := hd
  obtain ⟨-, -, -, h⟩ := h
  rcases h with ⟨v, hy, hz, hx⟩ | ⟨e, x', hx', hy, hz, hx⟩ | ⟨u, hxu, hyu, hzu, hC⟩
  · by_cases hw : w ∈ Below B ξ v
    · exact Or.inl ⟨hxw, hxz, Ne.symm hzw, Or.inl ⟨v, hw, hz, hx⟩⟩
    · exact Or.inr ⟨Ne.symm hyw, Ne.symm hzw, hyz, Or.inl ⟨v, hy, hz, hw⟩⟩
  · by_cases hw : w ∈ edgeSuffix B C ξ r e x'
    · exact Or.inl ⟨hxw, hxz, Ne.symm hzw, Or.inr (Or.inl ⟨e, x', hx', hw, hz, hx⟩)⟩
    · exact Or.inr ⟨Ne.symm hyw, Ne.symm hzw, hyz, Or.inr (Or.inl ⟨e, x', hx', hy, hz, hw⟩)⟩
  · by_cases hwu : ξ w = Sum.inl u
    · rcases hT.2.2.1 x y z w ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩ hC with h' | h'
      · exact Or.inl ⟨hxw, hxz, Ne.symm hzw, Or.inr (Or.inr ⟨u, hxu, hwu, hzu, h'⟩)⟩
      · exact Or.inr ⟨Ne.symm hyw, Ne.symm hzw, hyz, Or.inr (Or.inr ⟨u, hwu, hyu, hzu, h'⟩)⟩
    · refine Or.inr ⟨Ne.symm hyw, Ne.symm hzw, hyz, Or.inl ⟨u.1, ?_, ?_, ?_⟩⟩
      · exact (leaf_below B ξ u).2 hyu
      · exact (leaf_below B ξ u).2 hzu
      · rw [leaf_below B ξ u]; exact hwu

/-- Clusters inside a template leaf. -/
def Lc (C : X → X → X → Bool) (u : B.Leaf) (a b : X) : Finset X :=
  Finset.univ.filter (fun t => ξ t = Sum.inl u ∧ t ∈ clusterOf C a b)

theorem mem_Lc {u : B.Leaf} {a b t : X} :
    t ∈ Lc B ξ C u a b ↔ ξ t = Sum.inl u ∧ t ∈ clusterOf C a b := by
  simp [Lc]

theorem Lc_sub (u : B.Leaf) (a b : X) : Lc B ξ C u a b ⊆ Below B ξ u.1 := by
  intro t ht
  rw [leaf_below]; exact ((mem_Lc B ξ).1 ht).1

def IsCl (K : Finset X) : Prop :=
  (∃ w, K = Below B ξ w) ∨ (∃ e x', ξ x' = Sum.inr e ∧ K = edgeSuffix B C ξ r e x') ∨
    (∃ u a b, a ≠ b ∧ K = Lc B ξ C u a b)

theorem toCl (hT : IsTreeRel C) {x y z : X} (h : rawOut B C ξ r x y z) :
    ∃ K, IsCl B ξ r K ∧ y ∈ K ∧ z ∈ K ∧ x ∉ K := by
  obtain ⟨hxy, hxz, hyz, h⟩ := h
  rcases h with ⟨w, h1, h2, h3⟩ | ⟨e, x', h0, h1, h2, h3⟩ | ⟨u, h1, h2, h3, h4⟩
  · exact ⟨_, Or.inl ⟨w, rfl⟩, h1, h2, h3⟩
  · exact ⟨_, Or.inr (Or.inl ⟨e, x', h0, rfl⟩), h1, h2, h3⟩
  · refine ⟨Lc B ξ C u y z, Or.inr (Or.inr ⟨u, y, z, hyz, rfl⟩), ?_, ?_, ?_⟩
    · exact (mem_Lc B ξ).2 ⟨h2, mem_clusterOf_left C y z⟩
    · exact (mem_Lc B ξ).2 ⟨h3, mem_cl_right y z⟩
    · rw [mem_Lc, mem_cl]
      rintro ⟨-, h | h | h⟩
      · exact hxy h
      · exact hxz h
      · rw [h4] at h; exact absurd h (by simp)

theorem cl_rep (hT : IsTreeRel C) {a b t : X} (hab : a ≠ b) (ht : t ∈ clusterOf C a b) :
    ∃ m, m ≠ t ∧ clusterOf C a b = clusterOf C t m := by
  by_cases hta : t = a
  · subst hta; exact ⟨b, Ne.symm hab, rfl⟩
  by_cases htb : t = b
  · subst htb; exact ⟨a, hab, cl_symm hT a t⟩
  have hf : C t a b = false := by
    rcases mem_cl.1 ht with h | h | h
    · exact absurd h hta
    · exact absurd h htb
    · exact h
  rcases t_out hT ⟨hta, htb, hab⟩ with h | h | h
  · rw [hf] at h; exact absurd h (by simp)
  · exact ⟨a, Ne.symm hta, by rw [← cl_eq_of_out hT h, cl_symm hT a t]⟩
  · refine ⟨b, Ne.symm htb, ?_⟩
    have := cl_eq_of_out hT h
    rw [cl_symm hT a b, ← this, cl_symm hT b t]

theorem cl_lam (hT : IsTreeRel C) {a b c d t : X} (hab : a ≠ b) (hcd : c ≠ d)
    (h1 : t ∈ clusterOf C a b) (h2 : t ∈ clusterOf C c d) :
    clusterOf C a b ⊆ clusterOf C c d ∨ clusterOf C c d ⊆ clusterOf C a b := by
  obtain ⟨m, hm, e1⟩ := cl_rep hT hab h1
  obtain ⟨m', hm', e2⟩ := cl_rep hT hcd h2
  rw [e1, e2]
  by_cases hmm : m = m'
  · subst hmm; exact Or.inl subset_rfl
  rcases t_out hT ⟨Ne.symm hm, Ne.symm hm', hmm⟩ with h | h | h
  · exact Or.inl (cl_eq_of_out hT h).le
  · right
    have := (cl_ssub_of_out hT h).1
    rwa [cl_symm hT m t] at this
  · left
    have := (cl_ssub_of_out hT h).1
    rwa [cl_symm hT m' t] at this

theorem es_nest (hT : IsTreeRel C) (e : B.Edge) (x' x'' : X) :
    edgeSuffix B C ξ r e x' ⊆ edgeSuffix B C ξ r e x'' ∨
      edgeSuffix B C ξ r e x'' ⊆ edgeSuffix B C ξ r e x' := by
  have key : ∀ a b : X, CatBefore C (fun v => r v e) a b →
      edgeSuffix B C ξ r e b ⊆ edgeSuffix B C ξ r e a := by
    intro a b hab t ht
    rw [mem_ES] at ht ⊢
    rcases ht with ⟨h1, h2 | h2⟩ | h
    · subst h2; exact Or.inl ⟨h1, Or.inr hab⟩
    · exact Or.inl ⟨h1, Or.inr (cb_trans hT _ hab h2)⟩
    · exact Or.inr h
  by_cases h : x' = x''
  · subst h; exact Or.inl subset_rfl
  rcases cb_total hT (fun v => r v e) h with h' | h'
  · exact Or.inr (key _ _ h')
  · exact Or.inl (key _ _ h')

theorem lam_diff {K1 K2 : Finset X} {w1 w2 : Fin B.n} (h1 : K1 ⊆ BelowP B ξ w1)
    (h2 : K2 ⊆ BelowP B ξ w2) (g1 : (∃ c, B.parent c = some w1) → Below B ξ w1 ⊆ K1)
    (g2 : (∃ c, B.parent c = some w2) → Below B ξ w2 ⊆ K2) {t : X} (ht1 : t ∈ K1)
    (ht2 : t ∈ K2) (hne : w1 ≠ w2) : K1 ⊆ K2 ∨ K2 ⊆ K1 := by
  have a1 := (mem_BelowP B ξ).1 (h1 ht1)
  have a2 := (mem_BelowP B ξ).1 (h2 ht2)
  rcases aob_comp B a1 a2 with h | h
  · right
    obtain ⟨c, hc, -⟩ := aob_child B h (Ne.symm hne)
    exact h2.trans ((P_strict B ξ h (Ne.symm hne)).trans (g1 ⟨c, hc⟩))
  · left
    obtain ⟨c, hc, -⟩ := aob_child B h hne
    exact h1.trans ((P_strict B ξ h hne).trans (g2 ⟨c, hc⟩))

theorem lam (hT : IsTreeRel C) {K1 K2 : Finset X} (hK1 : IsCl B ξ r K1) (hK2 : IsCl B ξ r K2)
    {t : X} (ht1 : t ∈ K1) (ht2 : t ∈ K2) : K1 ⊆ K2 ∨ K2 ⊆ K1 := by
  have lv : ∀ K, IsCl B ξ r K → ∃ w, K ⊆ BelowP B ξ w ∧
      ((∃ c, B.parent c = some w) → Below B ξ w ⊆ K) ∧
      ((∃ w', K = Below B ξ w' ∧ w' = w) ∨
        (∃ e x', ξ x' = Sum.inr e ∧ K = edgeSuffix B C ξ r e x' ∧ e.1 = w) ∨
        (∃ u a b, a ≠ b ∧ K = Lc B ξ C u a b ∧ u.1 = w)) := by
    intro K hK
    rcases hK with ⟨w, rfl⟩ | ⟨e, x', hx', rfl⟩ | ⟨u, a, b, hab, rfl⟩
    · exact ⟨w, below_sub_P B ξ w, fun _ => subset_rfl, Or.inl ⟨w, rfl, rfl⟩⟩
    · exact ⟨e.1, ES_sub_P B ξ r e x', fun _ => below_sub_ES B ξ r e x',
        Or.inr (Or.inl ⟨e, x', hx', rfl, rfl⟩)⟩
    · exact ⟨u.1, (Lc_sub B ξ u a b).trans (below_sub_P B ξ _),
        fun ⟨c, hc⟩ => absurd hc (u.2 c), Or.inr (Or.inr ⟨u, a, b, hab, rfl, rfl⟩)⟩
  obtain ⟨w1, s1, g1, k1⟩ := lv K1 hK1
  obtain ⟨w2, s2, g2, k2⟩ := lv K2 hK2
  by_cases hw : w1 = w2
  swap
  · exact lam_diff B ξ s1 s2 g1 g2 ht1 ht2 hw
  subst hw
  rcases k1 with ⟨v1, rfl, rfl⟩ | ⟨e1, x1, hx1, rfl, he1⟩ | ⟨u1, a1, b1, hab1, rfl, hu1⟩ <;>
  rcases k2 with ⟨v2, rfl, hv2⟩ | ⟨e2, x2, hx2, rfl, he2⟩ | ⟨u2, a2, b2, hab2, rfl, hu2⟩
  · subst hv2; exact Or.inl subset_rfl
  · rw [← he2]; exact Or.inl (below_sub_ES B ξ r e2 x2)
  · rw [← hu2]; exact Or.inr (Lc_sub B ξ u2 a2 b2)
  · subst hv2; rw [← he1]; exact Or.inr (below_sub_ES B ξ r e1 x1)
  · have : e1 = e2 := Subtype.ext (he1.trans he2.symm)
    subst this
    exact es_nest B ξ r hT e1 x1 x2
  · right
    exact (Lc_sub B ξ u2 a2 b2).trans (by rw [hu2, ← he1]; exact below_sub_ES B ξ r e1 x1)
  · subst hv2; rw [← hu1]; exact Or.inl (Lc_sub B ξ u1 a1 b1)
  · left
    exact (Lc_sub B ξ u1 a1 b1).trans (by rw [hu1, ← he2]; exact below_sub_ES B ξ r e2 x2)
  · have : u1 = u2 := Subtype.ext (hu1.trans hu2.symm)
    subst this
    have m1 := ((mem_Lc B ξ).1 ht1).2
    have m2 := ((mem_Lc B ξ).1 ht2).2
    rcases cl_lam hT hab1 hab2 m1 m2 with h | h
    · left; intro s hs
      rw [mem_Lc] at hs ⊢; exact ⟨hs.1, h hs.2⟩
    · right; intro s hs
      rw [mem_Lc] at hs ⊢; exact ⟨hs.1, h hs.2⟩

theorem excl (hT : IsTreeRel C) {a b c : X} (h1 : rawOut B C ξ r a b c)
    (h2 : rawOut B C ξ r b a c) : False := by
  obtain ⟨K1, hK1, hb1, hc1, ha1⟩ := toCl B ξ r hT h1
  obtain ⟨K2, hK2, ha2, hc2, hb2⟩ := toCl B ξ r hT h2
  rcases lam B ξ r hT hK1 hK2 hc1 hc2 with h | h
  · exact hb2 (h hb1)
  · exact ha1 (h ha2)

theorem twoIn (hT : IsTreeRel C) (e : B.Edge) {a b c : X} (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) (ha : a ∈ BelowP B ξ e.1) (hb : b ∈ BelowP B ξ e.1)
    (hcB : c ∉ Below B ξ e.1)
    (hcS : ∀ t, (t = a ∨ t = b) → ξ t = Sum.inr e → c ∉ edgeSuffix B C ξ r e t) :
    rawOut B C ξ r c a b := by
  refine ⟨hca, hcb, hab, ?_⟩
  rcases P_cases' B ξ ha with ha' | ha' <;> rcases P_cases' B ξ hb with hb' | hb'
  · exact Or.inl ⟨e.1, ha', hb', hcB⟩
  · exact Or.inr (Or.inl ⟨e, b, hb', below_sub_ES B ξ r e b ha', self_ES B ξ r hb',
      hcS b (Or.inr rfl) hb'⟩)
  · exact Or.inr (Or.inl ⟨e, a, ha', self_ES B ξ r ha', below_sub_ES B ξ r e a hb',
      hcS a (Or.inl rfl) ha'⟩)
  · rcases cb_total hT (fun v => r v e) hab with h | h
    · exact Or.inr (Or.inl ⟨e, a, ha', self_ES B ξ r ha', after_ES B ξ r hb' h,
        hcS a (Or.inl rfl) ha'⟩)
    · exact Or.inr (Or.inl ⟨e, b, hb', after_ES B ξ r ha' h, self_ES B ξ r hb',
        hcS b (Or.inr rfl) hb'⟩)

theorem segOut (hT : IsTreeRel C) (e : B.Edge) {m a b : X} (hab : a ≠ b) (hma : m ≠ a)
    (hmb : m ≠ b) (ha : a ∈ BelowP B ξ e.1) (hb : b ∈ BelowP B ξ e.1)
    (hm : ξ m = Sum.inr e) (h1 : ξ a = Sum.inr e → CatBefore C (fun v => r v e) m a)
    (h2 : ξ b = Sum.inr e → CatBefore C (fun v => r v e) m b) : rawOut B C ξ r m a b := by
  refine twoIn B ξ r hT e hab hma hmb ha hb (inr_not_below B ξ hm) ?_
  rintro t (rfl | rfl) ht
  · exact notin_ES B ξ r hT hm (h1 ht)
  · exact notin_ES B ξ r hT hm (h2 ht)

theorem min3 {α : Type} (R : α → α → Prop) (P : α → Prop)
    (htr : ∀ x y z, R x y → R y z → R x z) (htot : ∀ x y, x ≠ y → R x y ∨ R y x)
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : P a ∨ P b ∨ P c) :
    (P a ∧ (P b → R a b) ∧ (P c → R a c)) ∨ (P b ∧ (P a → R b a) ∧ (P c → R b c)) ∨
      (P c ∧ (P a → R c a) ∧ (P b → R c b)) := by
  rcases htot a b hab with ab | ba
  · rcases htot a c hac with ac | ca
    · by_cases pa : P a
      · exact Or.inl ⟨pa, fun _ => ab, fun _ => ac⟩
      rcases htot b c hbc with bc | cb
      · by_cases pb : P b
        · exact Or.inr (Or.inl ⟨pb, fun h => absurd h pa, fun _ => bc⟩)
        · exact Or.inr (Or.inr ⟨by tauto, fun h => absurd h pa, fun h => absurd h pb⟩)
      · by_cases pc : P c
        · exact Or.inr (Or.inr ⟨pc, fun h => absurd h pa, fun _ => cb⟩)
        · exact Or.inr (Or.inl ⟨by tauto, fun h => absurd h pa, fun h => absurd h pc⟩)
    · -- c < a < b
      by_cases pc : P c
      · exact Or.inr (Or.inr ⟨pc, fun _ => ca, fun _ => htr _ _ _ ca ab⟩)
      by_cases pa : P a
      · exact Or.inl ⟨pa, fun _ => ab, fun h => absurd h pc⟩
      · exact Or.inr (Or.inl ⟨by tauto, fun h => absurd h pa, fun h => absurd h pc⟩)
  · rcases htot b c hbc with bc | cb
    · by_cases pb : P b
      · exact Or.inr (Or.inl ⟨pb, fun _ => ba, fun _ => bc⟩)
      rcases htot a c hac with ac | ca
      · by_cases pa : P a
        · exact Or.inl ⟨pa, fun h => absurd h pb, fun _ => ac⟩
        · exact Or.inr (Or.inr ⟨by tauto, fun h => absurd h pa, fun h => absurd h pb⟩)
      · by_cases pc : P c
        · exact Or.inr (Or.inr ⟨pc, fun _ => ca, fun h => absurd h pb⟩)
        · exact Or.inl ⟨by tauto, fun h => absurd h pb, fun h => absurd h pc⟩
    · -- c < b < a
      by_cases pc : P c
      · exact Or.inr (Or.inr ⟨pc, fun _ => htr _ _ _ cb ba, fun _ => cb⟩)
      by_cases pb : P b
      · exact Or.inr (Or.inl ⟨pb, fun _ => ba, fun h => absurd h pc⟩)
      · exact Or.inl ⟨by tauto, fun h => absurd h pb, fun h => absurd h pc⟩

def Out (a b c : X) : Prop :=
  rawOut B C ξ r a b c ∨ rawOut B C ξ r b a c ∨ rawOut B C ξ r c a b

theorem pairOut (hT : IsTreeRel C) {v w : Fin B.n} (hv : B.parent v = some w) {a b c : X}
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (ha : a ∈ BelowP B ξ v) (hb : b ∈ BelowP B ξ v)
    (hc : c ∉ BelowP B ξ v) : rawOut B C ξ r c a b := by
  let e : B.Edge := ⟨v, ne_root_of_parent B hv⟩
  refine twoIn B ξ r hT e hab hca hcb ha hb (fun h => hc (below_sub_P B ξ _ h)) ?_
  intro t _ _ h
  exact hc (ES_sub_P B ξ r e t h)

theorem below_child {w : Fin B.n} (hw : ∃ c, B.parent c = some w) {x : X}
    (hx : x ∈ Below B ξ w) : ∃ c, B.parent c = some w ∧ x ∈ BelowP B ξ c := by
  rw [mem_Below] at hx
  obtain ⟨h1, h2⟩ := hx
  have hne : home B (ξ x) ≠ w := by
    intro heq
    rcases hq : ξ x with u | e
    · rw [hq] at heq; simp only [home, Sum.elim_inl] at heq
      obtain ⟨c, hc⟩ := hw
      exact u.2 c (heq ▸ hc)
    · rw [hq] at heq; simp only [home, Sum.elim_inr] at heq
      exact h2 e hq heq
  obtain ⟨c, hc, hc'⟩ := aob_child B h1 hne
  exact ⟨c, hc, (mem_BelowP B ξ).2 hc'⟩

theorem Q (hT : IsTreeRel C) : ∀ (m : ℕ) (w : Fin B.n), B.n - w.val = m →
    ∀ a b c : X, a ≠ b → a ≠ c → b ≠ c → a ∈ BelowP B ξ w → b ∈ BelowP B ξ w →
      c ∈ BelowP B ξ w → Out B ξ r a b c := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro w hm a b c hab hac hbc ha hb hc
  by_cases hS : ∃ e : B.Edge, e.1 = w ∧
      (ξ a = Sum.inr e ∨ ξ b = Sum.inr e ∨ ξ c = Sum.inr e)
  · obtain ⟨e, rfl, he⟩ := hS
    rcases min3 (CatBefore C (fun v => r v e)) (fun t => ξ t = Sum.inr e)
      (fun x y z => cb_trans hT _) (fun x y h => cb_total hT _ h) a b c hab hac hbc he with
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact Or.inl (segOut B ξ r hT e hbc hab hac hb hc h0 h1 h2)
    · exact Or.inr (Or.inl (segOut B ξ r hT e hac (Ne.symm hab) hbc ha hc h0 h1 h2))
    · exact Or.inr (Or.inr (segOut B ξ r hT e hab (Ne.symm hac) (Ne.symm hbc) ha hb h0 h1 h2))
  have hB : ∀ x, x ∈ BelowP B ξ w → (x = a ∨ x = b ∨ x = c) → x ∈ Below B ξ w := by
    intro x hx hx'
    rcases P_cases B ξ hx with h | ⟨e, he, h⟩
    · exact h
    · exfalso; apply hS
      refine ⟨e, he, ?_⟩
      rcases hx' with rfl | rfl | rfl <;> simp [h]
  have ha' := hB a ha (Or.inl rfl)
  have hb' := hB b hb (Or.inr (Or.inl rfl))
  have hc' := hB c hc (Or.inr (Or.inr rfl))
  by_cases hleaf : ∃ ch, B.parent ch = some w
  swap
  · let u : B.Leaf := ⟨w, fun v hv => hleaf ⟨v, hv⟩⟩
    have hua := (leaf_below B ξ u).1 ha'
    have hub := (leaf_below B ξ u).1 hb'
    have huc := (leaf_below B ξ u).1 hc'
    rcases t_out hT ⟨hab, hac, hbc⟩ with h | h | h
    · exact Or.inl ⟨hab, hac, hbc, Or.inr (Or.inr ⟨u, hua, hub, huc, h⟩)⟩
    · exact Or.inr (Or.inl ⟨Ne.symm hab, hbc, hac, Or.inr (Or.inr ⟨u, hub, hua, huc, h⟩)⟩)
    · exact Or.inr (Or.inr ⟨Ne.symm hac, Ne.symm hbc, hab,
        Or.inr (Or.inr ⟨u, huc, hua, hub, h⟩)⟩)
  obtain ⟨ca, hca, hca'⟩ := below_child B ξ hleaf ha'
  obtain ⟨cb, hcb, hcb'⟩ := below_child B ξ hleaf hb'
  obtain ⟨cc, hcc, hcc'⟩ := below_child B ξ hleaf hc'
  have notin : ∀ (c1 c2 : Fin B.n) (x : X), B.parent c1 = some w → B.parent c2 = some w →
      c1 ≠ c2 → x ∈ BelowP B ξ c2 → x ∉ BelowP B ξ c1 := by
    intro c1 c2 x h1 h2 hne hx hx'
    exact sib B h1 h2 hne ((mem_BelowP B ξ).1 hx') ((mem_BelowP B ξ).1 hx)
  by_cases e1 : ca = cb <;> by_cases e2 : ca = cc <;> by_cases e3 : cb = cc
  · subst e1; subst e2
    have hlt : w.val < ca.val := B.parent_lt ca w hca
    exact ih (B.n - ca.val) (by have := ca.isLt; omega) ca rfl a b c hab hac hbc hca' hcb' hcc'
  · exact absurd (e1.symm.trans e2) e3
  · exact absurd (e1.trans e3) e2
  · subst e1
    exact Or.inr (Or.inr (pairOut B ξ r hT hca hab (Ne.symm hac) (Ne.symm hbc) hca' hcb'
      (notin ca cc c hca hcc e2 hcc')))
  · exact absurd (e2.trans e3.symm) e1
  · subst e2
    exact Or.inr (Or.inl (pairOut B ξ r hT hca hac (Ne.symm hab) hbc hca' hcc'
      (notin ca cb b hca hcb e1 hcb')))
  · subst e3
    exact Or.inl (pairOut B ξ r hT hcb hbc hab hac hcb' hcc'
      (notin cb ca a hcb hca (Ne.symm e1) hca'))
  · exfalso
    have hsub : ({ca, cb, cc} : Finset (Fin B.n)) ⊆
        Finset.univ.filter (fun v => B.parent v = some w) := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hv with rfl | rfl | rfl <;> assumption
    have h3 : ({ca, cb, cc} : Finset (Fin B.n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair e3]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have := Finset.card_le_card hsub
    have := B.card_children_le w
    omega

end Main

end PhyloCSP.BTAux

open PhyloCSP in
theorem solution {X : Type} [Fintype X] [LinearOrder X] (B : Template)
    (C : X → X → X → Bool) (hC : IsTreeRel C) (ξ : X → B.Loc) (r : IntNode C → B.Edge → Bool) :
    IsTreeRel (fun a b c => decide (rawOut B C ξ r a b c)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z _
    simp only [decide_eq_true_eq]
    exact ⟨PhyloCSP.BTAux.rawOut_symm B ξ r hC, PhyloCSP.BTAux.rawOut_symm B ξ r hC⟩
  · intro x y z ⟨hxy, hxz, hyz⟩
    simp only [decide_eq_true_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact PhyloCSP.BTAux.Q B ξ r hC _ ⟨0, B.n_pos⟩ rfl x y z hxy hxz hyz
        ((PhyloCSP.BTAux.mem_BelowP B ξ).2 (PhyloCSP.BTAux.aob_root B _ _ rfl))
        ((PhyloCSP.BTAux.mem_BelowP B ξ).2 (PhyloCSP.BTAux.aob_root B _ _ rfl))
        ((PhyloCSP.BTAux.mem_BelowP B ξ).2 (PhyloCSP.BTAux.aob_root B _ _ rfl))
    · rintro ⟨h1, h2⟩; exact PhyloCSP.BTAux.excl B ξ r hC h1 h2
    · rintro ⟨h1, h2⟩
      exact PhyloCSP.BTAux.excl B ξ r hC (PhyloCSP.BTAux.rawOut_symm B ξ r hC h1) h2
    · rintro ⟨h1, h2⟩
      exact PhyloCSP.BTAux.excl B ξ r hC (PhyloCSP.BTAux.rawOut_symm B ξ r hC h1)
        (PhyloCSP.BTAux.rawOut_symm B ξ r hC h2)
  · intro x y z w hd
    simp only [decide_eq_true_eq]
    exact PhyloCSP.BTAux.compat B ξ r hC x y z w hd
  · intro x y z h
    simp only [decide_eq_false_iff_not]
    rintro ⟨hxy, hxz, hyz, -⟩
    rcases h with h | h | h <;> contradiction
