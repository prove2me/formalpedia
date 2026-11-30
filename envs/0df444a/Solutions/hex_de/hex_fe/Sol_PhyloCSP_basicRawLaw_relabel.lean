-- Prove2me | solution 1 for PhyloCSP.basicRawLaw_relabel
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:39:42.519818+00:00
-- url     : https://prove2.me/submissions/6e6f0be1-2e96-40b8-b2ad-3b20a8c1e52f

import Mathlib
import Definitions.hex_4b.hex_14.Def_PhyloCSP_basicRawLaw
import Definitions.hex_ec.hex_b1.Def_PhyloCSP_Pattern

set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped ENNReal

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
section Restr
variable {X Y : Type} [Fintype X] [LinearOrder X] [Fintype Y] [LinearOrder Y]

/-- The node of `C` corresponding to a node of the restricted relation. -/
noncomputable def gmap (f : Y ↪ X) (C : X → X → X → Bool) (C' : Y → Y → Y → Bool)
    (K' : IntNode C') : IntNode C :=
  ⟨clusterOf C (f K'.2.choose) (f K'.2.choose_spec.choose), f K'.2.choose,
    f K'.2.choose_spec.choose, f.injective.ne K'.2.choose_spec.choose_spec.1, rfl⟩

/-- The least leaf of a node. -/
def minOf {Z : Type} [Fintype Z] [LinearOrder Z] {D : Z → Z → Z → Bool} (K : IntNode D) : Z :=
  K.1.min' (intnode_ne K)

/-- Whether the `+1` conventions of a restricted node and its node in `C` disagree. -/
noncomputable def flipB (f : Y ↪ X) (C : X → X → X → Bool) (C' : Y → Y → Y → Bool)
    (K' : IntNode C') : Bool :=
  decide (¬ SS C (gmap f C C' K').1 (minOf (gmap f C C' K')) (f (minOf K')))

/-- Induced signs on the restricted relation. -/
noncomputable def Phi {E : Type} (f : Y ↪ X) (C : X → X → X → Bool) (C' : Y → Y → Y → Bool)
    (r : IntNode C → E → Bool) : IntNode C' → E → Bool :=
  fun K' e => xor (r (gmap f C C' K') e) (flipB f C C' K')

variable (f : Y ↪ X) {C : X → X → X → Bool} {C' : Y → Y → Y → Bool}
  (hC' : ∀ a b c, C' a b c = C (f a) (f b) (f c)) (hT : IsTreeRel C)
include hC'

theorem treeC' (hT : IsTreeRel C) : IsTreeRel C' := by
  have : C' = fun a b c => C (f a) (f b) (f c) := by
    funext a b c; exact hC' a b c
  subst this; exact hT.comap f

theorem mem_cl' {a b z : Y} : z ∈ clusterOf C' a b ↔ f z ∈ clusterOf C (f a) (f b) := by
  simp only [mem_cl, hC', f.injective.eq_iff]

include hT

theorem cl_restr {a b c d : Y} (hab : a ≠ b) (hcd : c ≠ d)
    (h : clusterOf C' a b = clusterOf C' c d) :
    clusterOf C (f a) (f b) = clusterOf C (f c) (f d) := by
  apply subset_antisymm
  · apply cl_sub hT (f.injective.ne hcd)
    · rw [← mem_cl' f hC', ← h]; exact mem_clusterOf_left C' a b
    · rw [← mem_cl' f hC', ← h]; exact mem_cl_right a b
    · exact f.injective.ne hab
  · apply cl_sub hT (f.injective.ne hab)
    · rw [← mem_cl' f hC', h]; exact mem_clusterOf_left C' c d
    · rw [← mem_cl' f hC', h]; exact mem_cl_right c d
    · exact f.injective.ne hcd

theorem gmap_spec {u v : Y} (h : u ≠ v) :
    gmap f C C' ⟨clusterOf C' u v, u, v, h, rfl⟩ =
      ⟨clusterOf C (f u) (f v), f u, f v, f.injective.ne h, rfl⟩ := by
  apply Subtype.ext
  have hs := (⟨u, v, h, rfl⟩ : ∃ a b, a ≠ b ∧ clusterOf C' u v = clusterOf C' a b).choose_spec.choose_spec
  exact (cl_restr f hC' hT h hs.1 hs.2).symm

omit hT in
theorem mem_gmap (K' : IntNode C') (z : Y) : z ∈ K'.1 ↔ f z ∈ (gmap f C C' K').1 := by
  have := K'.2.choose_spec.choose_spec.2
  conv_lhs => rw [this]
  exact mem_cl' f hC'

omit hT in
theorem gmap_inj : Function.Injective (gmap f C C') := by
  intro K1 K2 h
  apply Subtype.ext
  ext z
  rw [mem_gmap f hC', mem_gmap f hC', h]

theorem ss_restr {a b u w : Y} (hab : a ≠ b) :
    SS C' (clusterOf C' a b) u w ↔ SS C (clusterOf C (f a) (f b)) (f u) (f w) := by
  unfold SS
  rw [f.injective.eq_iff]
  by_cases huw : u = w
  · simp [huw]
  simp only [huw, false_or]
  constructor
  · intro h1 h2
    apply h1
    ext z
    rw [mem_cl' f hC', mem_cl' f hC', h2]
  · intro h1 h2
    exact h1 (cl_restr f hC' hT huw hab h2)

theorem oms_restr {u v : Y} (h : u ≠ v) :
    OnMinSide C' u v ↔
      (OnMinSide C (f u) (f v) ↔ flipB f C C' ⟨clusterOf C' u v, u, v, h, rfl⟩ = false) := by
  rw [oms_iff (treeC' f hC' hT) h, oms_iff hT (f.injective.ne h)]
  unfold flipB
  rw [gmap_spec f hC' hT h]
  rw [ss_restr f hC' hT h]
  have hK : ∃ a b, a ≠ b ∧ clusterOf C (f u) (f v) = clusterOf C a b :=
    ⟨f u, f v, f.injective.ne h, rfl⟩
  have hm' : (clusterOf C' u v).min' ⟨u, mem_clusterOf_left C' u v⟩ ∈ clusterOf C' u v :=
    Finset.min'_mem _ _
  have hfm' := (mem_cl' f hC').1 hm'
  have hm := Finset.min'_mem (clusterOf C (f u) (f v)) ⟨f u, mem_clusterOf_left C (f u) (f v)⟩
  rw [ss_xor hT hK (mem_clusterOf_left C (f u) (f v)) hm hfm']
  simp only [minOf]
  refine iff_congr Iff.rfl ⟨fun hP => by simp [hP], fun hd => by_contra (fun hP => by simp [hP] at hd)⟩

theorem cb_restr (s : IntNode C → Bool) (u v : Y) :
    CatBefore C' (fun K' => xor (s (gmap f C C' K')) (flipB f C C' K')) u v ↔
      CatBefore C s (f u) (f v) := by
  unfold CatBefore
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨f.injective.ne h, ?_⟩
    beta_reduce at hh
    rw [gmap_spec f hC' hT h, oms_restr f hC' hT h] at hh
    revert hh
    generalize flipB f C C' ⟨clusterOf C' u v, u, v, h, rfl⟩ = fl
    generalize s ⟨clusterOf C (f u) (f v), f u, f v, f.injective.ne h, rfl⟩ = t
    cases t <;> cases fl <;> simp
  · rintro ⟨h, hh⟩
    have h' : u ≠ v := fun e => h (congrArg f e)
    refine ⟨h', ?_⟩
    beta_reduce
    rw [gmap_spec f hC' hT h', oms_restr f hC' hT h']
    revert hh
    generalize flipB f C C' ⟨clusterOf C' u v, u, v, h', rfl⟩ = fl
    generalize s ⟨clusterOf C (f u) (f v), f u, f v, f.injective.ne h', rfl⟩ = t
    cases t <;> cases fl <;> simp

end Restr
section Edge
variable {X : Type} [Fintype X] [LinearOrder X] (B : Template) {C : X → X → X → Bool}
  (ξ : X → B.Loc) (r : IntNode C → B.Edge → Bool)

theorem mem_ES {e : B.Edge} {x' t : X} :
    t ∈ edgeSuffix B C ξ r e x' ↔
      (ξ t = Sum.inr e ∧ (t = x' ∨ CatBefore C (fun v => r v e) x' t)) ∨ t ∈ Below B ξ e.1 := by
  simp only [edgeSuffix, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

theorem L1 (hT : IsTreeRel C) {e : B.Edge} {x' t w : X} (hw : w ∉ edgeSuffix B C ξ r e x')
    (ht : t = x' ∨ CatBefore C (fun v => r v e) x' t) (hwt : w ≠ t) :
    w ∉ edgeSuffix B C ξ r e t := by
  intro hw'
  rw [mem_ES] at hw hw'
  rcases hw' with ⟨he, h | h⟩ | h
  · exact hwt h
  · apply hw; left; refine ⟨he, Or.inr ?_⟩
    rcases ht with rfl | ht
    · exact h
    · exact cb_trans hT _ ht h
  · exact hw (Or.inr h)

theorem lemE (hT : IsTreeRel C) {e : B.Edge} {x' a b w : X}
    (ha : a ∈ edgeSuffix B C ξ r e x') (hb : b ∈ edgeSuffix B C ξ r e x')
    (hw : w ∉ edgeSuffix B C ξ r e x') (hwa : w ≠ a) (hwb : w ≠ b) (hab : a ≠ b) :
    (a ∈ Below B ξ e.1 ∧ b ∈ Below B ξ e.1 ∧ w ∉ Below B ξ e.1) ∨
      (∃ t, (t = a ∨ t = b) ∧ ξ t = Sum.inr e ∧ a ∈ edgeSuffix B C ξ r e t ∧
        b ∈ edgeSuffix B C ξ r e t ∧ w ∉ edgeSuffix B C ξ r e t) := by
  have hwB : w ∉ Below B ξ e.1 := fun h => hw ((mem_ES B ξ r).2 (Or.inr h))
  have hw0 := hw
  rw [mem_ES] at ha hb
  rcases ha with ⟨hae, ha⟩ | haB <;> rcases hb with ⟨hbe, hb⟩ | hbB
  · right
    rcases cb_total hT (fun v => r v e) hab with h | h
    · exact ⟨a, Or.inl rfl, hae, (mem_ES B ξ r).2 (Or.inl ⟨hae, Or.inl rfl⟩),
        (mem_ES B ξ r).2 (Or.inl ⟨hbe, Or.inr h⟩), L1 B ξ r hT hw0 ha hwa⟩
    · exact ⟨b, Or.inr rfl, hbe, (mem_ES B ξ r).2 (Or.inl ⟨hae, Or.inr h⟩),
        (mem_ES B ξ r).2 (Or.inl ⟨hbe, Or.inl rfl⟩), L1 B ξ r hT hw0 hb hwb⟩
  · right
    exact ⟨a, Or.inl rfl, hae, (mem_ES B ξ r).2 (Or.inl ⟨hae, Or.inl rfl⟩),
        (mem_ES B ξ r).2 (Or.inr hbB), L1 B ξ r hT hw0 ha hwa⟩
  · right
    exact ⟨b, Or.inr rfl, hbe, (mem_ES B ξ r).2 (Or.inr haB),
        (mem_ES B ξ r).2 (Or.inl ⟨hbe, Or.inl rfl⟩), L1 B ξ r hT hw0 hb hwb⟩
  · left; exact ⟨haB, hbB, hwB⟩

end Edge

section Key
variable {X Y : Type} [Fintype X] [LinearOrder X] [Fintype Y] [LinearOrder Y]
  (B : Template) (f : Y ↪ X) {C : X → X → X → Bool} {C' : Y → Y → Y → Bool}
  (hC' : ∀ a b c, C' a b c = C (f a) (f b) (f c)) (hT : IsTreeRel C)
  (ξ : X → B.Loc) (r : IntNode C → B.Edge → Bool)

theorem below_restr (w : Y) (v : Fin B.n) :
    w ∈ Below B (fun y => ξ (f y)) v ↔ f w ∈ Below B ξ v := by
  simp [Below]

include hC' hT

theorem es_restr (e : B.Edge) (t w : Y) :
    w ∈ edgeSuffix B C' (fun y => ξ (f y)) (Phi f C C' r) e t ↔
      f w ∈ edgeSuffix B C ξ r e (f t) := by
  rw [mem_ES, mem_ES, below_restr, f.injective.eq_iff]
  have := cb_restr f hC' hT (fun v => r v e) t w
  beta_reduce at this
  simp only [Phi]
  rw [this]

theorem rawOut_restr (x y z : Y) :
    rawOut B C ξ r (f x) (f y) (f z) ↔
      rawOut B C' (fun y => ξ (f y)) (Phi f C C' r) x y z := by
  unfold rawOut
  simp only [f.injective.ne_iff, below_restr, es_restr B f hC' hT ξ r, hC']
  constructor
  · rintro ⟨hxy, hxz, hyz, hD⟩
    refine ⟨hxy, hxz, hyz, ?_⟩
    rcases hD with hD | ⟨e, x', hx', hy, hz, hx⟩ | hD
    · exact Or.inl hD
    · rcases lemE B ξ r hT hy hz hx (f.injective.ne hxy) (f.injective.ne hxz)
        (f.injective.ne hyz) with ⟨h1, h2, h3⟩ | ⟨t, ht, hte, h1, h2, h3⟩
      · exact Or.inl ⟨e.1, h1, h2, h3⟩
      · right; left
        rcases ht with rfl | rfl
        · exact ⟨e, y, hte, h1, h2, h3⟩
        · exact ⟨e, z, hte, h1, h2, h3⟩
    · exact Or.inr (Or.inr hD)
  · rintro ⟨hxy, hxz, hyz, hD⟩
    refine ⟨hxy, hxz, hyz, ?_⟩
    rcases hD with hD | ⟨e, t, ht, hy, hz, hx⟩ | hD
    · exact Or.inl hD
    · exact Or.inr (Or.inl ⟨e, f t, ht, hy, hz, hx⟩)
    · exact Or.inr (Or.inr hD)

end Key

theorem marg0 {α α' β : Type} [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
    [Fintype β] (g : α' → α) (hg : Function.Injective g) (ν : β → ℝ≥0∞) (hν : ∑ b, ν b = 1)
    (G : (α' → β) → ℝ≥0∞) :
    ∑ r : α → β, (∏ a, ν (r a)) * G (fun a' => r (g a')) =
      ∑ r' : α' → β, (∏ a', ν (r' a')) * G r' := by
  classical
  let P : α → Prop := fun a => ∃ a', g a' = a
  have hP : DecidablePred P := Classical.decPred P
  let e1 := Equiv.piEquivPiSubtypeProd P (fun _ => β)
  rw [← Fintype.sum_equiv e1.symm (fun q => (∏ a, ν (e1.symm q a)) * G (fun a' => e1.symm q (g a')))
    _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ (q1 : {a // P a} → β) (q2 : {a // ¬ P a} → β),
      (∏ a, ν (e1.symm (q1, q2) a)) * G (fun a' => e1.symm (q1, q2) (g a')) =
        ((∏ a : {a // P a}, ν (q1 a)) * G (fun a' => q1 ⟨g a', a', rfl⟩)) *
          ∏ a : {a // ¬ P a}, ν (q2 a) := by
    intro q1 q2
    rw [← Fintype.prod_subtype_mul_prod_subtype P (fun a => ν (e1.symm (q1, q2) a))]
    have ha : ∀ a : {a // P a}, e1.symm (q1, q2) a = q1 a := by
      intro a; simp [e1, Equiv.piEquivPiSubtypeProd_symm_apply, a.2]
    have hb : ∀ a : {a // ¬ P a}, e1.symm (q1, q2) a = q2 a := by
      intro a; simp [e1, Equiv.piEquivPiSubtypeProd_symm_apply, a.2]
    have hc : (fun a' => e1.symm (q1, q2) (g a')) = fun a' => q1 ⟨g a', a', rfl⟩ := by
      funext a'; exact ha ⟨g a', a', rfl⟩
    simp only [ha, hb]
    rw [hc]
    ring
  simp only [h1, ← Finset.mul_sum]
  have h2 : ∑ q2 : {a // ¬ P a} → β, ∏ a, ν (q2 a) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : {a // ¬ P a}) (b : β) => ν b)]
    simp [hν]
  simp only [h2, mul_one]
  let e2 : α' ≃ {a // P a} := Equiv.ofInjective g hg
  refine Fintype.sum_equiv (Equiv.arrowCongr e2 (Equiv.refl β)).symm _ _ ?_
  intro q1
  congr 1
  · exact (Fintype.prod_equiv e2 _ _ (fun a' => rfl)).symm


theorem marg {α α' β : Type} [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
    [Fintype β] (g : α' → α) (hg : Function.Injective g) (ν : β → ℝ≥0∞) (hν : ∑ b, ν b = 1)
    (σ : α' → β → β) (hσ : ∀ a, Function.Bijective (σ a)) (hσν : ∀ a b, ν (σ a b) = ν b)
    (G : (α' → β) → ℝ≥0∞) :
    ∑ r : α → β, (∏ a, ν (r a)) * G (fun a' => σ a' (r (g a'))) =
      ∑ r' : α' → β, (∏ a', ν (r' a')) * G r' := by
  rw [marg0 g hg ν hν (fun r' => G (fun a' => σ a' (r' a')))]
  let E : (α' → β) ≃ (α' → β) :=
    Equiv.piCongrRight (fun a => Equiv.ofBijective (σ a) (hσ a))
  refine Fintype.sum_equiv E _ _ ?_
  intro r'
  simp only [E, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.ofBijective_apply, hσν]
  rfl


theorem assemble {X Y I J L E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L] [Fintype E]
    (p : L → ℝ≥0∞) (hp : ∑ b, p b = 1) (ν : E → ℝ≥0∞) (hν : ∑ b, ν b = 1)
    (f : Y → X) (hf : Function.Injective f) (g : J → I) (hg : Function.Injective g)
    (σ : J → E → E) (hσ : ∀ a, Function.Bijective (σ a)) (hσν : ∀ a b, ν (σ a b) = ν b)
    (H : (Y → L) → (J → E) → ℝ≥0∞) :
    ∑ ξ : X → L, ∑ r : I → E, (∏ x, p (ξ x)) * (∏ v, ν (r v)) *
        H (fun y => ξ (f y)) (fun j => σ j (r (g j))) =
      ∑ ξ' : Y → L, ∑ r' : J → E, (∏ y, p (ξ' y)) * (∏ v, ν (r' v)) * H ξ' r' := by
  calc _ = ∑ ξ : X → L, (∏ x, p (ξ x)) *
        ∑ r' : J → E, (∏ j, ν (r' j)) * H (fun y => ξ (f y)) r' := by
          refine Finset.sum_congr rfl (fun ξ _ => ?_)
          rw [← marg g hg ν hν σ hσ hσν (H (fun y => ξ (f y))), Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          ring
    _ = ∑ ξ' : Y → L, (∏ y, p (ξ' y)) * ∑ r' : J → E, (∏ j, ν (r' j)) * H ξ' r' :=
          marg f hf p hp (fun _ => id) (fun _ => Function.bijective_id) (fun _ _ => rfl)
            (fun ξ' => ∑ r' : J → E, (∏ j, ν (r' j)) * H ξ' r')
    _ = _ := by
          refine Finset.sum_congr rfl (fun ξ _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          ring

theorem dec_eq {P : Prop} [Decidable P] {b : Bool} (h : b = true ↔ P) : decide P = b := by
  cases b <;> simp_all

theorem pmf_sum {Z : Type} [Fintype Z] (q : PMF Z) : ∑ b, q b = 1 := by
  simpa [tsum_fintype] using q.tsum_coe

theorem main {X Y : Type} [Fintype X] [LinearOrder X] [Fintype Y] [LinearOrder Y]
    (B : Template) (p : PMF B.Loc) (ν : PMF (B.Edge → Bool)) (hν : IsCentrallySymmetric ν)
    (f : Y ↪ X) (C : X → X → X → Bool) (hT : IsTreeRel C) (C' : Y → Y → Y → Bool)
    (hC' : ∀ a b c, C' a b c = C (f a) (f b) (f c)) (R' : Y → Y → Y → Bool) :
    (∑ R ∈ Finset.univ.filter (fun R : X → X → X → Bool =>
        (fun a b c => R (f a) (f b) (f c)) = R'), basicRawLaw B p ν C R) =
      basicRawLaw B p ν C' R' := by
  have step1 : ∀ (ξ : X → B.Loc) (r : IntNode C → B.Edge → Bool),
      (∑ R ∈ Finset.univ.filter (fun R : X → X → X → Bool =>
          (fun a b c => R (f a) (f b) (f c)) = R'),
        (if ∀ a b c, (R a b c = true ↔ rawOut B C ξ r a b c) then (1 : ℝ≥0∞) else 0)) =
      (if ∀ a b c, (R' a b c = true ↔ rawOut B C' (fun y => ξ (f y)) (Phi f C C' r) a b c)
        then 1 else 0) := by
    intro ξ r
    let D : X → X → X → Bool := fun a b c => decide (rawOut B C ξ r a b c)
    have hD : ∀ R : X → X → X → Bool,
        (∀ a b c, (R a b c = true ↔ rawOut B C ξ r a b c)) ↔ R = D := by
      intro R
      constructor
      · intro h; funext a b c; exact (dec_eq (h a b c)).symm
      · rintro rfl a b c; simp [D]
    by_cases hDF : (fun a b c => D (f a) (f b) (f c)) = R'
    · rw [Finset.sum_eq_single_of_mem D (by simp [hDF])]
      · rw [if_pos ((hD D).2 rfl), if_pos]
        intro a b c
        rw [← hDF]
        simp only [D, decide_eq_true_iff]
        exact rawOut_restr B f hC' hT ξ r a b c
      · intro R _ hRD
        rw [if_neg (fun h => hRD ((hD R).1 h))]
    · rw [Finset.sum_eq_zero, if_neg]
      · intro h
        apply hDF
        funext a b c
        exact dec_eq ((h a b c).trans (rawOut_restr B f hC' hT ξ r a b c).symm)
      · intro R hR
        rw [if_neg]
        intro h
        rw [(hD R).1 h] at hR
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
        exact hDF hR
  unfold basicRawLaw
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl (fun ξ _ => ?_)).trans
    (assemble (fun q => p q) (pmf_sum p) (fun b => ν b) (pmf_sum ν) f f.injective
      (gmap f C C') (gmap_inj f hC') (fun j b e => xor (b e) (flipB f C C' j)) ?_ ?_
      (fun ξ' r' => if ∀ a b c, (R' a b c = true ↔ rawOut B C' ξ' r' a b c) then 1 else 0))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← Finset.mul_sum]
    congr 1
    exact step1 ξ r
  · intro j
    apply Function.Involutive.bijective
    intro b
    funext e
    cases flipB f C C' j <;> simp
  · intro j b
    cases flipB f C C' j
    · simp
    · simpa using hν b

theorem main_bij {X Y : Type} [Fintype X] [LinearOrder X] [Fintype Y] [LinearOrder Y]
    (B : Template) (p : PMF B.Loc) (ν : PMF (B.Edge → Bool)) (hν : IsCentrallySymmetric ν)
    (f : Y ↪ X) (hf : Function.Surjective f) (C : X → X → X → Bool) (hT : IsTreeRel C)
    (C' : Y → Y → Y → Bool)
    (hC' : ∀ a b c, C' a b c = C (f a) (f b) (f c)) (R : X → X → X → Bool) :
    basicRawLaw B p ν C' (fun a b c => R (f a) (f b) (f c)) = basicRawLaw B p ν C R := by
  rw [← main B p ν hν f C hT C' hC']
  have hfil : Finset.univ.filter (fun R0 : X → X → X → Bool =>
      (fun a b c => R0 (f a) (f b) (f c)) = (fun a b c => R (f a) (f b) (f c))) = {R} := by
    ext R0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      funext a b c
      obtain ⟨a', rfl⟩ := hf a
      obtain ⟨b', rfl⟩ := hf b
      obtain ⟨c', rfl⟩ := hf c
      exact congrFun (congrFun (congrFun h a') b') c'
    · rintro rfl; rfl
  rw [hfil, Finset.sum_singleton]

end PhyloCSP.BTAux

open PhyloCSP in
theorem solution (B : Template) (p : PMF B.Loc) (ν : PMF (B.Edge → Bool))
    (hν : IsCentrallySymmetric ν) (S S' : Finset ℕ) (σ : ↥S ≃ ↥S') (T : Pattern ↥S)
    (R : ↥S → ↥S → ↥S → Bool) :
    basicRawLaw B p ν (T.relabel σ).1 (fun a b c => R (σ.symm a) (σ.symm b) (σ.symm c)) =
      basicRawLaw B p ν T.1 R :=
  PhyloCSP.BTAux.main_bij B p ν hν σ.symm.toEmbedding σ.symm.surjective T.1 T.2
    (T.relabel σ).1 (fun _ _ _ => rfl) R
