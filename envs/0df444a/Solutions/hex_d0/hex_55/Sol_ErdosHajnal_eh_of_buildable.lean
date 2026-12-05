-- Prove2me | solution 1 for ErdosHajnal.eh_of_buildable
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-05T00:10:41.993426+00:00
-- url     : https://prove2.me/submissions/eaf4f7e9-e03c-4079-9e87-eef0368bf157
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Card
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime
import Definitions.hex_5c.hex_25.Def_ErdosHajnal_Buildable
import Theorems.hex_2d.hex_33.Thm_ErdosHajnal_atMostFour
import Theorems.hex_0c.hex_f9.Thm_ErdosHajnal_substitution
import Theorems.hex_1c.hex_d3.Thm_ErdosHajnal_eh_of_leaf

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

/-! ### Heredity of buildability -/

lemma isModule_map_iso {V W : Type} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {M : Finset V} :
    IsModule G M ↔ IsModule G' (M.map e.toEquiv.toEmbedding) := by
  constructor
  · intro hM x hx
    have hx' : e.symm x ∉ M := by
      intro hmem
      exact hx (Finset.mem_map.mpr ⟨e.symm x, hmem, by simp⟩)
    rcases hM (e.symm x) hx' with h | h
    · left
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
      simpa using (e.map_rel_iff (a := e.symm x) (b := y)).2 (h y hy)
    · right
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
      intro hc
      exact h y hy ((e.map_rel_iff (a := e.symm x) (b := y)).1 (by simpa using hc))
  · intro hM x hx
    have hx' : e x ∉ M.map e.toEquiv.toEmbedding := by
      intro hmem
      obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hmem
      apply hx
      have : y = x := e.injective hyx
      rwa [this] at hy
    rcases hM (e x) hx' with h | h
    · left
      intro y hy
      exact (e.map_rel_iff (a := x) (b := y)).1 (by
        simpa using h (e y) (Finset.mem_map.mpr ⟨y, hy, rfl⟩))
    · right
      intro y hy
      intro hc
      exact h (e y) (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
        ((e.map_rel_iff (a := x) (b := y)).2 hc)

lemma isPrimeGraph_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    IsPrimeGraph G ↔ IsPrimeGraph G' := by
  constructor
  · intro h M hM
    have hM' : IsModule G (M.map e.symm.toEquiv.toEmbedding) :=
      (isModule_map_iso e.symm).1 hM
    rcases h (M.map e.symm.toEquiv.toEmbedding) hM' with h0 | h1 | h2
    · left
      have h0' : M.map e.symm.toEquiv.toEmbedding = ∅ := h0
      have := congrArg (Finset.map e.toEquiv.toEmbedding) h0'
      simpa [Finset.map_eq_empty] using this
    · right; left
      have h1' : M.map e.symm.toEquiv.toEmbedding = Finset.univ := h1
      have := congrArg (Finset.map e.toEquiv.toEmbedding) h1'
      simpa [Finset.map_map, Finset.map_univ_equiv] using this
    · right; right
      rw [← Finset.card_map e.symm.toEquiv.toEmbedding, h2]
  · intro h M hM
    have hM' : IsModule G' (M.map e.toEquiv.toEmbedding) :=
      (isModule_map_iso e).1 hM
    rcases h (M.map e.toEquiv.toEmbedding) hM' with h0 | h1 | h2
    · left
      have h0' : M.map e.toEquiv.toEmbedding = ∅ := h0
      have := congrArg (Finset.map e.symm.toEquiv.toEmbedding) h0'
      simpa [Finset.map_eq_empty] using this
    · right; left
      have h1' : M.map e.toEquiv.toEmbedding = Finset.univ := h1
      have := congrArg (Finset.map e.symm.toEquiv.toEmbedding) h1'
      simpa [Finset.map_map, Finset.map_univ_equiv] using this
    · right; right
      rw [← Finset.card_map e.toEquiv.toEmbedding, h2]

noncomputable def doubleInduceEquiv {V : Type} [DecidableEq V] (s : Set V)
    (t : Finset s) :
    {x : s // x ∈ t} ≃ {v : V // v ∈ t.image Subtype.val} :=
  (Equiv.subtypeSubtypeEquivSubtypeExists (fun x : V => x ∈ s) (fun x : s => x ∈ t)).trans
    (Equiv.subtypeEquivRight fun v : V => by
      constructor
      · rintro ⟨_, hx⟩
        exact Finset.mem_image.mpr ⟨⟨v, ‹v ∈ s›⟩, hx, rfl⟩
      · intro hv
        obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp hv
        subst hxv
        exact ⟨x.2, hx⟩)

noncomputable def doubleInduceIso {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (s : Set V) (t : Finset s) :
    ((G.induce s).induce (t : Set s)) ≃g
      G.induce ((t.image Subtype.val : Finset V) : Set V) where
  toFun := doubleInduceEquiv s t
  invFun := (doubleInduceEquiv s t).symm
  left_inv := (doubleInduceEquiv s t).left_inv
  right_inv := (doubleInduceEquiv s t).right_inv
  map_rel_iff' := by
    intro x y
    rfl


def induceFinsetUnivIso {V : Type} [Fintype V] (G : SimpleGraph V) :
    G.induce (((Finset.univ : Finset V) : Set V)) ≃g G where
  toFun x := x.1
  invFun v := ⟨v, by simp⟩
  left_inv x := by ext; rfl
  right_inv v := rfl
  map_rel_iff' := by intro x y; rfl

lemma isBuildable_induce_set {V : Type} [Fintype V] (G : SimpleGraph V) (s : Set V)
    [Fintype s] (h : IsBuildable G) : IsBuildable (G.induce s) := by
  classical
  intro t ht hprime
  let t' : Finset V := t.image Subtype.val
  have ht' : 3 ≤ t'.card := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact ht
  have hprime' : IsPrimeGraph (G.induce (t' : Set V)) :=
    (isPrimeGraph_iso (doubleInduceIso G s t)).1 hprime
  obtain ⟨v, hv, w, hw, hadj, huniq⟩ := h t' ht' hprime'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨x, hx, y, hy, hadj, ?_⟩
  intro u hu hux
  have hu' : u.1 ∈ t' := Finset.mem_image.mpr ⟨u, hu, rfl⟩
  have hux' : G.Adj x.1 u.1 := hux
  exact Subtype.ext (huniq u.1 hu' hux')

lemma isBuildable_of_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (h : IsBuildable G) : IsBuildable G' := by
  intro s hs hprime
  let s' : Finset V := s.map e.symm.toEquiv.toEmbedding
  have hs' : 3 ≤ s'.card := by rwa [Finset.card_map]
  have hbij : Set.BijOn e (s' : Set V) (s : Set W) := by
    refine ⟨?_, e.injective.injOn, ?_⟩
    · intro v hv
      obtain ⟨y, hy, hyv⟩ := Finset.mem_map.mp hv
      have : y = e v := by simpa using congrArg e hyv
      rwa [this] at hy
    · intro w hw
      refine ⟨e.symm w, ?_, by simp⟩
      exact Finset.mem_map.mpr ⟨w, hw, by simp⟩
  have hiso : G.induce (s' : Set V) ≃g G'.induce (s : Set W) := e.induce hbij
  have hprime' : IsPrimeGraph (G.induce (s' : Set V)) := (isPrimeGraph_iso hiso).2 hprime
  obtain ⟨v, hv, w, hw, hadj, huniq⟩ := h s' hs' hprime'
  refine ⟨e v, hbij.mapsTo hv, e w, hbij.mapsTo hw, ?_, ?_⟩
  · exact (e.map_rel_iff (a := v) (b := w)).2 hadj
  · intro u hu hue
    have hsu : e.symm u ∈ s' := by
      exact Finset.mem_map.mpr ⟨u, hu, by simp⟩
    have hadj' : G.Adj v (e.symm u) :=
      (e.map_rel_iff (a := v) (b := e.symm u)).1 (by simpa using hue)
    have huniq' := huniq (e.symm u) hsu hadj'
    rw [← huniq']
    exact (e.apply_symm_apply u).symm

lemma isBuildable_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    IsBuildable G ↔ IsBuildable G' :=
  ⟨isBuildable_of_iso e, isBuildable_of_iso e.symm⟩

lemma compl_induce_eq {V : Type} (G : SimpleGraph V) (s : Set V) :
    (G.induce s)ᶜ = Gᶜ.induce s := by
  ext u v
  simp only [SimpleGraph.compl_adj, SimpleGraph.induce_adj]
  constructor
  · rintro ⟨hne, hnadj⟩
    refine ⟨?_, hnadj⟩
    intro h
    exact hne (Subtype.ext h)
  · rintro ⟨hne, hnadj⟩
    refine ⟨?_, hnadj⟩
    intro h
    exact hne (congrArg Subtype.val h)

lemma isBuildable_compl_induce_set {V : Type} [Fintype V] (G : SimpleGraph V) (s : Set V)
    [Fintype s] (h : IsBuildable Gᶜ) : IsBuildable (G.induce s)ᶜ := by
  rw [compl_induce_eq]
  exact isBuildable_induce_set Gᶜ s h

def complIso {V W : Type} {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    Gᶜ ≃g G'ᶜ where
  toFun := e.toEquiv
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_rel_iff' := by
    intro v w
    simp [SimpleGraph.compl_adj, e.map_rel_iff]

/-! ### The quotient of a homogeneous partition -/

namespace HomPartition

variable {V ι : Type} {G : SimpleGraph V} (P : HomPartition G ι)

noncomputable def rep (i : ι) : V := Classical.choose (P.nonempty i)

lemma rep_mem (i : ι) : P.rep i ∈ P.block i := Classical.choose_spec (P.nonempty i)

lemma rep_injective [Fintype ι] : Function.Injective P.rep := by
  intro i j hij
  by_contra hne
  exact (Finset.disjoint_left.mp (P.pairwiseDisjoint hne) (P.rep_mem i))
    (hij ▸ P.rep_mem j)

end HomPartition

open HomPartition

noncomputable def quotientIso {V ι : Type} [Fintype V] [Fintype ι] [DecidableEq V]
    (G : SimpleGraph V) (P : HomPartition G ι) :
    P.quotient ≃g
      G.induce ((Finset.univ.image P.rep : Finset V) : Set V) where
  toFun i := ⟨P.rep i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  invFun x := by
    classical
    exact Classical.choose (Finset.mem_image.mp x.2)
  left_inv i := by
    classical
    have h := Classical.choose_spec (Finset.mem_image.mp
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩ :
        P.rep i ∈ Finset.univ.image P.rep))
    exact P.rep_injective h.2
  right_inv x := by
    classical
    have h := Classical.choose_spec (Finset.mem_image.mp x.2)
    ext
    exact h.2
  map_rel_iff' := by
    classical
    intro i j
    change G.Adj (P.rep i) (P.rep j) ↔ P.quotient.Adj i j
    have hquot : P.quotient.Adj i j ↔ i ≠ j ∧
        ((∀ x ∈ P.block i, ∀ y ∈ P.block j, G.Adj x y) ∨
          (∀ x ∈ P.block j, ∀ y ∈ P.block i, G.Adj x y)) := by
      change (SimpleGraph.fromRel
        (fun i j => ∀ x ∈ P.block i, ∀ y ∈ P.block j, G.Adj x y)).Adj i j ↔ _
      rw [SimpleGraph.fromRel_adj]
    by_cases hij : i = j
    · subst hij
      simp
    · have hhom := P.homogeneous i j hij
      constructor
      · intro hadj
        rw [hquot]
        refine ⟨hij, Or.inl ?_⟩
        rcases hhom with h | h
        · exact h
        · exact absurd hadj (h (P.rep i) (P.rep_mem i) (P.rep j) (P.rep_mem j))
      · intro hq
        rw [hquot] at hq
        rcases hq with ⟨_, h | h⟩
        · exact h (P.rep i) (P.rep_mem i) (P.rep j) (P.rep_mem j)
        · exact (h (P.rep j) (P.rep_mem j) (P.rep i) (P.rep_mem i)).symm

/-! ### The homogeneous partition attached to a nontrivial module -/

noncomputable def modulePartition {V : Type} (G : SimpleGraph V) (M : Finset V)
    (hM : IsModule G M) (hne : M.Nonempty) :
    HomPartition G (Option {x : V // x ∉ M}) where
  block := fun i => match i with
    | none => M
    | some x => {x.1}
  nonempty := by
    intro i
    match i with
    | none => exact hne
    | some x => exact Finset.singleton_nonempty x.1
  pairwiseDisjoint := by
    intro i j hij
    match i, j with
    | none, none => exact absurd rfl hij
    | none, some x => exact Finset.disjoint_singleton_right.mpr x.2
    | some x, none => exact Finset.disjoint_singleton_left.mpr x.2
    | some x, some y =>
        rw [Finset.disjoint_singleton]
        intro hxy
        exact hij (congrArg some (Subtype.ext hxy))
  cover := by
    intro v
    by_cases hv : v ∈ M
    · exact ⟨none, hv⟩
    · exact ⟨some ⟨v, hv⟩, by simp⟩
  homogeneous := by
    intro i j hij
    match i, j with
    | none, none => exact absurd rfl hij
    | none, some x =>
        rcases hM x.1 x.2 with h | h
        · left
          intro a ha b hb
          rw [Finset.mem_singleton] at hb
          subst hb
          exact (h a ha).symm
        · right
          intro a ha b hb
          rw [Finset.mem_singleton] at hb
          subst hb
          exact fun hc => h a ha hc.symm
    | some x, none =>
        rcases hM x.1 x.2 with h | h
        · left
          intro a ha b hb
          rw [Finset.mem_singleton] at ha
          subst ha
          exact h b hb
        · right
          intro a ha b hb
          rw [Finset.mem_singleton] at ha
          subst ha
          exact h b hb
    | some x, some y =>
        by_cases hxy : G.Adj x.1 y.1
        · left
          intro a ha b hb
          rw [Finset.mem_singleton] at ha hb
          subst ha
          subst hb
          exact hxy
        · right
          intro a ha b hb
          rw [Finset.mem_singleton] at ha hb
          subst ha
          subst hb
          exact hxy

/-! ### Isomorphism invariance of the Erdős–Hajnal property -/

lemma isIndContained_congr_left {V V' W : Type} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (X : SimpleGraph W) : G ⊴ X ↔ G' ⊴ X := by
  rw [isIndContained_iff_exists_iso_induce, isIndContained_iff_exists_iso_induce]
  exact exists_congr fun s => ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

lemma eh_of_iso {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : ErdosHajnalConjectureFor G ↔ ErdosHajnalConjectureFor G' := by
  unfold ErdosHajnalConjectureFor
  refine exists_congr fun c => ?_
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_⟩
    intro X _ Y hY
    refine h (V := X) Y ?_
    intro hG
    exact hY ((isIndContained_congr_left e Y).1 hG)
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_⟩
    intro X _ Y hY
    refine h (V := X) Y ?_
    intro hG
    exact hY ((isIndContained_congr_left e Y).2 hG)

end ErdosHajnal

open ErdosHajnal

/-! ### The main induction -/

theorem solution {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : IsBuildable G) (hc : IsBuildable Gᶜ) :
    ErdosHajnalConjectureFor G := by
  classical
  have key : ∀ n : ℕ, ∀ (V : Type) [Fintype V], Fintype.card V = n →
      ∀ (G : SimpleGraph V), IsBuildable G → IsBuildable Gᶜ →
        ErdosHajnalConjectureFor G := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih V _ hV G hb hbc
    by_cases hn : n ≤ 4
    · exact atMostFour G (by omega)
    · push_neg at hn
      by_cases hprime : IsPrimeGraph G
      · -- prime case: remove a degree-one vertex and use leaf reduction
        have h3 : 3 ≤ Fintype.card V := by omega
        have hprime_univ : IsPrimeGraph (G.induce (((Finset.univ : Finset V) : Set V))) := by
          exact (isPrimeGraph_iso (induceFinsetUnivIso G)).2 hprime
        obtain ⟨v, -, w, -, hadj, huniq⟩ :=
          hb (Finset.univ : Finset V) (by simpa using h3) hprime_univ
        have hv : ∃ w : V, G.Adj v w ∧ ∀ u : V, G.Adj v u → u = w :=
          ⟨w, hadj, fun u hu => huniq u (Finset.mem_univ u) hu⟩
        let s : Set V := {x : V | x ≠ v}
        have hcard_s : Fintype.card s = n - 1 := by
          have h1 : Fintype.card s = Fintype.card V - 1 := by
            change Fintype.card {x : V // x ≠ v} = Fintype.card V - 1
            rw [Fintype.card_subtype_compl (fun x : V => x = v)]
            simp
          omega
        have hlt : Fintype.card s < n := by omega
        have hb_s : IsBuildable (G.induce s) := isBuildable_induce_set G s hb
        have hbc_s : IsBuildable (G.induce s)ᶜ := isBuildable_compl_induce_set G s hbc
        have hEH_s : ErdosHajnalConjectureFor (G.induce s) :=
          ih (Fintype.card s) hlt s rfl (G.induce s) hb_s hbc_s
        exact eh_of_leaf G v hv hEH_s
      · -- non-prime case: substitute along a nontrivial module
        have hmod : ∃ M : Finset V, IsModule G M ∧ 2 ≤ M.card ∧ M.card < Fintype.card V := by
          by_contra hcon
          apply hprime
          intro M hM
          by_cases h0 : M = ∅
          · exact Or.inl h0
          by_cases h1 : M = Finset.univ
          · exact Or.inr (Or.inl h1)
          have hpos : 0 < M.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
          have hle : M.card ≤ Fintype.card V := Finset.card_le_univ M
          have hlt : M.card < Fintype.card V := by
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact hlt
            · exact absurd (Finset.eq_univ_of_card M heq) h1
          by_cases h2 : M.card = 1
          · exact Or.inr (Or.inr h2)
          · exfalso
            apply hcon
            exact ⟨M, hM, by omega, hlt⟩
        obtain ⟨M, hM, hM2, hMlt⟩ := hmod
        have hne : M.Nonempty := Finset.card_pos.mp (by omega)
        let Q : HomPartition G (Option {x : V // x ∉ M}) := modulePartition G M hM hne
        have hquot_card : Fintype.card (Option {x : V // x ∉ M}) < n := by
          have h1 : Fintype.card (Option {x : V // x ∉ M}) =
              Fintype.card V - M.card + 1 := by
            rw [Fintype.card_option, Fintype.card_subtype_compl (fun x : V => x ∈ M),
              Fintype.card_coe]
          omega
        have hquot_buildable : IsBuildable Q.quotient := by
          have hT : IsBuildable
              (G.induce ((Finset.univ.image Q.rep : Finset V) : Set V)) :=
            isBuildable_induce_set G _ hb
          exact (isBuildable_iso (quotientIso G Q)).2 hT
        have hquot_buildable_compl : IsBuildable Q.quotientᶜ := by
          have hT : IsBuildable
              (G.induce ((Finset.univ.image Q.rep : Finset V) : Set V))ᶜ := by
            rw [compl_induce_eq]
            exact isBuildable_induce_set Gᶜ _ hbc
          exact (isBuildable_iso (complIso (quotientIso G Q))).2 hT
        have hEH_quot : ErdosHajnalConjectureFor Q.quotient :=
          ih (Fintype.card (Option {x : V // x ∉ M})) hquot_card
            (Option {x : V // x ∉ M}) rfl Q.quotient hquot_buildable hquot_buildable_compl
        have hparts : ∀ i : Option {x : V // x ∉ M},
            ErdosHajnalConjectureFor (G.induce (Q.block i : Set V)) := by
          intro i
          have hblock_card : (Q.block i).card < n := by
            match i with
            | none =>
                rw [show Q.block none = M from rfl]
                omega
            | some x =>
                rw [show Q.block (some x) = {x.1} from rfl, Finset.card_singleton]
                omega
          have hb_block : IsBuildable (G.induce (Q.block i : Set V)) :=
            isBuildable_induce_set G _ hb
          have hbc_block : IsBuildable (G.induce (Q.block i : Set V))ᶜ :=
            isBuildable_compl_induce_set G _ hbc
          exact ih (Q.block i).card hblock_card {x : V // x ∈ Q.block i}
            (Fintype.card_coe (Q.block i)) (G.induce (Q.block i : Set V)) hb_block hbc_block
        exact substitution G Q hEH_quot hparts
  exact key (Fintype.card V) V rfl G h hc
