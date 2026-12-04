-- Prove2me | solution 1 for NetworkSumSecure.Solvability.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T09:49:35.428268+00:00
-- url     : https://prove2.me/submissions/c84a8a9b-e8f0-44d1-9520-3362c715423c

import Mathlib
import Definitions.hex_7b.hex_37.Def_NetworkSumSecure_Solvability_network
import Definitions.hex_60.hex_8b.Def_NetworkSumSecure_Solvability_algorithm
import Theorems.hex_b5.hex_10.Thm_DirKECC1549_Main_edge_menger_avoid
import Theorems.hex_8a.hex_f3.Thm_NetworkSumSecure_Solvability_Supplement_theorem_2

section
open Classical

namespace NetworkSumSecure.Solvability
namespace Dev.Path

variable {V E U : Type}

variable {N : Network V E U}

end Dev.Path
end NetworkSumSecure.Solvability
end

section
open Classical

namespace NetworkSumSecure.Solvability
namespace Dev.Aug

variable {V E U : Type}

/-- The network with a super-source `none` and one source edge per coordinate. -/
def aug (N : Network V E U) (z : U → ℕ) :
    AtomicDynRouting.ResidenceTime.Network (Option V) (E ⊕ Coord z) :=
  { tail := Sum.elim (fun e => some (N.graph.tail e)) (fun _ => none)
    head := Sum.elim (fun e => some (N.graph.head e)) (fun c => some (N.user c.1)) }

theorem menger_generic {W A : Type} [Fintype W] [Fintype A]
    (G : AtomicDynRouting.ResidenceTime.Network W A) (s t : W) (k : ℕ)
    (h : ∀ X : Finset A, X.card < k → ∃ p, G.IsPathFrom s t p ∧ ∀ e ∈ p, e ∉ X) :
    ∃ P : Fin k → List A, (∀ i, G.IsPathFrom s t (P i)) ∧
      ∀ i j, i ≠ j → ∀ e, e ∈ P i → e ∉ P j := by
  classical
  let φV := Fintype.equivFin W
  let φE := Fintype.equivFin A
  let D : Fin (Fintype.card A) → Fin (Fintype.card W) × Fin (Fintype.card W) :=
    fun a => (φV (G.tail (φE.symm a)), φV (G.head (φE.symm a)))
  have toD : ∀ (p : List A) (u w : W), G.IsPathFrom u w p →
      DirKECC1549.Main.IsWalk D (φV u) (p.map φE) (φV w) := by
    intro p
    induction p with
    | nil => intro u w h; cases h; exact .nil _
    | cons e p ih =>
      intro u w h
      refine .cons (φE e) _ ?_ ?_
      · show φV (G.tail (φE.symm (φE e))) = φV u
        rw [Equiv.symm_apply_apply, h.1]
      · have := ih _ _ h.2
        show DirKECC1549.Main.IsWalk D (φV (G.head (φE.symm (φE e)))) _ _
        rw [Equiv.symm_apply_apply]; exact this
  have back : ∀ u p w, DirKECC1549.Main.IsWalk D u p w →
      G.IsPathFrom (φV.symm u) (φV.symm w) (p.map φE.symm) := by
    intro u p w h
    induction h with
    | nil u => exact rfl
    | cons e p he _ ih =>
      refine ⟨?_, ?_⟩
      · rw [← he]; simp [D]
      · simpa [D] using ih
  have := (DirKECC1549.Main.edge_menger_avoid D k (φV s) (φV t)).mpr (by
    intro X hX
    obtain ⟨p, hp, hav⟩ := h (X.map φE.symm.toEmbedding) (by simpa using hX)
    refine ⟨p.map φE, toD p _ _ hp, ?_⟩
    intro a ha hax
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact hav e he (Finset.mem_map.mpr ⟨φE e, hax, by simp⟩))
  obtain ⟨P, hP, hd⟩ := this
  refine ⟨fun i => (P i).map φE.symm, fun i => ?_, fun i j hij e hi hj => ?_⟩
  · have := back _ _ _ (hP i).1
    simpa using this
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    obtain ⟨b, hb, hab⟩ := List.mem_map.mp hj
    have : b = a := φE.symm.injective hab
    subst this
    exact Finset.disjoint_left.mp (hd i j hij) (by simpa using ha) (by simpa using hb)

theorem lift_path (N : Network V E U) (z : U → ℕ) :
    ∀ (p : List E) (u w : V), N.graph.IsPathFrom u w p →
      (aug N z).IsPathFrom (some u) (some w) (p.map Sum.inl) := by
  intro p
  induction p with
  | nil => intro u w h; cases h; exact rfl
  | cons e p ih =>
    intro u w h
    exact ⟨congrArg some h.1, ih _ _ h.2⟩

theorem lower_path (N : Network V E U) (z : U → ℕ) :
    ∀ (p : List (E ⊕ Coord z)) (u w : V), (aug N z).IsPathFrom (some u) (some w) p →
      ∃ q : List E, p = q.map Sum.inl ∧ N.graph.IsPathFrom u w q := by
  intro p
  induction p with
  | nil => intro u w h; exact ⟨[], rfl, Option.some.inj h⟩
  | cons e p ih =>
    intro u w h
    rcases e with e | c
    · obtain ⟨h1, h2⟩ := h
      obtain ⟨q, hq, hq'⟩ := ih _ _ h2
      exact ⟨e :: q, by simp [hq], Option.some.inj h1, hq'⟩
    · have := h.1
      simp [aug] at this

theorem paths_of_aug [Fintype V] [Fintype E] [Fintype U] (N : Network V E U) (z : U → ℕ) (k : ℕ)
    (h : ∀ X : Finset (E ⊕ Coord z), X.card < k →
      ∃ p, (aug N z).IsPathFrom none (some N.server) p ∧ ∀ e ∈ p, e ∉ X) :
    ∃ Q : Fin k → UserPath N, EdgeDisjoint Q ∧ ∀ i, pathCount Q i ≤ 1 + z i := by
  classical
  obtain ⟨P, hP, hd⟩ := menger_generic (aug N z) none (some N.server) k h
  have dec : ∀ j, ∃ (c : Coord z) (p : UserPath N), p.start = c.1 ∧
      P j = Sum.inr c :: p.edges.map Sum.inl := by
    intro j
    have hj := hP j
    rcases hPj : P j with _ | ⟨e, l⟩
    · rw [hPj] at hj
      exact absurd hj (by simp [AtomicDynRouting.ResidenceTime.Network.IsPathFrom])
    rw [hPj] at hj
    obtain ⟨h1, h2⟩ := hj
    rcases e with e | c
    · simp [aug] at h1
    obtain ⟨q, hq, hq'⟩ := lower_path N z l (N.user c.1) N.server h2
    have hne : q ≠ [] := by
      intro h0
      subst h0
      exact N.user_ne_server c.1 hq'
    exact ⟨c, ⟨c.1, q, hne, hq'⟩, rfl, by rw [hq]⟩
  choose c Q hs hQ using dec
  refine ⟨Q, ?_, ?_⟩
  · intro j k' hjk e hej hek
    refine hd j k' hjk (Sum.inl e) ?_ ?_
    · rw [hQ]; simp [hej]
    · rw [hQ]; simp [hek]
  · intro i
    unfold pathCount
    have : ∀ j, (Q j).start = i → ∃ o : Option (Fin (z i)), c j = ⟨i, o⟩ := by
      intro j hj
      rw [hs j] at hj
      rcases hcj : c j with ⟨u, o⟩
      rw [hcj] at hj
      subst hj
      exact ⟨o, rfl⟩
    choose o ho using this
    have hinj : Function.Injective (fun j : {j : Fin k // (Q j).start = i} => o j.1 j.2) := by
      intro a b hab
      by_contra hne
      have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
      have hc : c a.1 = c b.1 := by
        rw [ho a.1 a.2, ho b.1 b.2]
        exact congrArg (Sigma.mk (β := fun i => Option (Fin (z i))) i) hab
      refine hd a.1 b.1 hne' (Sum.inr (c a.1)) ?_ ?_
      · rw [hQ]; simp
      · rw [hQ, hc]; simp
    have := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_subtype, Fintype.card_option, Fintype.card_fin] at this
    omega

end Dev.Aug
end NetworkSumSecure.Solvability
end

section
open Classical
open scoped BigOperators

namespace NetworkSumSecure.Solvability
namespace Dev.T1

variable {V E U : Type} [Fintype V] [Fintype E] [Fintype U]

theorem le_mincut_of_paths (N : Network V E U) (n : ℕ) (h : HasPaths N n) : n ≤ mincut N := by
  classical
  obtain ⟨Q, hQ⟩ := h
  unfold mincut
  apply Finset.le_min'
  intro c hc
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hc
  have hcut : IsCut N C := (Finset.mem_filter.mp hC).2
  have hm : ∀ j : Fin n, ∃ e ∈ (Q j).edges, e ∈ C := fun j => hcut (Q j)
  choose f hf hfC using hm
  have hinj : Function.Injective (fun j => (⟨f j, hfC j⟩ : C)) := by
    intro a b hab
    by_contra hne
    have h1 : f a = f b := congrArg Subtype.val hab
    exact hQ a b hne (f a) (hf a) (h1 ▸ hf b)
  have := Fintype.card_le_of_injective _ hinj
  simpa using this

theorem paths_of_mincut (N : Network V E U) (r : ℕ) (h : r + 1 ≤ mincut N) :
    HasPaths N (r + 1) := by
  classical
  obtain ⟨Q, hQ, -⟩ := Dev.Aug.paths_of_aug N (fun _ => r) (r + 1) (fun X hX => by
    let C : Finset E := Finset.univ.filter (fun e => Sum.inl e ∈ X)
    have hCX : C.card ≤ X.card :=
      Finset.card_le_card_of_injOn Sum.inl (fun e he => (Finset.mem_filter.mp he).2)
        (fun a _ b _ hab => Sum.inl.inj hab)
    have hnc : ¬ IsCut N C := by
      intro hc
      have : mincut N ≤ C.card := by
        unfold mincut
        apply Finset.min'_le
        refine Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨?_, hc⟩, rfl⟩
        exact Finset.mem_powerset.mpr (Finset.subset_univ _)
      omega
    unfold IsCut at hnc
    push Not at hnc
    obtain ⟨p, hp⟩ := hnc
    have hsrc : ∃ o : Option (Fin r), Sum.inr (⟨p.start, o⟩ : Coord (fun _ : U => r)) ∉ X := by
      by_contra hc
      push Not at hc
      have hinj : Function.Injective (fun o : Option (Fin r) =>
          (⟨Sum.inr ⟨p.start, o⟩, hc o⟩ : X)) := by
        intro a b hab
        have h1 := Sum.inr.inj (congrArg Subtype.val hab)
        exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
      have := Fintype.card_le_of_injective _ hinj
      simp at this
      omega
    obtain ⟨o, ho⟩ := hsrc
    refine ⟨Sum.inr ⟨p.start, o⟩ :: p.edges.map Sum.inl,
      ⟨rfl, Dev.Aug.lift_path N _ _ _ _ p.follows⟩, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with h1 | h1
    · rw [h1]; exact ho
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h1
      intro hdX
      exact hp d hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdX⟩))
  exact ⟨Q, hQ⟩

end Dev.T1

theorem chk_theorem_1 {V E U : Type} [Fintype V] [Fintype E] [Fintype U]
    (N : Network V E U) (r : ℕ) :
    (∀ (F : Type) [Field F] [Fintype F],
      Solvable (F := F) N r → r + 1 ≤ mincut N) ∧
    ∃ Q₀ : ℕ, Q₀ = fieldThreshold (E := E) (U := U) r ∧
      ∀ (F : Type) [Field F] [Fintype F], Q₀ ≤ Fintype.card F →
        ((Solvable (F := F) N r ↔ r + 1 ≤ mincut N) ∧
          (Solvable (F := F) N r ↔ HasPaths N (r + 1))) := by
  classical
  have nec : ∀ (F : Type) [Field F] [Fintype F],
      Solvable (F := F) N r → HasPaths N (r + 1) := by
    intro F _ _ ⟨z, C, φ, h⟩
    obtain ⟨Q, hQ, -⟩ := (Supplement.theorem_2 N r z).1 F ⟨C, φ, h⟩
    exact ⟨Q, hQ⟩
  refine ⟨fun F _ _ h => Dev.T1.le_mincut_of_paths N _ (nec F h), _, rfl, ?_⟩
  intro F _ _ hq
  have suff : HasPaths N (r + 1) → Solvable (F := F) N r := by
    rintro ⟨Q, hQ⟩
    let z : U → ℕ := fun i => pathCount Q i - 1
    have hc : ∀ i, pathCount Q i ≤ 1 + z i := fun i => by simp only [z]; omega
    obtain ⟨C, φ, h⟩ := ((Supplement.theorem_2 N r z).2 F hq).mpr ⟨Q, hQ, hc⟩
    exact ⟨z, C, φ, h⟩
  exact ⟨⟨fun h => Dev.T1.le_mincut_of_paths N _ (nec F h),
    fun h => suff (Dev.T1.paths_of_mincut N r h)⟩, ⟨nec F, suff⟩⟩

end NetworkSumSecure.Solvability
end

theorem solution : type_of% @NetworkSumSecure.Solvability.chk_theorem_1 := @NetworkSumSecure.Solvability.chk_theorem_1
