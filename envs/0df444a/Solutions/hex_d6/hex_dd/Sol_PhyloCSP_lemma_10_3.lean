-- Prove2me | solution 1 for PhyloCSP.lemma_10_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:53:58.64324+00:00
-- url     : https://prove2.me/submissions/808764c1-f271-4cff-8666-dfcd8b9dac8a

import Mathlib
import Definitions.hex_ec.hex_b1.Def_PhyloCSP_Pattern
import Definitions.hex_a8.hex_24.Def_PhyloCSP_IsConvexOrder

set_option autoImplicit false

namespace PhyloCSP.L711Aux

/-- Cherry existence on four leaves. -/
theorem cherry {X : Type} {C : X → X → X → Bool} (hT : IsTreeRel C) {x y z w : X}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (h : C x y z = true) (cover : ∀ c : X, c = x ∨ c = y ∨ c = z ∨ c = w) :
    ∃ a b : X, a ≠ b ∧ ∀ c : X, c ≠ a → c ≠ b → C c a b = true := by
  rcases hT.2.2.1 x y z w ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩ h with h1 | h1
  · rcases hT.2.2.1 x z y w ⟨hxz, hxy, hxw, Ne.symm hyz, hzw, hyw⟩
      ((hT.1 x y z ⟨hxy, hxz, hyz⟩).1 h) with h2 | h2
    · rcases (hT.2.1 w y z ⟨Ne.symm hyw, Ne.symm hzw, hyz⟩).1 with h3 | h3 | h3
      · refine ⟨y, z, hyz, fun c hcy hcz => ?_⟩
        obtain e | e | e | e := cover c <;> subst e <;>
          first | assumption | exact absurd rfl hcy | exact absurd rfl hcz
      · refine ⟨w, z, hzw.symm, fun c hcy hcz => ?_⟩
        obtain e | e | e | e := cover c <;> subst e <;>
          first | assumption | exact absurd rfl hcy | exact absurd rfl hcz
      · refine ⟨w, y, hyw.symm, fun c hcy hcz => ?_⟩
        obtain e | e | e | e := cover c <;> subst e <;>
          first | assumption | exact absurd rfl hcy | exact absurd rfl hcz
    · have h2' : C w y z = true := (hT.1 w z y ⟨hzw.symm, hyw.symm, hyz.symm⟩).1 h2
      refine ⟨y, z, hyz, fun c hcy hcz => ?_⟩
      obtain e | e | e | e := cover c <;> subst e <;>
        first | assumption | exact absurd rfl hcy | exact absurd rfl hcz
  · refine ⟨y, z, hyz, fun c hcy hcz => ?_⟩
    obtain e | e | e | e := cover c <;> subst e <;>
      first | assumption | exact absurd rfl hcy | exact absurd rfl hcz

/-- A cherry is adjacent in every convex order. -/
theorem adjacent {X : Type} {C : X → X → X → Bool} {lt : X → X → Prop}
    (hc : IsConvexOrder C lt) (irr : ∀ u, ¬ lt u u) {a b : X} (hab : a ≠ b)
    (hch : ∀ c : X, c ≠ a → c ≠ b → C c a b = true) :
    ∀ z : X, ¬ (lt a z ∧ lt z b) ∧ ¬ (lt b z ∧ lt z a) := by
  have ha : a ∈ clusterSet C a b := Or.inl rfl
  have hb : b ∈ clusterSet C a b := Or.inr (Or.inl rfl)
  have aux : ∀ z, z ∈ clusterSet C a b → z ≠ a → z ≠ b → False := by
    intro z hz hza hzb
    rcases hz with e | e | e
    · exact hza e
    · exact hzb e
    · simp [hch z hza hzb] at e
  intro z
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · exact aux z (hc a b hab a ha b hb z h1 h2) (fun e => irr a (e ▸ h1))
      (fun e => irr b (e ▸ h2))
  · exact aux z (hc a b hab b hb a ha z h1 h2) (fun e => irr a (e ▸ h2))
      (fun e => irr b (e ▸ h1))

theorem fin_cherry (T : Pattern (Fin 4)) :
    ∃ a b : Fin 4, a ≠ b ∧ ∀ c : Fin 4, c ≠ a → c ≠ b → T.1 c a b = true := by
  have cov : ∀ x y z w : Fin 4, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      ∀ c : Fin 4, c = x ∨ c = y ∨ c = z ∨ c = w := by decide
  rcases (T.2.2.1 0 1 2 (by decide)).1 with h | h | h
  · exact cherry T.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
      (cov 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact cherry T.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
      (cov 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact cherry T.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
      (cov 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem fin_A : ∀ a b : Fin 4, a ≠ b → (∀ z : Fin 4, ¬ (a < z ∧ z < b) ∧ ¬ (b < z ∧ z < a)) →
    (∀ z : Fin 4, ¬ (orderOfList [1, 3, 0, 2] a z ∧ orderOfList [1, 3, 0, 2] z b) ∧
      ¬ (orderOfList [1, 3, 0, 2] b z ∧ orderOfList [1, 3, 0, 2] z a)) → False := by
  unfold orderOfList; decide

theorem fin_B : ∀ a b : Fin 4, a ≠ b → (∀ z : Fin 4, ¬ (a < z ∧ z < b) ∧ ¬ (b < z ∧ z < a)) →
    (∀ z : Fin 4, ¬ (orderOfList [2, 0, 3, 1] a z ∧ orderOfList [2, 0, 3, 1] z b) ∧
      ¬ (orderOfList [2, 0, 3, 1] b z ∧ orderOfList [2, 0, 3, 1] z a)) → False := by
  unfold orderOfList; decide

end PhyloCSP.L711Aux

open PhyloCSP PhyloCSP.L711Aux in
theorem solution (T : Pattern (Fin 4)) (h : IsConvexOrder T.1 (· < ·)) :
    ¬ IsConvexOrder T.1 (orderOfList [1, 3, 0, 2]) ∧
      ¬ IsConvexOrder T.1 (orderOfList [2, 0, 3, 1]) := by
  obtain ⟨a, b, hab, hch⟩ := fin_cherry T
  have h1 := adjacent h (fun u => lt_irrefl u) hab hch
  refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · exact fin_A a b hab h1 (adjacent h2 (fun u => Nat.lt_irrefl _) hab hch)
  · exact fin_B a b hab h1 (adjacent h2 (fun u => Nat.lt_irrefl _) hab hch)
