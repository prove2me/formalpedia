-- Prove2me | solution 1 for CoupledLayerCodes.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:29:27.871342+00:00
-- url     : https://prove2.me/submissions/30872647-d280-4ecf-a758-e5e0640417cb

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells
import Definitions.hex_3c.hex_1e.Def_CoupledLayerCodes_Balanced

open Classical

open CoupledLayerCodes

namespace P2M_cc45bfdd

open CoupledLayerCodes

lemma act_inj {G X : Type} [Group G] (act : X → G → X) (hact : IsRightAction act) (g : G) :
    Function.Injective (fun x => act x g) := by
  intro a b hab
  have h1 : act (act a g) g⁻¹ = act (act b g) g⁻¹ := by
    simp only at hab
    rw [hab]
  rwa [hact.2, hact.2, mul_inv_cancel, hact.1, hact.1] at h1

lemma free_left_cancel {G X : Type} [Group G] (act : G → X → X) (hact : IsLeftAction act)
    (hfree : IsFreeLeft act) (x : X) (g h : G) (e : act g x = act h x) : g = h := by
  have h1 : act h⁻¹ (act g x) = act h⁻¹ (act h x) := by rw [e]
  rw [hact.2, hact.2, inv_mul_cancel, hact.1] at h1
  have := hfree _ x h1
  exact (inv_mul_eq_one.mp this).symm

lemma support_actR {G Q1 : Type} [Group G] (act1 : Q1 → G → Q1) (c : G → Cliff1)
    (hact1 : IsRightAction act1) (g : G) (e : Pauli Q1) :
    (actR act1 c g e).support = e.support.image (fun q => act1 q g) := by
  unfold actR permute
  rw [Finsupp.mapDomain_support_of_injective (act_inj act1 hact1 g),
    Finsupp.support_mapRange_of_injective _ _ (c g).injective]

lemma mem_support_termE {G Q1 Q2 : Type} [Group G] (act1 : Q1 → G → Q1) (c : G → Cliff1)
    (rep2 : Q2 → Q2) (elt2 : Q2 → G) (hact1 : IsRightAction act1) (e : Pauli Q1) (q2 : Q2)
    (x : Q1 × Q2) :
    x ∈ (termE act1 c rep2 elt2 e q2).support ↔
      ∃ q ∈ e.support, (act1 q (elt2 q2), rep2 q2) = x := by
  unfold termE relabel
  rw [Finsupp.mapDomain_support_of_injective, support_actR act1 c hact1, Finset.image_image,
    Finset.mem_image]
  · rfl
  · intro a b hab
    simpa using hab

lemma exc_cancel {G Q1 I : Type} [Group G] (act1 : Q1 → G → Q1) (hact1 : IsRightAction act1)
    (E : I → Pauli Q1) (hE : IsExcFamily act1 E) (i : I) {p q : Q1} (hp : p ∈ (E i).support)
    (hq : q ∈ (E i).support) {g h : G} (he : act1 p g = act1 q h) : g = h := by
  have hpk : act1 p (g * h⁻¹) = q := by
    rw [← hact1.2, he, hact1.2, mul_inv_cancel, hact1.1]
  obtain ⟨j, hj⟩ := hE.2.2.1 i (g * h⁻¹)
  have hqj : q ∈ (E j).support := by
    rw [hj, Finset.mem_image]
    exact ⟨p, hp, hpk⟩
  by_cases hij : i = j
  · subst hij
    have := hE.2.2.2 i (g * h⁻¹) hj.symm
    exact mul_inv_eq_one.mp this
  · exact absurd hqj (Finset.disjoint_left.mp (hE.2.1 i j hij) hq)

end P2M_cc45bfdd

open P2M_cc45bfdd

theorem solution {G Q1 Q2 I I' : Type} [Group G] (act1 : Q1 → G → Q1) (act2 : G → Q2 → Q2) (c : G → Cliff1)
    (rep2 : Q2 → Q2) (elt2 : Q2 → G) (hact1 : IsRightAction act1) (hfree1 : IsFreeRight act1)
    (hact2 : IsLeftAction act2) (hfree2 : IsFreeLeft act2) (hc : IsCliffRep c)
    (hsec : IsLeftSection act2 rep2 elt2)
    (E : I → Pauli Q1) (E' : I' → Pauli Q1) (hE : IsExcFamily act1 E)
    (hE' : IsExcFamily act1 E') (F F' : Pauli Q2) (i : I) (i' : I') :
    (∀ q2 q2' : Q2,
      (q2 ∈ F.support ∧ q2' ∈ F'.support ∧
        ((termE act1 c rep2 elt2 (E i) q2).support ∩
          (termE act1 c rep2 elt2 (E' i') q2').support).Nonempty) ↔
      (q2', q2) ∈ lemma6K act1 act2 c (E i) (E' i') F F') ∧
    ∀ a b a' b' : Q2, (a, b) ≠ (a', b') →
      a ∈ F.support → b ∈ F'.support → a' ∈ F.support → b' ∈ F'.support →
      Disjoint ((termE act1 c rep2 elt2 (E i) a).support ∩
          (termE act1 c rep2 elt2 (E' i') b).support)
        ((termE act1 c rep2 elt2 (E i) a').support ∩
          (termE act1 c rep2 elt2 (E' i') b').support) := by
  constructor
  · intro q2 q2'
    constructor
    · rintro ⟨hq2, hq2', x, hx⟩
      rw [Finset.mem_inter, mem_support_termE act1 c rep2 elt2 hact1,
        mem_support_termE act1 c rep2 elt2 hact1] at hx
      obtain ⟨⟨q, hq, rfl⟩, ⟨q', hq', he⟩⟩ := hx
      simp only [Prod.mk.injEq] at he
      obtain ⟨he1, he2⟩ := he
      refine ⟨hq2', hq2, elt2 q2 * (elt2 q2')⁻¹, ?_, ?_⟩
      · calc q2 = act2 (elt2 q2) (rep2 q2) := (hsec.1 q2).symm
          _ = act2 (elt2 q2 * (elt2 q2')⁻¹) (act2 (elt2 q2') (rep2 q2')) := by
            rw [hact2.2, inv_mul_cancel_right, he2]
          _ = act2 (elt2 q2 * (elt2 q2')⁻¹) q2' := by rw [hsec.1]
      · refine ⟨q', Finset.mem_inter.mpr ⟨hq', ?_⟩⟩
        rw [support_actR act1 c hact1, Finset.mem_image]
        refine ⟨q, hq, ?_⟩
        rw [← hact1.2, ← he1, hact1.2, mul_inv_cancel, hact1.1]
    · rintro ⟨hq2', hq2, g, hg, y, hy⟩
      simp only at hq2' hq2 hg
      rw [Finset.mem_inter, support_actR act1 c hact1, Finset.mem_image] at hy
      obtain ⟨hy1, q, hq, rfl⟩ := hy
      refine ⟨hq2, hq2', (act1 q (elt2 q2), rep2 q2), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact (mem_support_termE act1 c rep2 elt2 hact1 _ _ _).mpr ⟨q, hq, rfl⟩
      · rw [mem_support_termE act1 c rep2 elt2 hact1]
        refine ⟨act1 q g, hy1, ?_⟩
        have hr : rep2 q2 = rep2 q2' := by rw [hg, hsec.2]
        have helt : elt2 q2 = g * elt2 q2' := by
          apply free_left_cancel act2 hact2 hfree2 (rep2 q2')
          rw [← hr, hsec.1, ← hact2.2, hr, hsec.1, ← hg]
        rw [hact1.2, ← helt, hr]
  · intro a b a' b' hne _ _ _ _
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_inter, mem_support_termE act1 c rep2 elt2 hact1,
      mem_support_termE act1 c rep2 elt2 hact1] at hx hx'
    obtain ⟨⟨q, hq, rfl⟩, ⟨r, hr, hr'⟩⟩ := hx
    obtain ⟨⟨p, hp, hp'⟩, ⟨s, hs, hs'⟩⟩ := hx'
    simp only [Prod.mk.injEq] at hr' hp' hs'
    apply hne
    have h1 : elt2 a' = elt2 a := exc_cancel act1 hact1 E hE i hp hq hp'.1
    have h2 : elt2 b = elt2 b' :=
      exc_cancel act1 hact1 E' hE' i' hr hs (hr'.1.trans hs'.1.symm)
    have ha : a = a' := by
      rw [← hsec.1 a, ← hsec.1 a', h1, hp'.2]
    have hb : b = b' := by
      rw [← hsec.1 b, ← hsec.1 b', h2, hr'.2, hs'.2]
    rw [ha, hb]
