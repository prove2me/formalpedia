-- Prove2me | solution 1 for CoupledLayerCodes.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:09:19.751632+00:00
-- url     : https://prove2.me/submissions/d61dcac2-c287-41bf-9195-66ec71db9a30

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells
import Definitions.hex_3c.hex_1e.Def_CoupledLayerCodes_Balanced

open Classical
open CoupledLayerCodes

private lemma act1_inj {G Q1 : Type*} [Group G] (act1 : Q1 → G → Q1)
    (hact1 : IsRightAction act1) (g : G) : Function.Injective (fun q => act1 q g) := by
  intro x y hxy
  calc x = act1 x 1 := (hact1.1 x).symm
    _ = act1 x (g * g⁻¹) := by rw [mul_inv_cancel]
    _ = act1 (act1 x g) g⁻¹ := (hact1.2 x g g⁻¹).symm
    _ = act1 (act1 y g) g⁻¹ := congrArg (fun z => act1 z g⁻¹) hxy
    _ = act1 y (g * g⁻¹) := hact1.2 y g g⁻¹
    _ = act1 y 1 := by rw [mul_inv_cancel]
    _ = y := hact1.1 y

private lemma act2_inj {G Q2 : Type*} [Group G] (act2 : G → Q2 → Q2)
    (hact2 : IsLeftAction act2) (g : G) : Function.Injective (act2 g) := by
  intro x y hxy
  calc x = act2 1 x := (hact2.1 x).symm
    _ = act2 (g⁻¹ * g) x := by rw [inv_mul_cancel]
    _ = act2 g⁻¹ (act2 g x) := (hact2.2 g⁻¹ g x).symm
    _ = act2 g⁻¹ (act2 g y) := by rw [hxy]
    _ = act2 (g⁻¹ * g) y := hact2.2 g⁻¹ g y
    _ = act2 1 y := by rw [inv_mul_cancel]
    _ = y := hact2.1 y

private lemma act2_inv_cancel {G Q2 : Type*} [Group G] (act2 : G → Q2 → Q2)
    (hact2 : IsLeftAction act2) (hfree2 : IsFreeLeft act2)
    {q : Q2} {g h : G} (heq : act2 g q = act2 h q) : g = h := by
  have h1 : act2 (h⁻¹ * g) q = q := by
    rw [← hact2.2, heq, hact2.2, inv_mul_cancel, hact2.1]
  exact (eq_of_inv_mul_eq_one (hfree2 (h⁻¹ * g) q h1)).symm

private lemma mem_support_actL_iff {G Q2 : Type*} [Group G] (act2 : G → Q2 → Q2)
    (c : G → Cliff1) (hact2 : IsLeftAction act2) (g : G) (F : Pauli Q2) (y : Q2) :
    y ∈ (actL act2 c g F).support ↔ ∃ q2 ∈ F.support, act2 g q2 = y := by
  simp only [actL, permute]
  set M := Finsupp.mapRange (c g).symm (c g).symm.map_zero F
  have hM : ∀ x, x ∈ M.support ↔ x ∈ F.support := by
    intro x
    simp only [M, Finsupp.mem_support_iff, Finsupp.mapRange_apply, ne_eq]
    exact not_congr (LinearEquiv.map_eq_zero_iff (c g).symm)
  constructor
  · intro hy
    have hy' := Finsupp.mapDomain_support hy
    rw [Finset.mem_image] at hy'
    rcases hy' with ⟨x, hx, rfl⟩
    exact ⟨x, (hM x).mp hx, rfl⟩
  · rintro ⟨q2, hq2, rfl⟩
    rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply (act2_inj act2 hact2 g)]
    exact Finsupp.mem_support_iff.mp ((hM q2).mpr hq2)

private lemma mem_support_actR_iff {G Q1 : Type*} [Group G] (act1 : Q1 → G → Q1)
    (c : G → Cliff1) (hact1 : IsRightAction act1) (g : G) (P : Pauli Q1) (y : Q1) :
    y ∈ (actR act1 c g P).support ↔ ∃ q1 ∈ P.support, act1 q1 g = y := by
  simp only [actR, permute]
  set M := Finsupp.mapRange (c g) (c g).map_zero P
  have hM : ∀ x, x ∈ M.support ↔ x ∈ P.support := by
    intro x
    simp only [M, Finsupp.mem_support_iff, Finsupp.mapRange_apply, ne_eq]
    exact not_congr (LinearEquiv.map_eq_zero_iff (c g))
  constructor
  · intro hy
    have hy' := Finsupp.mapDomain_support hy
    rw [Finset.mem_image] at hy'
    rcases hy' with ⟨x, hx, rfl⟩
    exact ⟨x, (hM x).mp hx, rfl⟩
  · rintro ⟨q1, hq1, rfl⟩
    rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply (act1_inj act1 hact1 g)]
    exact Finsupp.mem_support_iff.mp ((hM q1).mpr hq1)

private lemma mem_support_termE_iff {G Q1 Q2 : Type} [Group G]
    (act1 : Q1 → G → Q1) (c : G → Cliff1) (rep2 : Q2 → Q2) (elt2 : Q2 → G)
    (hact1 : IsRightAction act1) (P : Pauli Q1) (q2 : Q2) (y : Q1 × Q2) :
    y ∈ (termE act1 c rep2 elt2 P q2).support ↔
      ∃ q1 ∈ P.support, y = (act1 q1 (elt2 q2), rep2 q2) := by
  simp only [termE, relabel]
  have hinj : Function.Injective (fun q1 : Q1 => (q1, rep2 q2)) :=
    fun a b hab => congrArg Prod.fst hab
  constructor
  · intro hy
    have hy' := Finsupp.mapDomain_support hy
    rw [Finset.mem_image] at hy'
    rcases hy' with ⟨x, hx, rfl⟩
    rw [mem_support_actR_iff act1 c hact1] at hx
    rcases hx with ⟨q1, hq1, rfl⟩
    exact ⟨q1, hq1, rfl⟩
  · rintro ⟨q1, hq1, rfl⟩
    rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hinj]
    rw [← Finsupp.mem_support_iff, mem_support_actR_iff act1 c hact1]
    exact ⟨q1, hq1, rfl⟩

private lemma exc_image_eq_of_mem {G Q1 I : Type} [Group G] (act1 : Q1 → G → Q1)
    (hact1 : IsRightAction act1) {E : I → Pauli Q1} (hE : IsExcFamily act1 E)
    {i i' : I} {q1 : Q1} {g : G} (hq1 : q1 ∈ (E i).support)
    (hq1' : act1 q1 g ∈ (E i').support) :
    (E i').support = (E i).support.image (fun q => act1 q g) := by
  rcases hE.2.2.1 i g with ⟨j, hj⟩
  have hij : j = i' := by
    by_contra hne
    have hdisj := hE.2.1 j i' hne
    have hmem : act1 q1 g ∈ (E j).support := by
      rw [hj]
      exact Finset.mem_image_of_mem _ hq1
    exact Finset.disjoint_left.mp hdisj hmem hq1'
  rw [← hij, hj]

private lemma mem_support_layerA_exc_iff {G Q1 Q2 I : Type} [Group G]
    (act1 : Q1 → G → Q1) (act2 : G → Q2 → Q2) (c : G → Cliff1)
    (rep2 : Q2 → Q2) (elt2 : Q2 → G) (hact1 : IsRightAction act1)
    (hact2 : IsLeftAction act2) (hfree2 : IsFreeLeft act2)
    (hsec : IsLeftSection act2 rep2 elt2)
    {E : I → Pauli Q1} (hE : IsExcFamily act1 E) (F : Pauli Q2) (i : I) (y : Q1 × Q2) :
    y ∈ (layerA act1 c rep2 elt2 (E i) F).support ↔
      ∃ q2 ∈ F.support, ∃ q1 ∈ (E i).support, y = (act1 q1 (elt2 q2), rep2 q2) := by
  have hdisj : ∀ a b : Q2, a ≠ b →
      Disjoint (termE act1 c rep2 elt2 (E i) a).support
        (termE act1 c rep2 elt2 (E i) b).support := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro z hza hzb
    rw [mem_support_termE_iff act1 c rep2 elt2 hact1] at hza hzb
    rcases hza with ⟨qa, hqa, rfl⟩
    rcases hzb with ⟨qb, hqb, heq⟩
    have hfst : act1 qa (elt2 a) = act1 qb (elt2 b) := congrArg Prod.fst heq
    have hsnd : rep2 a = rep2 b := congrArg Prod.snd heq
    have hact_eq : act1 qa (elt2 a * (elt2 b)⁻¹) = qb := by
      rw [← hact1.2, hfst, hact1.2, mul_inv_cancel, hact1.1]
    have himg := exc_image_eq_of_mem act1 hact1 hE hqa (hact_eq ▸ hqb)
    have h1 : elt2 a * (elt2 b)⁻¹ = 1 := hE.2.2.2 i _ himg.symm
    have helt : elt2 a = elt2 b := eq_of_mul_inv_eq_one h1
    apply hab
    calc a = act2 (elt2 a) (rep2 a) := (hsec.1 a).symm
      _ = act2 (elt2 b) (rep2 b) := by rw [helt, hsnd]
      _ = b := hsec.1 b
  rw [layerA, Finsupp.mem_support_iff, Finsupp.finsetSum_apply]
  constructor
  · intro hy
    by_contra hno
    apply hy
    refine Finset.sum_eq_zero fun q2 hq2 => ?_
    rw [← Finsupp.notMem_support_iff]
    intro hmem
    rw [mem_support_termE_iff act1 c rep2 elt2 hact1] at hmem
    rcases hmem with ⟨q1, hq1, heq⟩
    exact hno ⟨q2, hq2, q1, hq1, heq⟩
  · rintro ⟨q2, hq2, q1, hq1, rfl⟩
    rw [Finset.sum_eq_single q2]
    · rw [← Finsupp.mem_support_iff, mem_support_termE_iff act1 c rep2 elt2 hact1]
      exact ⟨q1, hq1, rfl⟩
    · intro b _ hne
      rw [← Finsupp.notMem_support_iff]
      intro hb
      have ha : (act1 q1 (elt2 q2), rep2 q2) ∈ (termE act1 c rep2 elt2 (E i) q2).support := by
        rw [mem_support_termE_iff act1 c rep2 elt2 hact1]
        exact ⟨q1, hq1, rfl⟩
      exact Finset.disjoint_left.mp (hdisj b q2 hne) hb ha
    · intro hnq2
      exact absurd hq2 hnq2

theorem solution {G Q1 Q2 I : Type} [Group G] (act1 : Q1 → G → Q1) (act2 : G → Q2 → Q2) (c : G → Cliff1)
    (rep2 : Q2 → Q2) (elt2 : Q2 → G) (hact1 : IsRightAction act1) (hfree1 : IsFreeRight act1)
    (hact2 : IsLeftAction act2) (hfree2 : IsFreeLeft act2) (hc : IsCliffRep c)
    (hsec : IsLeftSection act2 rep2 elt2)
    (E : I → Pauli Q1) (hE : IsExcFamily act1 E) (F : Pauli Q2) (i i' : I) :
    ((layerA act1 c rep2 elt2 (E i) F).support ∩
        (layerA act1 c rep2 elt2 (E i') F).support).Nonempty ↔
      ∃! g : G, (E i').support = (E i).support.image (fun q => act1 q g) ∧
        (F.support ∩ (actL act2 c g F).support).Nonempty := by
  constructor
  · rintro ⟨y, hy⟩
    rw [Finset.mem_inter,
      mem_support_layerA_exc_iff act1 act2 c rep2 elt2 hact1 hact2 hfree2 hsec hE,
      mem_support_layerA_exc_iff act1 act2 c rep2 elt2 hact1 hact2 hfree2 hsec hE] at hy
    rcases hy with ⟨⟨q2, hq2, q1, hq1, rfl⟩, ⟨q2', hq2', q1', hq1', heq⟩⟩
    have hfst : act1 q1 (elt2 q2) = act1 q1' (elt2 q2') := congrArg Prod.fst heq
    have hsnd : rep2 q2 = rep2 q2' := congrArg Prod.snd heq
    let g := elt2 q2 * (elt2 q2')⁻¹
    have hact_q1 : act1 q1 g = q1' := by
      rw [← hact1.2, hfst, hact1.2, mul_inv_cancel, hact1.1]
    have himg : (E i').support = (E i).support.image (fun q => act1 q g) :=
      exc_image_eq_of_mem act1 hact1 hE hq1 (hact_q1 ▸ hq1')
    refine ⟨g, ⟨himg, ?_⟩, ?_⟩
    · refine ⟨q2, Finset.mem_inter_of_mem hq2 ?_⟩
      rw [mem_support_actL_iff act2 c hact2]
      refine ⟨q2', hq2', ?_⟩
      calc act2 g q2' = act2 (elt2 q2 * (elt2 q2')⁻¹) (act2 (elt2 q2') (rep2 q2')) := by
              rw [hsec.1 q2']
        _ = act2 (elt2 q2 * (elt2 q2')⁻¹ * elt2 q2') (rep2 q2') := hact2.2 _ _ _
        _ = act2 (elt2 q2) (rep2 q2') := by rw [inv_mul_cancel_right]
        _ = act2 (elt2 q2) (rep2 q2) := by rw [hsnd]
        _ = q2 := hsec.1 q2
    · intro g' ⟨himg', _⟩
      have heq_img : (E i).support.image (fun q => act1 q (g' * g⁻¹)) = (E i).support := by
        ext q
        constructor
        · intro hq
          rw [Finset.mem_image] at hq
          rcases hq with ⟨x, hx, rfl⟩
          have h1 : act1 x g' ∈ (E i').support := by
            rw [himg']
            exact Finset.mem_image_of_mem _ hx
          rw [himg, Finset.mem_image] at h1
          rcases h1 with ⟨y, hy, hy_eq⟩
          have h2 : act1 x (g' * g⁻¹) = y := by
            rw [← hact1.2, ← hy_eq, hact1.2, mul_inv_cancel, hact1.1]
          rw [h2]
          exact hy
        · intro hq
          have h1 : act1 q g ∈ (E i').support := by
            rw [himg]
            exact Finset.mem_image_of_mem _ hq
          rw [himg', Finset.mem_image] at h1
          rcases h1 with ⟨x, hx, hx_eq⟩
          refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
          rw [← hact1.2, hx_eq, hact1.2, mul_inv_cancel, hact1.1]
      exact eq_of_mul_inv_eq_one (hE.2.2.2 i (g' * g⁻¹) heq_img)
  · rintro ⟨g, ⟨himg, ⟨q2, hq2⟩⟩, _⟩
    rw [Finset.mem_inter, mem_support_actL_iff act2 c hact2] at hq2
    rcases hq2 with ⟨hq2, ⟨q2', hq2', hact_eq⟩⟩
    have hrep : rep2 q2 = rep2 q2' := by
      rw [← hact_eq, hsec.2 g q2']
    have helt : elt2 q2 = g * elt2 q2' := by
      apply act2_inv_cancel act2 hact2 hfree2 (q := rep2 q2)
      calc act2 (elt2 q2) (rep2 q2) = q2 := hsec.1 q2
        _ = act2 g q2' := hact_eq.symm
        _ = act2 g (act2 (elt2 q2') (rep2 q2')) := by rw [hsec.1 q2']
        _ = act2 (g * elt2 q2') (rep2 q2') := hact2.2 _ _ _
        _ = act2 (g * elt2 q2') (rep2 q2) := by rw [hrep]
    rcases hE.1 i with ⟨q1, hq1⟩
    have hq1' : act1 q1 g ∈ (E i').support := by
      rw [himg]
      exact Finset.mem_image_of_mem _ hq1
    have hfst : act1 q1 (elt2 q2) = act1 (act1 q1 g) (elt2 q2') := by
      rw [helt, hact1.2]
    refine ⟨(act1 q1 (elt2 q2), rep2 q2), Finset.mem_inter_of_mem ?_ ?_⟩
    · rw [mem_support_layerA_exc_iff act1 act2 c rep2 elt2 hact1 hact2 hfree2 hsec hE]
      exact ⟨q2, hq2, q1, hq1, rfl⟩
    · rw [mem_support_layerA_exc_iff act1 act2 c rep2 elt2 hact1 hact2 hfree2 hsec hE]
      exact ⟨q2', hq2', act1 q1 g, hq1', Prod.ext hfst hrep⟩
