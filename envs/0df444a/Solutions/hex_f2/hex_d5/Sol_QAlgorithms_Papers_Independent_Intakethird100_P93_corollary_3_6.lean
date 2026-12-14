-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P93.corollary_3_6
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:46:54.355901+00:00
-- url     : https://prove2.me/submissions/613f5bce-ea35-4cd7-86a3-96e0db657e38

import Definitions.hex_cf.hex_cd.Def_QAlgorithms_Papers_Independent_Intakethird100_P93

open QAlgorithms.Papers.Independent.Intakethird100.P93

universe u

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

section

variable {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
  (R : PrincipalBundle G M P) (s : C(M, P)) (hs : ∀ m, R.proj (s m) = m)

include hs in
private theorem localCoordinate (m : M) :
    ∃ U : Set M, IsOpen U ∧ m ∈ U ∧
      ∃ d : C({p : P // R.proj p ∈ U}, G), ∀ p g,
        R.right.act (s (R.proj p.val)) g = p.val ↔ g = d p := by
  obtain ⟨U, ho, hm, e, he, ha⟩ := R.local_trivial m
  let S := {p : P // R.proj p ∈ U}
  let b : S → S := fun p => ⟨s (R.proj p.val), by rw [hs]; exact p.property⟩
  have hb : Continuous b :=
    (s.continuous.comp (R.proj.continuous.comp continuous_subtype_val)).subtype_mk _
  refine ⟨U, ho, hm, ⟨fun p => (e (b p)).2⁻¹ * (e p).2,
    (e.continuous.comp hb).snd.inv.mul e.continuous.snd⟩, ?_⟩
  intro p g
  have hbase : R.proj (b p).val = R.proj p.val := hs _
  have hmem : R.proj (R.right.act (b p).val g) ∈ U := by
    rw [R.proj_act, hbase]
    exact p.property
  change R.right.act (b p).val g = p.val ↔ g = (e (b p)).2⁻¹ * (e p).2
  rw [eq_inv_mul_iff_mul_eq]
  constructor
  · intro h
    have hp : (⟨R.right.act (b p).val g, hmem⟩ : S) = p := Subtype.ext h
    exact congrArg Prod.snd ((ha (b p) g hmem).symm.trans (congrArg e hp))
  · intro h
    have hp : (⟨R.right.act (b p).val g, hmem⟩ : S) = p := by
      apply e.injective
      rw [ha]
      exact Prod.ext (Subtype.ext ((he _).trans (hbase.trans (he _).symm))) h
    exact congrArg Subtype.val hp

include hs in
private theorem sectionCoordinate :
    ∃ f : C(P, G), ∀ p g, R.right.act (s (R.proj p)) g = p ↔ g = f p := by
  have hex (p : P) : ∃! g, R.right.act (s (R.proj p)) g = p := by
    obtain ⟨U, _, hp, d, hd⟩ := localCoordinate R s hs (R.proj p)
    exact ⟨d ⟨p, hp⟩, (hd ⟨p, hp⟩ _).mpr rfl, fun g => (hd ⟨p, hp⟩ g).mp⟩
  choose f hf using fun p => (hex p).exists
  have hcont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨U, ho, hp, d, hd⟩ := localCoordinate R s hs (R.proj p)
    have hc : ContinuousOn f (R.proj ⁻¹' U) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact d.continuous.congr fun q => ((hd q _).mp (hf q.val)).symm
    exact hc.continuousAt ((ho.preimage R.proj.continuous).mem_nhds hp)
  refine ⟨⟨f, hcont⟩, fun p g => ⟨fun h => (hex p).unique h (hf p), ?_⟩⟩
  rintro rfl
  exact hf p

end

variable (C : CrossedModule G H)

theorem solution {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
    (B : Bibundle C M P) :
    IsTrivialBibundle C B ↔ HasUnitType C B ∧ IsTrivialUnitLevel C B := by
  constructor
  · rintro ⟨e, he, ha, ht⟩
    constructor
    · intro p
      symm
      apply QuotientGroup.eq.mpr
      rw [inv_one, one_mul]
      exact ⟨(e p).2, ht p⟩
    · let L := {p : P // B.psi p = 1}
      let f : L → M × C.t.ker := fun p =>
        ((e p.val).1, ⟨(e p.val).2, (ht p.val).trans p.property⟩)
      let i : M × C.t.ker → L := fun z =>
        ⟨e.symm (z.1, z.2.val), by
          rw [← ht, e.apply_symm_apply]
          exact z.2.property⟩
      have hif (p : L) : i (f p) = p := Subtype.ext (e.symm_apply_apply p.val)
      have hfi (z : M × C.t.ker) : f (i z) = z := by
        have h := e.apply_symm_apply (z.1, z.2.val)
        have h₁ := congrArg Prod.fst h
        have h₂ := congrArg Prod.snd h
        exact Prod.ext h₁ (Subtype.ext h₂)
      have hf : Continuous f := by
        have h := e.continuous.comp (continuous_subtype_val (p := fun p => B.psi p = 1))
        exact h.fst.prodMk (h.snd.subtype_mk _)
      have hi : Continuous i :=
        (e.symm.continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val)).subtype_mk _
      let E : L ≃ₜ M × C.t.ker := ⟨⟨f, i, hif, hfi⟩, hf, hi⟩
      refine ⟨E, fun p => he p.val, ?_⟩
      intro p k hp
      have h := ha p.val k.val
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      exact Prod.ext h₁ (Subtype.ext h₂)
  · rintro ⟨_, e, he, _⟩
    let s : C(M, P) := ⟨fun m => (e.symm (m, 1)).val,
      (e.symm.continuous.comp (continuous_id.prodMk continuous_const)).subtype_val⟩
    have hs (m : M) : B.bundle.proj (s m) = m := by
      change B.bundle.proj (e.symm (m, 1)).val = m
      rw [← he, e.apply_symm_apply]
    have hu (m : M) : B.psi (s m) = 1 := (e.symm (m, 1)).property
    obtain ⟨f, hf⟩ := sectionCoordinate B.bundle s hs
    have hact (p : P) : B.bundle.right.act (s (B.bundle.proj p)) (f p) = p :=
      (hf p _).mpr rfl
    let E : P ≃ₜ M × G :=
      { toFun := fun p => (B.bundle.proj p, f p)
        invFun := fun z => B.bundle.right.act (s z.1) z.2
        left_inv := hact
        right_inv := by
          rintro ⟨m, g⟩
          apply Prod.ext
          · exact (B.bundle.proj_act _ _).trans (hs m)
          · apply Eq.symm
            apply (hf (B.bundle.right.act (s m) g) g).mp
            rw [B.bundle.proj_act, hs]
        continuous_toFun := B.bundle.proj.continuous.prodMk f.continuous
        continuous_invFun := B.bundle.right.continuous_act.comp
          ((s.continuous.comp continuous_fst).prodMk continuous_snd) }
    refine ⟨E, fun _ => rfl, ?_, ?_⟩
    · intro p g
      refine Prod.ext (B.bundle.proj_act p g) ?_
      apply Eq.symm
      apply (hf (B.bundle.right.act p g) (f p * g)).mp
      rw [B.bundle.proj_act, ← B.bundle.right.act_mul, hact]
    · intro p
      have h := B.equivariant (s (B.bundle.proj p)) (f p)
      rw [hact, hu, one_mul] at h
      exact h.symm
