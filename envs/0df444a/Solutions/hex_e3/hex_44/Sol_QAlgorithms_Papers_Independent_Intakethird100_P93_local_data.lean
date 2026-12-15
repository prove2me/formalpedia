-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P93.local_data
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:48:50.571086+00:00
-- url     : https://prove2.me/submissions/11436a63-92b3-41d6-b11d-97f44ee54f75

import Definitions.hex_cf.hex_cd.Def_QAlgorithms_Papers_Independent_Intakethird100_P93

open QAlgorithms.Papers.Independent.Intakethird100.P93

universe u

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (C : CrossedModule G H)

theorem solution {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
    (B : Bibundle C M P) : Nonempty (LocalCocycleData C B) := by
  have h := B.bundle.local_trivial
  choose U hU hmU e he1 he2 using h
  -- freeness
  have free : ∀ (p : P) (a b : G), B.bundle.right.act p a = B.bundle.right.act p b → a = b := by
    intro p a b hab
    have hp : B.bundle.proj p ∈ U (B.bundle.proj p) := hmU _
    have hpa : B.bundle.proj (B.bundle.right.act p a) ∈ U (B.bundle.proj p) := by
      rw [B.bundle.proj_act]; exact hp
    have hpb : B.bundle.proj (B.bundle.right.act p b) ∈ U (B.bundle.proj p) := by
      rw [B.bundle.proj_act]; exact hp
    have h1 := he2 (B.bundle.proj p) ⟨p, hp⟩ a hpa
    have h2 := he2 (B.bundle.proj p) ⟨p, hp⟩ b hpb
    have h3 : e (B.bundle.proj p) ⟨B.bundle.right.act p a, hpa⟩ =
        e (B.bundle.proj p) ⟨B.bundle.right.act p b, hpb⟩ := by
      congr 2
    rw [h1, h2] at h3
    exact mul_left_cancel (Prod.ext_iff.mp h3).2
  -- sections
  let s : ∀ i : M, C(U i, P) := fun i =>
    ⟨fun x => ((e i).symm (x, 1)).val, by fun_prop⟩
  have hs : ∀ (i : M) (x : U i), e i ⟨s i x, by
      show B.bundle.proj ((e i).symm (x, 1)).val ∈ U i
      exact ((e i).symm (x, 1)).property⟩ = (x, 1) := by
    intro i x
    exact (e i).apply_symm_apply (x, 1)
  have hsp : ∀ (i : M) (x : U i), B.bundle.proj (s i x) = x.val := by
    intro i x
    have := he1 i ((e i).symm (x, 1))
    rw [(e i).apply_symm_apply] at this
    exact this.symm
  -- transition
  have hT : ∀ (i j : M) (m : {m : M // m ∈ U i ∧ m ∈ U j}),
      B.bundle.proj (s i ⟨m.val, m.property.1⟩) ∈ U j := by
    intro i j m
    rw [hsp]; exact m.property.2
  let T : ∀ i j : M, C({m : M // m ∈ U i ∧ m ∈ U j}, G) := fun i j =>
    ⟨fun m => ((e j ⟨s i ⟨m.val, m.property.1⟩, hT i j m⟩).2)⁻¹, by
      have c1 : Continuous (fun m : {m : M // m ∈ U i ∧ m ∈ U j} =>
          (⟨s i ⟨m.val, m.property.1⟩, hT i j m⟩ : {p : P // B.bundle.proj p ∈ U j})) := by
        apply Continuous.subtype_mk
        exact (s i).continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
      exact ((e j).continuous.comp c1).snd.inv⟩
  have hsec : ∀ i j (m : M) (hi : m ∈ U i) (hj : m ∈ U j),
      s j ⟨m, hj⟩ = B.bundle.right.act (s i ⟨m, hi⟩) (T i j ⟨m, hi, hj⟩) := by
    intro i j m hi hj
    have hp : B.bundle.proj (s i ⟨m, hi⟩) ∈ U j := by rw [hsp]; exact hj
    have hp2 : B.bundle.proj (B.bundle.right.act (s i ⟨m, hi⟩) (T i j ⟨m, hi, hj⟩)) ∈ U j := by
      rw [B.bundle.proj_act]; exact hp
    have := he2 j ⟨s i ⟨m, hi⟩, hp⟩ (T i j ⟨m, hi, hj⟩) hp2
    have hT' : T i j ⟨m, hi, hj⟩ = ((e j ⟨s i ⟨m, hi⟩, hp⟩).2)⁻¹ := rfl
    have h4 : e j ⟨B.bundle.right.act (s i ⟨m, hi⟩) (T i j ⟨m, hi, hj⟩), hp2⟩ = (⟨m, hj⟩, 1) := by
      rw [this]
      ext
      · show ((e j ⟨s i ⟨m, hi⟩, hp⟩).1).val = m
        rw [he1 j ⟨s i ⟨m, hi⟩, hp⟩]; exact hsp i ⟨m, hi⟩
      · simp [hT']
    have h5 := hs j ⟨m, hj⟩
    have h6 : (⟨B.bundle.right.act (s i ⟨m, hi⟩) (T i j ⟨m, hi, hj⟩), hp2⟩ : {p : P // B.bundle.proj p ∈ U j}) = ⟨s j ⟨m, hj⟩, _⟩ :=
      (e j).injective (h4.trans h5.symm)
    exact (congrArg Subtype.val h6).symm
  refine ⟨{
    index := M
    opens := U
    isOpen := hU
    covers := fun m => ⟨m, hmU m⟩
    sectionMap := s
    section_proj := hsp
    transition := T
    localStructure := fun i => B.psi.comp (s i)
    section_transition := hsec
    localStructure_eq := fun i x => rfl
    cocycle := ?_
    structure_cocycle := ?_ }⟩
  · intro i j k m hi hj hk
    apply free (s i ⟨m, hi⟩)
    rw [← B.bundle.right.act_mul, ← hsec i j m hi hj, ← hsec j k m hj hk, hsec i k m hi hk]
  · intro i j m hi hj
    show B.psi (s j ⟨m, hj⟩) = B.psi (s i ⟨m, hi⟩) * C.t _
    rw [hsec i j m hi hj, B.equivariant]
