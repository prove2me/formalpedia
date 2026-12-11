-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P93.proposition_2_6
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T23:15:11.301866+00:00
-- url     : https://prove2.me/submissions/f0c63d1d-3e36-47ba-94c7-2ce4cdcf5c8d

import Definitions.hex_cf.hex_cd.Def_QAlgorithms_Papers_Independent_Intakethird100_P93

universe u

namespace QAlgorithms.Papers.Independent.Intakethird100.P93


variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (C : CrossedModule G H)

theorem proposition_2_6 {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (B : Bispace C X) (D : Bispace C Y) :
    Nonempty (BispaceIso C B D) ↔ bispaceType C B = bispaceType C D := by
  have hconst : ∀ {Z : Type u} [TopologicalSpace Z] (E : Bispace C Z) (x y : Z),
      typeProjection C (E.psi y) = typeProjection C (E.psi x) := by
    intro Z _ E x y
    obtain ⟨e, he⟩ := E.torsor.2 x
    have hy : y = E.right.act x (e.symm y) := by
      rw [← he]; exact (Homeomorph.apply_symm_apply e y).symm
    unfold typeProjection
    rw [hy, E.equivariant]
    exact QuotientGroup.eq.2 ⟨(e.symm y)⁻¹, by rw [map_inv]; group⟩
  constructor
  · rintro ⟨f⟩
    have hx : X := Classical.choice B.torsor.1
    unfold bispaceType
    have hB : typeProjection C (B.psi (Classical.choice B.torsor.1))
        = typeProjection C (B.psi hx) := hconst B hx _
    have hD : typeProjection C (D.psi (Classical.choice D.torsor.1))
        = typeProjection C (D.psi (f.homeomorph hx)) := hconst D _ _
    rw [hB, ← f.psi_eq hx, hD]
  · intro htype
    set x0 : X := Classical.choice B.torsor.1 with hx0
    set y0 : Y := Classical.choice D.torsor.1 with hy0
    obtain ⟨eB, heB⟩ := B.torsor.2 x0
    obtain ⟨eD, heD⟩ := D.torsor.2 y0
    -- htype : proj (B.psi x0) = proj (D.psi y0)
    have hmem : (B.psi x0)⁻¹ * D.psi y0 ∈ C.t.range := by
      have h := htype
      unfold bispaceType typeProjection at h
      -- h : mk (B.psi x0) = mk (D.psi y0)
      exact QuotientGroup.eq.1 h
    obtain ⟨g0, hg0⟩ := hmem
    -- hg0 : C.t g0 = (B.psi x0)⁻¹ * D.psi y0  (range membership: ∃ g, t g = ...)
    -- shift y0 by g0⁻¹ : psi of that point = B.psi x0
    set y1 : Y := D.right.act y0 g0⁻¹ with hy1
    have hpsi_y1 : D.psi y1 = B.psi x0 := by
      rw [hy1, D.equivariant]
      have ht : C.t g0⁻¹ = (C.t g0)⁻¹ := map_inv _ _
      rw [ht, hg0]
      group
    -- homeomorphism X -> Y : x0 • g ↦ y1 • g
    have hcont_alpha : ∀ (h : H), Continuous (⇑(C.alpha h)) := by
      intro h
      have := C.continuous_alpha.comp ((continuous_const (y := h)).prodMk continuous_id)
      exact this
    -- torsor homeo at y1
    obtain ⟨eD1, heD1⟩ := D.torsor.2 y1
    -- mulRight homeomorphisms on G
    let mB : G ≃ₜ G := Homeomorph.mulRight 1
    -- define f := eD1 ∘ eB.symm
    refine ⟨{ homeomorph := eB.symm.trans eD1
              right_eq := ?_
              psi_eq := ?_ }⟩
    · intro x g
      -- eB.symm x =: u, x = x0 • u
      have hx_eq : x = B.right.act x0 (eB.symm x) := by
        rw [← heB]; exact (Homeomorph.apply_symm_apply eB x).symm
      have h1 : eB.symm (B.right.act x g) = eB.symm x * g := by
        have harg : B.right.act x g = B.right.act x0 (eB.symm x * g) := by
          conv_lhs => rw [hx_eq]
          rw [B.right.act_mul]
        have := congrArg eB.symm harg
        rw [← heB] at this
        simpa using this
      calc eD1 (eB.symm (B.right.act x g))
          = eD1 (eB.symm x * g) := by rw [h1]
        _ = D.right.act y1 (eB.symm x * g) := heD1 _
        _ = D.right.act (eD1 (eB.symm x)) g := by rw [← D.right.act_mul, heD1]
    · intro x
      have hx_eq : x = B.right.act x0 (eB.symm x) := by
        rw [← heB]; exact (Homeomorph.apply_symm_apply eB x).symm
      have hpts : eD1 (eB.symm x) = D.right.act y1 (eB.symm x) := heD1 _
      show D.psi (eD1 (eB.symm x)) = B.psi x
      rw [hpts, D.equivariant, hpsi_y1]
      conv_rhs => rw [hx_eq]
      rw [B.equivariant]

theorem solution {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (B : Bispace C X) (D : Bispace C Y) :
    Nonempty (BispaceIso C B D) ↔ bispaceType C B = bispaceType C D :=
  proposition_2_6 C B D

end QAlgorithms.Papers.Independent.Intakethird100.P93


theorem solution {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (C : QAlgorithms.Papers.Independent.Intakethird100.P93.CrossedModule G H) {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (B : QAlgorithms.Papers.Independent.Intakethird100.P93.Bispace C X) (D : QAlgorithms.Papers.Independent.Intakethird100.P93.Bispace C Y) :
    Nonempty (QAlgorithms.Papers.Independent.Intakethird100.P93.BispaceIso C B D) ↔ QAlgorithms.Papers.Independent.Intakethird100.P93.bispaceType C B = QAlgorithms.Papers.Independent.Intakethird100.P93.bispaceType C D :=
  QAlgorithms.Papers.Independent.Intakethird100.P93.proposition_2_6 C B D
