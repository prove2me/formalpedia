-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.geomSecHyp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:41:22.640161+00:00
-- url     : https://prove2.me/submissions/98c264c1-7eb1-43d8-b295-6f67c3688d2f

import Mathlib
import Definitions.hex_17.hex_c1.Def_WeilConjectures_HigherDirectImage_CurveGeomSec
import Definitions.hex_e9.hex_fd.Def_WeilConjectures_HigherDirectImage_CurveAlgHeavy
import Definitions.hex_ff.hex_53.Def_WeilConjectures_HigherDirectImage_CurveExtSecHeavy
import Theorems.hex_f7.hex_5e.Thm_WeilConjectures_HigherDirectImage_Curve_exists_normal_local_dominating

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.geomSecHyp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Res

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)

variable {D α} in

/-- The geometric section hypothesis holds for relative curves -/
theorem _root_.solution [SmoothOfRelativeDimension 1 D.f] : GeomSecHyp D α := by
  intro E p _ _ σ hσ
  obtain ⟨B, _, _, _, _, _, _, _, hloc, hcomp, ψ, hψ⟩ :=
    exists_normal_local_dominating (rhoT α).hom (rhoT_algebraic α)
  let b : Spec (.of B) ⟶ Spec (OSh s) := Spec.map (CommRingCat.ofHom (algebraMap (OSh s) B))
  let ι : Spec (.of (AlgebraicClosure (kap t))) ⟶ Spec (.of B) :=
    Spec.map (CommRingCat.ofHom (algebraMap B _))
  have hιb : ι ≫ b = ptT α := by
    rw [ptT_eq, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp]
    rfl
  have hR : IsPullback (pullback.fst (fO D s) b) (pullback.snd (fO D s) b) (fO D s) b :=
    IsPullback.of_hasPullback _ _
  let gY : X0bar D t ⟶ pullback (fO D s) b :=
    pullback.lift (gT D α) (cbar D t ≫ ι) (by rw [Category.assoc (cbar D t) ι b, hιb]; exact (isPullback_gT D α).w)
  have hY : IsPullback gY (cbar D t) (pullback.snd (fO D s) b) ι := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) hR
    rw [pullback.lift_fst, hιb]
    exact isPullback_gT D α
  obtain ⟨sB, hsB⟩ := exists_section_of_generic (pullback.snd (fO D s) b) (pullback.snd p (pullback.fst (fO D s) b))
    gY (cbar D t) hY (pullback.lift σ gY (by rw [hσ, pullback.lift_fst])) (pullback.lift_snd _ _ _)
  let ψ' : B →+* AlgebraicClosure (kap s) := ψ.comp (IsLocalRing.residue B)
  let j : Spec (.of (AlgebraicClosure (kap s))) ⟶ Spec (.of B) :=
    Spec.map (CommRingCat.ofHom ψ')
  have hjb : j ≫ b = ptS (s := s) := by
    rw [← Spec.map_comp, ptS, specBar, ← Spec.map_comp]
    congr 1
    ext x
    exact RingHom.congr_fun hψ x
  let Z : X0bar D s ⟶ pullback (fO D s) b :=
    pullback.lift (gbar D s ≫ i0 D s) (cbar D s ≫ j) (by rw [gbar_i0_fO, Category.assoc, hjb])
  refine ⟨Z ≫ sB ≫ pullback.fst _ _, ?_⟩
  rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc sB, hsB,
    Category.id_comp, pullback.lift_fst]

end WeilConjectures.HigherDirectImage.Curve
end

end
