-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartTopLevels_autTransport
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T04:27:43.606481+00:00
-- url     : https://prove2.me/submissions/41d3a97a-e12f-46f8-8126-09d8fbbeb348

import Mathlib
import Theorems.hex_3c.hex_b7.Thm_WeilConjectures_Etale_relativeAffineSpaceTop_baseChange_autSquare
import Theorems.hex_a1.hex_41.Thm_WeilConjectures_Etale_relativeChartTopLevels_baseChange
import Theorems.hex_6c.hex_6e.Thm_WeilConjectures_Etale_relativeChartTopLevels_baseChange_of_top

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartTopLevels_autTransport`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

private theorem s3_faithful {S : Scheme.{0}} (v : S ⟶ S) (hv : v = 𝟙 S) {F G : SmallEtaleAbelianSheaf S}
    (f g : F ⟶ G) (h : (smallEtalePullback v).map f = (smallEtalePullback v).map g) : f = g := by
  subst hv
  have hf := (smallEtalePullbackId S).hom.naturality f
  have hg := (smallEtalePullbackId S).hom.naturality g
  rw [h] at hf
  exact (cancel_epi _).mp (hf.symm.trans hg)

set_option backward.isDefEq.respectTransparency.types false in

/-- Transport of the relative chart trace along an automorphism of affine space -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    {X : Scheme.{0}} (u : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [TopologicalSpace.NoetherianSpace X]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p)
    (c : Model (u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hc : LocallyProjective K c.p)
    (e : Spec (.of (MvPolynomial (Fin d) A)) ≅ Spec (.of (MvPolynomial (Fin d) A)))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) =
      Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))))
    (hδ : traceDefect ℓ hℓ A d C hC e he = 𝟙 _)
    [IsFinite (a.p ≫ e.hom)] (ha' : LocallyProjective K (a.p ≫ e.hom)) :
    relativeChartTopLevels ℓ hℓ A d (u ≫ e.hom)
        ⟨a.P, a.j, a.p ≫ e.hom, by rw [← Category.assoc, a.fac]⟩ ha' C hC
        ⟨c.P, c.j, c.p, by rw [c.fac, Category.assoc, he]⟩ hc =
      relativeChartTopLevels ℓ hℓ A d u a ha (modelPrecomp C e he) hC c hc := by
  have hι : Spec.map (CommRingCat.ofHom (AlgHom.id K A).toRingHom) = 𝟙 (Spec (.of A)) := Spec.map_id _
  have hv : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) (AlgHom.id K A).toRingHom)) =
      𝟙 (Spec (.of (MvPolynomial (Fin d) A))) := by
    have : MvPolynomial.map (σ := Fin d) (AlgHom.id K A).toRingHom = RingHom.id _ :=
      RingHom.ext (MvPolynomial.map_id)
    rw [this]
    exact Spec.map_id _
  have h₁ : (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) =
      Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) := Category.id_comp _

  have hC₁ : modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁ = C := by
    cases C
    simp only [modelPrecomp, Iso.refl_hom, Category.id_comp]
  have key : ∀ (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
      (_ : C' = C) (hC' : LocallyProjective K C'.p),
      relativeChartTopLevels ℓ hℓ A d (u ≫ e.hom)
        ⟨a.P, a.j, a.p ≫ e.hom, by rw [← Category.assoc, a.fac]⟩ ha' C' hC'
        ⟨c.P, c.j, c.p, by rw [c.fac, Category.assoc, he]⟩ hc =
      relativeChartTopLevels ℓ hℓ A d (u ≫ e.hom)
        ⟨a.P, a.j, a.p ≫ e.hom, by rw [← Category.assoc, a.fac]⟩ ha' C hC
        ⟨c.P, c.j, c.p, by rw [c.fac, Category.assoc, he]⟩ hc := by
    rintro _ rfl _; rfl
  rw [← key _ hC₁ hC]

  have hJa : IsPullback (𝟙 X) a.j a.j (𝟙 a.P) := IsPullback.id_horiz a.j
  have hPa : IsPullback (𝟙 a.P) a.p (a.p ≫ e.hom) e.hom := IsPullback.of_horiz_isIso ⟨by simp⟩
  have hJC : IsPullback e.hom (modelPrecomp C e he).j
      (modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁).j (𝟙 C.P) :=
    @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ _ (IsIso.id _) ⟨by simp [modelPrecomp]⟩
  have hPC : IsPullback (𝟙 C.P) C.p C.p (Spec.map (CommRingCat.ofHom (AlgHom.id K A).toRingHom)) := by
    rw [hι]; exact IsPullback.id_horiz C.p
  have hJc : IsPullback (𝟙 X) c.j c.j (𝟙 c.P) := IsPullback.id_horiz c.j
  have hPc : IsPullback (𝟙 c.P) c.p c.p (Spec.map (CommRingCat.ofHom (AlgHom.id K A).toRingHom)) := by
    rw [hι]; exact IsPullback.id_horiz c.p
  have hPa' : IsPullback (𝟙 a.P) a.p a.p
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) (AlgHom.id K A).toRingHom))) := by
    rw [hv]; exact IsPullback.id_horiz a.p
  have hJC' : IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) (AlgHom.id K A).toRingHom)))
      (modelPrecomp C e he).j (modelPrecomp C e he).j (𝟙 C.P) := by
    rw [hv]; exact IsPullback.id_horiz _
  refine NatTrans.ext (funext fun ν => ?_)
  have hA := relativeChartTopLevels_baseChange_of_top ℓ hℓ d (u ≫ e.hom)
    ⟨a.P, a.j, a.p ≫ e.hom, by rw [← Category.assoc, a.fac]⟩ ha'
    (modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁) hC
    ⟨c.P, c.j, c.p, by rw [c.fac, Category.assoc, he]⟩ hc u a ha (modelPrecomp C e he) hC c hc
    hJa hPa hJC hPC hJc hPc ν
    (relativeAffineSpaceTop_baseChange_autSquare ℓ hℓ A d C hC e he h₁ hδ hJC hPC ν)
  have hB := relativeChartTopLevels_baseChange ℓ hℓ (AlgHom.id K A) d u a ha (modelPrecomp C e he) hC c hc
    u a ha (modelPrecomp C e he) hC c hc hJa hPa' hJC' hPC hJc hPc ν
  have hAB := hA.trans hB.symm
  have hκ := (cancel_mono _).mp hAB
  exact s3_faithful _ hι _ _ hκ

end WeilConjectures.Etale
end

end
