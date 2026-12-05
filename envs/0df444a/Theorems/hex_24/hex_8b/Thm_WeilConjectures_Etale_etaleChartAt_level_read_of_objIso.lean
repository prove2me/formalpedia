-- Prove2me | Theorems.hex_24.hex_8b.Thm_WeilConjectures_Etale_etaleChartAt_level_read_of_objIso
-- name    : WeilConjectures.Etale.etaleChartAt_level_read_of_objIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T13:49:19.479479+00:00
-- url     : https://prove2.me/theorems/248b9597-d907-53b8-b4d3-6d1a71244939
-- title:
--   Level reading of the étale side of a chart over a field
-- statement:
--   Let $K$ be algebraically closed, $e\in\mathbb N$, $u:\operatorname{Spec}K\to\operatorname{Spec}K$ flat with finite model $m$, $C'$ a model of $\mathbb A^e_K\to\operatorname{Spec}K$ and $c$ a model of the composite, all locally projective. At each level $\nu$, the étale chart trace equals the degree identification $2(e+0)=2(0+e)$, the general Leray corner of degrees $(0,e)$, $R^0(m)_!$ of the trace of affine $e$-space and the constant trace of $m$.
--
--   **Formalization Note.** Same assertion as `etaleChartAt_level_read`; the corner and the level read are joined through an explicit functor associator, the constant trace is written in whiskered form, and the statement is elaborated with the instance path `CommRing.toCommSemiring` used by `relativeAffineSpaceTop`, so that consecutive arrows have literally matching types.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The square (2.9.3) for an automorphism of the base field with the same model on both sides”, which follows SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 e), (2.9.2)–(2.9.3) and proof, p. 361. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_bb.hex_b4.Def_WeilConjectures_Etale_EtaleChartAtHeavy
import Definitions.hex_47.hex_a4.Def_WeilConjectures_Etale_LerayShriekLevelsHeavy
import Mathlib

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
local notation "Sp" => DerivedCategory.Plus.singleFunctor
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance 2000] CommRing.toCommSemiring
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.etaleChartAt_level_read_of_objIso (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (e : ℕ)
    (u : Spec (.of K) ⟶ Spec (.of K)) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (m : Model u) [IsFinite m.p] (hm : LocallyProjective K m.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K)))))
    (hC' : LocallyProjective K C'.p)
    {f : Spec (.of (MvPolynomial (Fin e) K)) ⟶ Spec (.of K)}
    (hf : Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K))) ≫ u = f)
    (c : Model f) (hc : LocallyProjective K c.p)
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin e) K)))]
    [IsLocallyNoetherian (Spec (.of K))]
    [LocallyOfFiniteType (c.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K K)))]
    [LocallyOfFiniteType (m.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K K)))]
    (hfac : c.j ≫ c.p = ((C'.j ≫ C'.p) ≫ m.j) ≫ m.p)
    (hdm : ∀ s : Spec (.of K), topologicalKrullDim ↥((m.j ≫ m.p).base ⁻¹' {s}) ≤ (0 : ℕ))
    (hdC : ∀ y : Spec (.of K), topologicalKrullDim ↥((C'.j ≫ C'.p).base ⁻¹' {y}) ≤ e)
    (hY : IsUnit (ℓ : Γ(Spec (.of K), ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of K), ⊤)))
    [∀ x, ((lerayShriekAb C'.j C'.p).obj
      ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))) ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    (ν : ℕ) :
    (etaleChartAt ℓ hℓ K K e u m hm C' hC' hf c hc).app ν =
      eqToHom (by rw [Nat.zero_add]; rfl :
          (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))) ⋙ RfShriek.higher c.j c.p (2 * (e + 0))).obj ν =
            (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))) ⋙ RfShriek.higher c.j c.p (2 * (0 + e))).obj ν) ≫
        (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K K))) c.j c.p m.j m.p C'.j C'.p hc hm hC'
          hfac 0 e ℓ hdm hS (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))))
          (constantLevelComplex_isLevel ℓ _)
          (fun x b => constantLevelShriek_isPrimary ℓ C'.j C'.p x b)).hom.app ν ≫
        (Functor.associator (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K)))) (RfShriek.higher C'.j C'.p (2 * e))
          (RfShriek.higher m.j m.p (2 * 0))).inv.app ν ≫
        (higher m 0).map ((relativeAffineSpaceTop ℓ hℓ K e C' hC').hom.app ν) ≫
        (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst m) :
          CurveTr.Dsh ℓ (Spec (.of K)) ⋙ higher m 0 ⟶ CurveTr.Dsh ℓ (Spec (.of K))).app ν) := by sorry
