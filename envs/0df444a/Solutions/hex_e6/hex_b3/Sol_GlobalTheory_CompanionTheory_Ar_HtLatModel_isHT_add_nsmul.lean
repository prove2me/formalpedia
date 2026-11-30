-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtLatModel.isHT_add_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:51:39.574856+00:00
-- url     : https://prove2.me/submissions/53197143-3916-4478-ba65-ff5b773079a4

import Mathlib
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_10.hex_1d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GaIsHTFormOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtLatModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.HtLatModel
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] (Γ : BT.QFGroup R T)
    {x : Spec (CommRingCat.of R) ⟶ X} (i : Γ.G.left ⟶ G.left) {L : Type} [AddCommGroup L] [Module R L]
    (M : LieModel G x L) (N : ℕ) (χ : T →* Rˣ) (w w' : Module.Dual R L) (h : Γ.IsHT i M N χ w) :
    Γ.IsHT i M N χ (w + (N : R) • w') := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨s, hs, fun e => ?_⟩
  obtain ⟨v, h1, h2, h3⟩ := h e
  refine ⟨v, h1, h2, h3.trans ?_⟩
  congr 2
  rw [Ideal.Quotient.eq]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, sub_add_cancel_left, neg_mem_iff]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
end GlobalTheory.CompanionTheory.Ar.HtLatModel
