-- Prove2me | solution 1 for GlobalTheory.GeomBijIso.surjective_of_geomPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:54:38.753507+00:00
-- url     : https://prove2.me/submissions/47a4b6b4-5998-4fd0-b3ba-db9736e04803

import Mathlib
import Definitions.hex_ce.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegrallyClosedInFractionFieldPowerSeries
import Definitions.hex_d7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenIsoOfBijectiveGeom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.GeomBijIso
namespace GlobalTheory.GeomBijIso
theorem _root_.solution {X T : Scheme.{0}} (f : X ⟶ T)
    (hb : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ T),
      ∃! x : Spec (.of Ω) ⟶ X, x ≫ f = t) : Function.Surjective f := by
  intro t
  let t' : Spec (.of (AlgebraicClosure (T.residueField t))) ⟶ T :=
    Spec.map (CommRingCat.ofHom (algebraMap (T.residueField t)
      (AlgebraicClosure (T.residueField t)))) ≫ T.fromSpecResidueField t
  obtain ⟨x, hx, -⟩ := hb _ t'
  obtain ⟨s⟩ : Nonempty (Spec (.of (AlgebraicClosure (T.residueField t)))) := inferInstance
  refine ⟨x s, ?_⟩
  rw [← Scheme.Hom.comp_apply, hx]
  exact (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply t _)
end GlobalTheory.GeomBijIso
