-- Prove2me | solution 1 for GlobalTheory.GeomBijIso.exists_point_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:04:46.94355+00:00
-- url     : https://prove2.me/submissions/b0d5198c-ab9a-4c34-ad56-a54f8d6f4281

import Mathlib
import Definitions.hex_ce.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegrallyClosedInFractionFieldPowerSeries
import Definitions.hex_d7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenIsoOfBijectiveGeom
import Theorems.hex_0c.hex_f2.Thm_GlobalTheory_GeomBijIso_charZero_residueField
import Theorems.hex_88.hex_d6.Thm_GlobalTheory_OnePoint_exists_point_of_injective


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
theorem _root_.solution {K : Type} [Field K] [CharZero K] {X T : Scheme.{0}} (f : X ⟶ T)
    (q : T ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (hinj : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω],
      Function.Injective fun a : Spec (.of Ω) ⟶ X ↦ a ≫ f)
    (t : T) (x : X) (hx : f x = t) :
    ∃ x₀ : Spec (T.residueField t) ⟶ X, x₀ ≫ f = T.fromSpecResidueField t ∧ x ∈ Set.range x₀ := by
  subst hx
  have := charZero_residueField q (f x)
  letI : Algebra (T.residueField (f x)) (X.residueField x) := (f.residueFieldMap x).hom.toAlgebra
  obtain ⟨x₀, h₁, h₂, -⟩ := GlobalTheory.OnePoint.exists_point_of_injective (K := T.residueField (f x)) f hinj
    (X.residueField x) (X.fromSpecResidueField x) (T.fromSpecResidueField (f x))
    (by rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]; rfl)
  refine ⟨x₀, h₂, ?_⟩
  obtain ⟨s⟩ : Nonempty (Spec (X.residueField x)) := inferInstance
  refine ⟨Spec.map (CommRingCat.ofHom (algebraMap (T.residueField (f x)) (X.residueField x))) s, ?_⟩
  rw [← Scheme.Hom.comp_apply, h₁, Scheme.fromSpecResidueField_apply]
end GlobalTheory.GeomBijIso
