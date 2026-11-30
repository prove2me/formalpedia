-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.AlgOv.extend_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:25:34.458137+00:00
-- url     : https://prove2.me/submissions/5ef12795-6ed3-47ef-bb4c-3225d1da8cc5

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_b3.hex_04.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_OAlgoverAlg
import Theorems.hex_9f.hex_9d.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_exists_point

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ)
open scoped TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.AlgOv
namespace PositivityTheory.UnitarySelfGeneration.AlgOv
theorem _root_.solution {R₀ R : Type} [CommRing R₀] [CommRing R] (r : R₀ →+* R) (hr : r.FiniteType) (q : Ideal R)
    [q.IsPrime] (φ : R₀ →+* ℂ) (h : RingHom.ker φ = q.comap r) :
    ∃ χ : R →+* ℂ, (∀ a, χ (r a) = φ a) ∧ ∀ b ∈ q, χ b = 0 := by
  letI : Algebra (R₀ ⧸ RingHom.ker φ) ℂ := (RingHom.kerLift φ).toAlgebra
  letI : Algebra (R₀ ⧸ RingHom.ker φ) (R ⧸ q) := (Ideal.quotientMap q r h.le).toAlgebra
  have ft : Algebra.FiniteType (R₀ ⧸ RingHom.ker φ) (R ⧸ q) := by
    have : ((Ideal.quotientMap q r h.le).comp (Ideal.Quotient.mk _)).FiniteType := by
      rw [Ideal.quotientMap_comp_mk]
      exact (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).comp hr
    exact RingHom.FiniteType.of_comp_finiteType this
  have nt : Nontrivial (ℂ ⊗[R₀ ⧸ RingHom.ker φ] (R ⧸ q)) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain _ _ _ (RingHom.kerLift_injective φ)
      (Ideal.quotientMap_injective' h.ge)
  obtain ⟨ev⟩ := exists_point (ℂ ⊗[R₀ ⧸ RingHom.ker φ] (R ⧸ q))
  refine ⟨ev.toRingHom.comp ((Algebra.TensorProduct.includeRight).toRingHom.comp (Ideal.Quotient.mk q)),
    fun a => ?_, fun b hb => ?_⟩
  · have e : ((1 : ℂ) ⊗ₜ[R₀ ⧸ RingHom.ker φ] (Ideal.Quotient.mk q (r a))) =
        algebraMap ℂ (ℂ ⊗[R₀ ⧸ RingHom.ker φ] (R ⧸ q)) (φ a) := by
      have := (Algebra.TensorProduct.includeRight (R := R₀ ⧸ RingHom.ker φ) (A := ℂ) (B := R ⧸ q)).commutes
        (Ideal.Quotient.mk _ a)
      exact this
    exact (congrArg ev e).trans (ev.commutes _)
  · simp [Ideal.Quotient.eq_zero_iff_mem.2 hb]
end PositivityTheory.UnitarySelfGeneration.AlgOv
