-- Prove2me | solution 1 for CompanionTheory.SWFin.finite_volume_unitary_adelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T13:17:58.350553+00:00
-- url     : https://prove2.me/submissions/ad746ac9-1a4c-4fe4-897e-97808e9691cd

import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_a1.hex_a6.Def_GroundTheory_AutomorphicForms_HermitianExistenceLocal
import Definitions.hex_1b.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Statements
import Definitions.hex_0e.hex_70.Def_CompanionTheory_AutomorphicTheory_SiegelWeilFiniteness_Bridge
import Theorems.hex_53.hex_f2.Thm_CompanionTheory_SWFin_allSome_of
import Theorems.hex_f7.hex_81.Thm_CompanionTheory_SWFin_HFin_eq
import Theorems.hex_d6.hex_4d.Thm_GroundTheory_Automorphic_locallyCompactSpace_unitaryPoints_adele
import Theorems.hex_d5.hex_14.Thm_GroundTheory_LocalField_NormalLatticeData_val_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.SWFin
open NumberField GroundTheory.Automorphic Module MeasureTheory HeckeCharacterZeroLocus.SiegelWeilU GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped TensorProduct NumberField.AdeleRing
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
namespace CompanionTheory.SWFin
theorem _root_.solution {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (hJ : IsUnit J.det)
    (h : ∀ (μ : Measure (unitaryPoints F E J 𝔸[F])) [μ.IsHaarMeasure],
      ∃ D : Set (unitaryPoints F E J 𝔸[F]), IsFundamentalDomain (unitaryDiagonal F J).range D μ ∧ μ D < ⊤)
    (S : Subgroup (GL (Fin M) (𝔸[F] ⊗[F] E))) (hS : S = unitaryPoints F E J 𝔸[F]) :
    letI : MeasurableSpace S := borel S
    AllSome (fun μ : Measure S => μ.IsHaarMeasure) fun μ =>
      AllSome (fun D : Set S => IsFundamentalDomain ((HFin 𝔸[F] (conj F E).toAlgHom J).subgroupOf S) D μ)
        fun D => μ D < ⊤ := by
  subst hS
  rw [HFin_eq]
  have := locallyCompactSpace_unitaryPoints_adele (K := F) J hJ
  have : Countable E := (Module.finBasis ℚ E).equivFun.toEquiv.countable_iff.2 inferInstance
  have : Countable (Matrix (Fin M) (Fin M) E) := inferInstanceAs (Countable (Fin M → Fin M → E))
  have : Countable (GL (Fin M) E) :=
    (Units.val_injective.countable : Countable (Matrix (Fin M) (Fin M) E)ˣ)
  have : Countable (unitaryPoints F E J F) := (unitaryPointsRationalEquiv F E J).toEquiv.countable_iff.2 inferInstance
  have : Countable (unitaryDiagonal F J).range := (MonoidHom.rangeRestrict_surjective _).countable
  exact allSome_of _ h
end CompanionTheory.SWFin
