-- Prove2me | solution 1 for MassDataMassesW.measure_prjF_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:15:58.95558+00:00
-- url     : https://prove2.me/submissions/524295de-9527-4f22-8473-27340752d26e

import Mathlib
import Definitions.hex_d6.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_BcTensMapInclR
import Definitions.hex_4c.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoAF
import Definitions.hex_a6.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MeasurePrjFPreimage
import Theorems.hex_ab.hex_06.Thm_MassDataMassesW_continuous_splitA_u
import Theorems.hex_64.hex_3e.Thm_P2M_MassDataMassesW_isClosed_stabT__c65bdd25113f
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Set
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal Pointwise Matrix
open MassDataMassesW
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (P : Frame E n r)
variable [FiniteDimensional F E]
namespace MassDataMassesW
theorem _root_.solution (M : MeasW σ J P) (hM : M.IsTextNorm) (S : Set (Hsub (Af F) σ J P))
    (hS : MeasurableSet S) : M.μH (prjF σ J P ⁻¹' S) = M.μHinf univ * M.μHf S := by
  have hcl : IsClosed ((Hsub (Af F) σ J P : Subgroup (HA (Af F) σ J)) : Set (HA (Af F) σ J)) :=
    isClosed_stabT' σ J (Af F) (tupH P)
  have hHf : MeasurableSet ((Hsub (Af F) σ J P : Subgroup (HA (Af F) σ J)) : Set (HA (Af F) σ J)) :=
    hcl.measurableSet
  haveI : SecondCountableTopology (HA (Af F) σ J) := PI.VolStabSW.TopoAF.secondCountable_HA_of (Af F) σ J
  haveI : LocallyCompactSpace (Hsub (Af F) σ J P) := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI := hM.2.2.1
  haveI : SecondCountableTopology (Hsub (Af F) σ J P) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  haveI : SigmaCompactSpace (Hsub (Af F) σ J P) := inferInstance
  haveI : SigmaFinite M.μHf := inferInstance
  have hmeas : Measurable (splitA σ J) := (continuous_splitA_u σ J).measurable
  let T : Set (HA (Ainf F) σ J × HA (Af F) σ J) := univ ×ˢ (Subtype.val '' S)
  have hT : MeasurableSet T := MeasurableSet.univ.prod (hHf.subtype_image hS)
  have hpre : prjF σ J P ⁻¹' S = Subtype.val ⁻¹' (splitA σ J ⁻¹' T) := by
    ext g
    constructor
    · intro h
      exact ⟨trivial, prjF σ J P g, h, rfl⟩
    · rintro ⟨-, s, hs, hse⟩
      have : s = prjF σ J P g := Subtype.ext hse
      show prjF σ J P g ∈ S
      rwa [← this]
  rw [hpre, ← Measure.map_apply measurable_subtype_coe (hmeas hT), ← Measure.map_apply hmeas hT,
    hM.2.2.2.2.2.2.2.2.1, Measure.prod_prod]
  have hIm : MeasurableSet (Subtype.val '' S : Set (HA (Af F) σ J)) := hHf.subtype_image hS
  have e1 : (amb M.μHinf) univ = M.μHinf univ := by
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ]
  have e2 : (amb M.μHf) (Subtype.val '' S) = M.μHf S := by
    rw [Measure.map_apply measurable_subtype_coe hIm, Subtype.val_injective.preimage_image]
  rw [e1, e2]
end MassDataMassesW
