-- Prove2me | solution 1 for GlobalTheory.GalChar.IsGal.anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:49:49.023805+00:00
-- url     : https://prove2.me/submissions/79123019-9a72-493f-b9f3-47ee9849c7e1

import Mathlib
import Definitions.hex_a4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalAnticyclotomicCharacterLaws
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_2a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbeddingClosedIntegral
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Definitions.hex_2a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BijectiveCmType
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratorSqEqOfSqMemZpowers
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Theorems.hex_90.hex_2a.Thm_GlobalTheory_GalChar_inQ_inj
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_71.hex_2a.Thm_GlobalTheory_AntiLAdic_antiHom_of_trivOn
import Theorems.hex_8a.hex_34.Thm_GlobalTheory_GalChar_conj_conj
import Theorems.hex_86.hex_93.Thm_GlobalTheory_Mem_HostCM_host_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits GlobalTheory.HeckeGal
open GlobalTheory GlobalTheory.GalChar
attribute [local instance 10000] isTorsionFree_field
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} {Ω : Type} [Field Ω] [Algebra H.E Ω] {cc : Ω ≃+* Ω}
  {e : Fin R.m → R.Psi → ℚ} (C : GlobalTheory.Mem.Chr.HFrame H e) {art : Ideles H.E →* Gab H.E Ω}
variable [IsAlgClosure H.E Ω]
namespace GlobalTheory.GalChar
namespace IsGal
theorem _root_.solution (hcc : IsCMConjOm H.E Ω cc) (ha : IsGlobalArtin art) {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O]
    [IsDomain O] [TopologicalSpace O] {κ : FractionRing O →+* Qbar l} {ι : Qbar l ≃+* ℂ} {χ : HChar H.E}
    {n : (H.E →+* ℂ) → ℤ} {r : G H.E Ω →* Oˣ} (h : IsGal art κ ι χ n r) (hc : Continuous (inQ κ r))
    (ht : χ.TrivOn H.F) : AntiHom cc r := by
  obtain ⟨c, hc1, hcm, hr, -⟩ := GlobalTheory.Mem.HostCM.host_cm R H
  have h1 : ∀ x : H.E, cc (algebraMap H.E Ω x) = algebraMap H.E Ω (c x) := fun x => by
    obtain ⟨j, hj⟩ := hcc.1
    apply j.injective
    rw [hj, hc1]
    exact (H.conjE_apply (j.comp (algebraMap H.E Ω)) x).symm
  have h2 := GlobalTheory.AntiLAdic.antiHom_of_trivOn H.F H.E c hcm.rank hcm.ne (fun x => by rw [hc1, hc1, conj_conj]) hr Ω cc h1 art ha l ι χ n _ hc
    h.2.2 ht
  intro g g' hg
  rw [← map_inv]
  exact inQ_inj κ (by rw [h2 g g' hg, map_inv])
end IsGal
end GlobalTheory.GalChar
