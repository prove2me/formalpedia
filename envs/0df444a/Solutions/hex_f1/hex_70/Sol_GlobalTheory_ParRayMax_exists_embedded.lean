-- Prove2me | solution 1 for GlobalTheory.ParRayMax.exists_embedded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:29.791604+00:00
-- url     : https://prove2.me/submissions/acf34f46-9fa6-4a24-a507-7034802de3aa

import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_df.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOfFinOrderFbar
import Definitions.hex_1a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotDvdDiscrIffRamificationIdx
import Definitions.hex_46.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LeOfFiniteSplitNotSplitBauer
import Definitions.hex_39.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldSplitsInOfIsRayPrimeStatement
import Definitions.hex_ef.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSpanEqOneModOfSplitsInRayClassFieldStatement
import Definitions.hex_63.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulGaloisConjEqPrimeImagQuadraticStatement
import Definitions.hex_cc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitsCompletelyOverIntermediateOfSplitsOverRatStatement
import Definitions.hex_32.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldHostConductorIsRayClassField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_e2.Thm_GlobalTheory_Mem_RaySplit_condIdeal_ne_bot
import Theorems.hex_52.hex_c5.Thm_GlobalTheory_ParRay_nfOf
import Theorems.hex_2e.hex_ed.Thm_GlobalTheory_Pst_IsPst_finiteDimensional
import Theorems.hex_d4.hex_b8.Thm_GlobalTheory_Published_rayClassFieldSt_iff_isRayField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.ParRayMax
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.ParRayMax
theorem _root_.solution (hray : GlobalTheory.Published.RayClassFieldSt) (D : D7) (jE : D.host.E →+* Qb) :
    ∃ (M : Fld) (h : KQbar D jE ≤ M) (hf : FiniteDimensional ℚ M),
      letI := GlobalTheory.ParRay.algK D jE h
      haveI := GlobalTheory.ParRay.nfOf hf
      GlobalTheory.Mem.Fld.IsRayField D.host.K M (GlobalTheory.Mem.RaySplit.condIdeal D.host) := by
  obtain ⟨M, _, _, _, hM⟩ := GlobalTheory.Published.rayClassFieldSt_iff_isRayField.1 hray D.host.K _
    (GlobalTheory.Mem.RaySplit.condIdeal_ne_bot D.host)
  letI := algQb D jE
  let ψ : M →ₐ[D.host.K] Qb := IsAlgClosed.lift
  let M1 : Fld := (ψ : M →+* Qb).toRatAlgHom.fieldRange
  have hψ : ∀ x : D.host.K, ψ (algebraMap D.host.K M x) = jE x := fun x => ψ.commutes x
  have hK : KQbar D jE ≤ M1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨algebraMap D.host.K M ⟨x, hx⟩, hψ ⟨x, hx⟩⟩
  let e₀ : M ≃ₐ[ℚ] M1 := AlgEquiv.ofInjectiveField (ψ : M →+* Qb).toRatAlgHom
  have hf : FiniteDimensional ℚ M1 := e₀.toLinearEquiv.finiteDimensional
  refine ⟨M1, hK, hf, ?_⟩
  letI := GlobalTheory.ParRay.algK D jE hK
  haveI := GlobalTheory.ParRay.nfOf hf
  exact hM.of_algEquiv (AlgEquiv.ofRingEquiv (f := e₀.toRingEquiv) fun x => Subtype.ext (hψ x))
end GlobalTheory.ParRayMax
