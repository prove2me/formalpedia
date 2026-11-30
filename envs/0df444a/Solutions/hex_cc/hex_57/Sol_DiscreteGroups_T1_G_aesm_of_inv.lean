-- Prove2me | solution 1 for DiscreteGroups.T1.G.aesm_of_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:01:37.870034+00:00
-- url     : https://prove2.me/submissions/8dd5fa70-1b4f-42a0-85c9-7912b416e7b6

import Definitions.hex_73.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelL2RowsColumns
import Definitions.hex_59.hex_d5.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiInvA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.Rg.BcB.E1
open scoped ENNReal Pointwise
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
variable (X : Ctx)
namespace DiscreteGroups.T1.G
theorem _root_.solution {f : X.G → ℂ} (hinv : ∀ γ : X.Γ, ∀ y, f ((γ : X.G) * y) = f y)
    (hf : AEStronglyMeasurable f X.ν) : AEStronglyMeasurable f X.μ := by
  have hU : (⋃ γ : X.Γ, γ • X.F) =ᵐ[X.μ] (Set.univ : Set X.G) := X.fd.iUnion_smul_ae_eq
  have hμ : X.μ = X.μ.restrict (⋃ γ : X.Γ, γ • X.F) := by
    rw [Measure.restrict_congr_set hU, Measure.restrict_univ]
  rw [hμ, aestronglyMeasurable_iUnion_iff]
  intro γ
  have hmp : MeasurePreserving (fun y : X.G => (γ : X.G)⁻¹ * y) (X.μ.restrict (γ • X.F)) X.ν := by
    have h0 : MeasurePreserving (fun y : X.G => (γ : X.G)⁻¹ * y) X.μ X.μ := measurePreserving_mul_left X.μ _
    have h1 := h0.restrict_preimage_emb (MeasurableEquiv.mulLeft ((γ : X.G)⁻¹)).measurableEmbedding X.F
    have h2 : (fun y : X.G => (γ : X.G)⁻¹ * y) ⁻¹' X.F = γ • X.F := by
      ext y
      simp [Set.mem_smul_set_iff_inv_smul_mem, Subgroup.smul_def]
    rw [h2] at h1
    exact h1
  refine (hf.comp_measurePreserving hmp).congr (Filter.Eventually.of_forall fun y => ?_)
  have := hinv γ⁻¹ y
  simpa using this
end DiscreteGroups.T1.G
