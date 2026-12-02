-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.GroupDict.shortSet_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:25:55.681168+00:00
-- url     : https://prove2.me/submissions/341aac8d-c227-4c4e-bc46-4abe94c5c813

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_26.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAttainedWithBoundsStatement
import Definitions.hex_ae.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumContinuousCuspWeightMeasurableStatement
import Definitions.hex_e3.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumIntegralBound
import Theorems.hex_40.hex_1d.Thm_GroundTheory_Automorphic_HermitianForm_mem_unitaryGroup
import Theorems.hex_a5.hex_db.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_GaussianPlane_lineIndex_smul_f78a06c73a31


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open GroundTheory.Automorphic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ]
  [Module (𝓞 E) Λ] {Ψ : Type} [Fintype Ψ] {j j' n : ℕ} {F : UnivFam E Ψ j j' n g Λ}
open scoped Pointwise
namespace GlobalTheory.CompanionTheory.Ar.Cusp
namespace GroupDict
theorem _root_.solution (Δ : GroupDict F) (C : ℕ) :
    ∀ γ ∈ latticeStab Δ.h Δ.e.range, ∀ x ∈ Δ.shortSet C, γ • x ∈ Δ.shortSet C := by
  rintro γ hγ x ⟨hx, hx0, hiso, hC⟩
  have hs : γ • Δ.e.range = Δ.e.range := MulAction.mem_stabilizer_iff.1 hγ
  refine ⟨?_, fun h => hx0 ((smul_eq_zero_iff_eq γ).1 h), ?_, ?_⟩
  · have h1 : γ • x ∈ γ • Δ.e.range := AddSubgroup.smul_mem_pointwise_smul _ _ _ hx
    rwa [hs] at h1
  · rw [← hiso]
    exact HermitianForm.mem_unitaryGroup.1 γ.2 x x
  · rw [GroundTheory.Heights₂.Heights.FiniteCovolume.GaussianPlane.lineIndex_smul hs]
    exact hC
end GroupDict
end GlobalTheory.CompanionTheory.Ar.Cusp
