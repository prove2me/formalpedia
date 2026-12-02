-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.GroupDict.below_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:29:14.693738+00:00
-- url     : https://prove2.me/submissions/cac3b486-db8b-4467-bbe7-b1a3fb6dde26

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_26.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAttainedWithBoundsStatement
import Definitions.hex_ae.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumContinuousCuspWeightMeasurableStatement
import Definitions.hex_e3.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumIntegralBound
import Theorems.hex_c9.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_GroupDict_sqrt_normSq
import Theorems.hex_19.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ShortVec_sqrt_normSq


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
namespace GlobalTheory.CompanionTheory.Ar.Cusp
namespace GroupDict
theorem _root_.solution (Δ : GroupDict F) (C : ℕ) (a) (t : ℝ) :
    {x ∈ Δ.shortSet C | Δ.M.len (invApply a (vecAt (Pi.basisFun E (Fin (j + j'))) x)) < t / Real.sqrt Δ.κ} ⊆
      Δ.e '' {y | y ≠ 0 ∧ Real.sqrt ((F.R (Δ.π a)).normSq y) < t} := by
  have hk : 0 < Real.sqrt Δ.κ := Real.sqrt_pos.2 Δ.κ_pos
  rintro x ⟨⟨⟨y, rfl⟩, hx0, -, -⟩, hlt⟩
  refine ⟨y, ⟨fun h => hx0 (by rw [h, map_zero]), ?_⟩, rfl⟩
  rw [Δ.sqrt_normSq]
  exact (lt_div_iff₀' hk).1 hlt
end GroupDict
end GlobalTheory.CompanionTheory.Ar.Cusp
