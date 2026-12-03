-- Prove2me | solution 1 for CoverDenseAlt.CoverDense.aeval_aff_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T23:04:07.91145+00:00
-- url     : https://prove2.me/submissions/53f36e99-6668-4ab0-9a03-3ca02de99b82

import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_43.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProject
import Definitions.hex_ab.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroForallComplexPointExtend
import Definitions.hex_ff.hex_e8.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsPointsOverNumberFields
import Theorems.hex_95.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_homog_coordProd
import Theorems.hex_83.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_aeval_scale_ce8ed09d11e6
import Theorems.hex_07.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mem_mCoordIdeal_of_aeval_eq_zero_09693c41a4b2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open CoverDenseAlt CoverDenseAlt.CoverDense
open GlobalTheory.CompanionTheory.Ar.LocVal (homog_mul homog_coordProd aeval_scale)
open GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace CoverDenseAlt.CoverDense
theorem _root_.solution {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {f : MRing ι} {a : K → ℕ}
    (ha : IsMultiHomog f a) (hf : f ∉ mCoordIdeal y) : aeval (aff y c) f ≠ 0 := by
  intro h0
  apply hf
  refine GlobalTheory.CompanionTheory.Ar.LocVal.mem_mCoordIdeal_of_aeval_eq_zero y ha ?_
  have e : (fun p : Σ k, ι k => y ⟨p.1, c p.1⟩ * aff y c p) = y := funext fun p => mul_div_cancel₀ _ (hc p.1)
  have h1 := aeval_scale ha (fun k => y ⟨k, c k⟩) (aff y c)
  rw [e, h0, mul_zero] at h1
  exact h1
end CoverDenseAlt.CoverDense
