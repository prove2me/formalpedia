-- Prove2me | Theorems.hex_24.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_mem_mcPts_of_conePts_3543f3dc827f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_mem_mcPts_of_conePts_3543f3dc827f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:18:08.537722+00:00
-- url     : https://prove2.me/theorems/24e4aabe-438a-546e-843d-a009217c23d6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge mem mc Pts of cone Pts 3543f3dc827f: P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge mem mc Pts of cone
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge mem mc Pts of cone Pts 3543f3dc827f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge mem mc Pts of cone Pts 3543f3dc827f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComponentResFibreSumSheet.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComponentResFibreSumSheet.lean#L26-L30

import Mathlib
import Definitions.hex_f2.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComponentResFibreSum
import Definitions.hex_22.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeSheet
import Definitions.hex_9e.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_FourierIntegralBound
import Definitions.hex_ea.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComponentResFibreSumSheet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.ComponentResBridge
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M Topology Filter
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (Res logH)
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {W : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {e : ℕ}
  (R : Res ι W e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
set_option linter.unusedSectionVars false

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_mem_mcPts_of_conePts_3543f3dc827f {P : Ideal (MRing ι)}
    (hW : W ∈ (P.map (MvPolynomial.map (Int.castRingHom ℂ))).minimalPrimes) {z : (Σ k, ι k) → ℂ}
    (hz : z ∈ ReciprocityTheory.AnForm.R.conePts W) : z ∈ mcPts P ∧ z ∈ zeroLocus ℂ W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ComponentResBridge».«mem_mcPts_of_conePts» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_mem_mcPts_of_conePts_3543f3dc827f
