-- Prove2me | Theorems.hex_10.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_coeff_mConeMap_727204c0140d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_coeff_mConeMap_727204c0140d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:22:38.869345+00:00
-- url     : https://prove2.me/theorems/10285757-8b8a-46f6-ac10-4234e2521f75
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Fibre Homog coeff m Cone Map 727204c0140d: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Fibre Homog coeff m Cone Map 727204c0140d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Fibre Homog coeff m Cone Map 727204c0140d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Fibre Homog coeff m Cone Map 727204c0140d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenFibreHomog.lean#L25-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenFibreHomog.lean#L25-L44

import Mathlib
import Definitions.hex_ed.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenFibreHomog
import Definitions.hex_16.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenFibreHomog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenFibreHomog
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_coeff_mConeMap_727204c0140d {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (b : K → ℕ) (f : MRing ι) :
    coeff (Finsupp.equivFunOnFinite.symm b) (mConeMap y f) =
      aeval y (weightedHomogeneousComponent (NumbersDVR.blockWeight ι) b f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenFibreHomog».«coeff_mConeMap» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_coeff_mConeMap_727204c0140d
