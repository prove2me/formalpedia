-- Prove2me | Theorems.hex_32.hex_a8.Thm_GroundTheory_Automorphic_Reduction_exists_norm_det_infAt_bounds
-- name    : GroundTheory.Automorphic.Reduction.exists_norm_det_infAt_bounds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:06:30.317839+00:00
-- url     : https://prove2.me/theorems/32a866ad-a3e1-5506-afc1-64777c30b61a
-- title:
--   Reduction: exists norm det inf At bounds
-- statement:
--   The Reduction construction uses the exists norm det inf At bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Reduction.lean#L43-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Reduction.lean#L43-L99

import Mathlib
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_0d.hex_82.Def_GroundTheory_AutomorphicForms_ReductionLocalVolume
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open MeasureTheory
open scoped Pointwise ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.Reduction.exists_norm_det_infAt_bounds {ω : Set (AdelicGLn.AdelicGL K n)} (hω : IsCompact ω)
    (t : ℝ) (w : InfinitePlace K) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ g ∈ siegelSet n ω t,
      1 ≤ (ideleModule K (AdelicGLn.det K n g) : ℝ) →
        (ideleModule K (AdelicGLn.det K n g) : ℝ) ≤ Real.exp 1 →
          c₁ ≤ ‖(infAt w g : Matrix (Fin n) (Fin n) w.Completion).det‖ ∧
            ‖(infAt w g : Matrix (Fin n) (Fin n) w.Completion).det‖ ≤ c₂ := by sorry
