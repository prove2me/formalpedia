-- Prove2me | Theorems.hex_25.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_eval_rename_old_180d0f3f635c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_eval_rename_old_180d0f3f635c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:10:09.025674+00:00
-- url     : https://prove2.me/theorems/25fc67b6-3dec-5885-a794-fa0247dc7f15
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric eval rename old 180d0f3f635c: P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric eval rename old 180d0f3f635c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric eval rename old 180d0f3f635c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric eval rename old 180d0f3f635c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAddBlockIsometric.lean#L126-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAddBlockIsometric.lean#L126-L129

import Mathlib
import Definitions.hex_ad.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAddBlockIsometric
import Definitions.hex_2c.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionPointValue
import Definitions.hex_53.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocRing
import Definitions.hex_cd.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LiftOldChartMonomialMemPrimeCompl
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_ee.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAddBlockIsometric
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBounded SectionPointValue
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.AddBlockIsometric
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_eval_rename_old_180d0f3f635c {N : ℕ} (z : (Σ k, addIdx ι N k) → ℂ) (F : MRing ι) :
    eval z (map (Int.castRingHom ℂ) (rename (oldV (ι := ι) N) F)) = eval (basePart₂ z) (map (Int.castRingHom ℂ) F) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AddBlockIsometric».«eval_rename_old» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_eval_rename_old_180d0f3f635c
