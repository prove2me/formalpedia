-- Prove2me | Theorems.hex_12.hex_02.Thm_P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_big_50aadb052689
-- name    : P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_big_50aadb052689
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T23:19:11.164153+00:00
-- url     : https://prove2.me/theorems/120261e2-0e49-5495-83bd-7f8eac95f367
-- title:
--   P2 M Ground Theory Heights  Heights Targets Nef Count Along Multiples big 50aadb052689: P2 M Ground Theory Heights  Heights Targets Nef Count Along Multiples big 50aadb052689
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Nef Count Along Multiples big 50aadb052689 construction uses the P2 M Ground Theory Heights  Heights Targets Nef Count Along Multiples big 50aadb052689 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNefCountAlongMultiples.lean#L135-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNefCountAlongMultiples.lean#L135-L175

import Mathlib
import Definitions.hex_6c.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountAlongMultiples
import Definitions.hex_46.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsAmpleCountAlongMultiples
import Definitions.hex_31.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountDimZero
import Definitions.hex_2b.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegGeomDeg
import Definitions.hex_9b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConstantShift
import Definitions.hex_dd.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelConstShift
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
import Definitions.hex_96.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CoeffLeOfEvalLeMul
import Definitions.hex_9f.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNefCountAlongMultiples
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.NefCountAlongMultiples

theorem P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_big_50aadb052689 (hG2 : G2.Statement) (hAC : AmpleCountAlongMultiples.Statement) (hGD : GenDegGeomDeg.Statement)
    (hPk : PackingStatement)
    (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) (P0 : Ideal (MRing ι))
    (II : IntersectionSystem) (hD : 1 ≤ D) (hII : IsIntersectionSystem II)
    (har : IsArithVar (mCoordIdeal y) (D + 1)) (hb : Birational y) (hA : IsNefBigDatum P0 y D A)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ᶠ k : ℕ in atTop,
      (II K ι (mCoordIdeal y) (D + 1) (fun _ => A) - ε) *
          (((a * k : ℕ) : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) ≤
        smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLat y A.a) (a * k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«NefCountAlongMultiples».«big» := P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_big_50aadb052689
