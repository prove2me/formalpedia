-- Prove2me | Theorems.hex_2a.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PointHeightFSAux_ptsIntegral_zero_5de13da7c664
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PointHeightFSAux_ptsIntegral_zero_5de13da7c664
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:23:34.051733+00:00
-- url     : https://prove2.me/theorems/2ad25cd5-ad9b-5b4c-990c-ebfd78d99903
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Point Height FSAux pts Integral zero 5de13da7c664: P2 M Ground Theory Heights  Heights Hilbert Samuel Point Height FSAux pts Integral zero 5de13da7c6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Point Height FSAux pts Integral zero 5de13da7c664 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Point Height FSAux pts Integral zero 5de13da7c664 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPointHeightFS.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPointHeightFS.lean#L44-L50

import Mathlib
import Definitions.hex_76.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPointHeightFS
import Definitions.hex_ca.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothHermFubiniStudyO1
import Definitions.hex_fe.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPointHeightFS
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PointHeightFSAux

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PointHeightFSAux_ptsIntegral_zero_5de13da7c664 {e : ℕ} (P : Ideal (MRing (GlobalTheory (Fin 1))))
    (φ : Fin e → (Ix (Fin 1) → ℂ) → ℝ) : ptsIntegral P φ (fun _ => 0) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PointHeightFSAux».«ptsIntegral_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PointHeightFSAux_ptsIntegral_zero_5de13da7c664
