-- Prove2me | Theorems.hex_22.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_swapF_Lc_0b54e249f926
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_swapF_Lc_0b54e249f926
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:24:25.987168+00:00
-- url     : https://prove2.me/theorems/22d9a834-b6c5-5cb2-b955-1d77ebb435dd
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Line swap F Lc 0b54e249f926: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Line swap F Lc 0b54e249f926
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Line swap F Lc 0b54e249f926 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Line swap F Lc 0b54e249f926 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/FibreNormCharpolyFalse.lean#L174-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/FibreNormCharpolyFalse.lean#L174-L183

import Mathlib
import Definitions.hex_2b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormCharpoly
import Definitions.hex_b8.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_FibreNormCharpolyFalse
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
open ProjLine

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_swapF_Lc_0b54e249f926 (j : Fin 2) : swapF (aeval y (Lc j)) = (uF ^ 2)⁻¹ * aeval y (Lc j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjLine».«swapF_Lc» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_swapF_Lc_0b54e249f926
