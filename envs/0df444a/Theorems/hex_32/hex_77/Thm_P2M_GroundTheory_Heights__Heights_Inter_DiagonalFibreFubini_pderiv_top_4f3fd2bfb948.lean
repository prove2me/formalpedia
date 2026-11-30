-- Prove2me | Theorems.hex_32.hex_77.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_pderiv_top_4f3fd2bfb948
-- name    : P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_pderiv_top_4f3fd2bfb948
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:40:35.907826+00:00
-- url     : https://prove2.me/theorems/3277a6d8-d5a4-5c9b-9c96-b3443047152b
-- title:
--   P2 M Ground Theory Heights  Heights Inter Diagonal Fibre Fubini pderiv top 4f3fd2bfb948: P2 M Ground Theory Heights  Heights Inter Diagonal Fibre Fubini pderiv top 4f3fd2bfb948
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Diagonal Fibre Fubini pderiv top 4f3fd2bfb948 construction uses the P2 M Ground Theory Heights  Heights Inter Diagonal Fibre Fubini pderiv top 4f3fd2bfb948 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDiagFibreFubini.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDiagFibreFubini.lean#L79-L81

import Mathlib
import Definitions.hex_b1.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StWWFibrePoly
import Definitions.hex_0a.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreMoment
import Definitions.hex_e2.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreFubini
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MeasureTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.DiagonalFibreFubini
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_pderiv_top_4f3fd2bfb948 (N : ℕ) :
    pderiv 0 (pderiv 1 (X 0 * X 1 ^ (N + 1) : MvPolynomial (Fin 2) ℝ)) = C ((N + 1 : ℕ) : ℝ) * X 1 ^ N := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«DiagonalFibreFubini».«pderiv_top» := P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_pderiv_top_4f3fd2bfb948
