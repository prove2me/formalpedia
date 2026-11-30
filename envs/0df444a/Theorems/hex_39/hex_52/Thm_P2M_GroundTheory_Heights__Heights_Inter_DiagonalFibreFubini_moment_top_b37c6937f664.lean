-- Prove2me | Theorems.hex_39.hex_52.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_moment_top_b37c6937f664
-- name    : P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_moment_top_b37c6937f664
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:40:37.459829+00:00
-- url     : https://prove2.me/theorems/3952318a-2257-5121-a9c0-0d32451aade4
-- title:
--   P2 M Ground Theory Heights  Heights Inter Diagonal Fibre Fubini moment top b37c6937f664: P2 M Ground Theory Heights  Heights Inter Diagonal Fibre Fubini moment top b37c6937f664
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Diagonal Fibre Fubini moment top b37c6937f664 construction uses the P2 M Ground Theory Heights  Heights Inter Diagonal Fibre Fubini moment top b37c6937f664 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDiagFibreFubini.lean#L90-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDiagFibreFubini.lean#L90-L116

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

theorem P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_moment_top_b37c6937f664 (k : ℕ) (hk : 1 ≤ k) :
    wwFibreMoment (fun _ => 1) (X 0 * X 1 ^ (2 * k - 1)) = -pushMomentPoly k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«DiagonalFibreFubini».«moment_top» := P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_moment_top_b37c6937f664
