-- Prove2me | Theorems.hex_44.hex_69.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_ex_degree_8e42cf17429a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_ex_degree_8e42cf17429a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T02:35:00.336543+00:00
-- url     : https://prove2.me/theorems/44693e1c-4268-541d-b1c1-a5c062b0b929
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono ex degree 8e42cf17429a: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono ex degree 8e42cf17429a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono ex degree 8e42cf17429a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono ex degree 8e42cf17429a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGramMono.lean#L124-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGramMono.lean#L124-L126

import Mathlib
import Definitions.hex_9b.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsVeroneseChiParts
import Definitions.hex_a7.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_IntegralMonoInnerEqZero
import Definitions.hex_a6.hex_34.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStD
import Definitions.hex_e8.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseGramMono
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory
open GroundTheory.Heights₂.Heights.SectionsLatticeFS.L2MonomialOrthogonality
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseGramMono
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_ex_degree_8e42cf17429a {N : ℕ} (l : Fin (Finset.Nat.antidiagonalTuple (D + 1) N).card) : (ex D N l).degree = N := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseGramMono».«ex_degree» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_ex_degree_8e42cf17429a
