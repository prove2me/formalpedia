-- Prove2me | Theorems.hex_01.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_card_ix_dfe41cf77e44
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_card_ix_dfe41cf77e44
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:23:18.337136+00:00
-- url     : https://prove2.me/theorems/01cfd76f-6b5d-511e-80b6-767e8691f857
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree card ix dfe41cf77e44: P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree card ix dfe41cf77e44
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree card ix dfe41cf77e44 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree card ix dfe41cf77e44 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialDegree.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialDegree.lean#L38-L39

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_89.hex_86.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_SupStMonoNormSqPos
import Definitions.hex_bd.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_GaussSt
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_76.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStE
import Definitions.hex_49.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialDegree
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory Module
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_card_ix_dfe41cf77e44 (D : ℕ) : Fintype.card (Ix (Fin (D + 1))) = D + 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«MonomialDegree».«card_ix» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_card_ix_dfe41cf77e44
