-- Prove2me | Theorems.hex_03.hex_02.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_equiv_10ae446b46f9
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_equiv_10ae446b46f9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:26:44.076452+00:00
-- url     : https://prove2.me/theorems/0302ef37-f4b7-5fa7-850e-07e90edea946
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Monomial Map equiv 10ae446b46f9: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Monomial Map equiv 10
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Monomial Map equiv 10ae446b46f9 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Monomial Map equiv 10ae446b46f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/IsWeightedHomogeneousMonomialOf.lean#L259-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/IsWeightedHomogeneousMonomialOf.lean#L259-L260

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_da.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PSectionSmall
import Definitions.hex_dd.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_IsWeightedHomogeneousMonomialOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_equiv_10ae446b46f9 : GroundTheory.Heights₂.Heights.MonomialMap.Statement ↔ GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.MonomialMap.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«MonomialMap».«equiv» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_equiv_10ae446b46f9
