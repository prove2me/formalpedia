-- Prove2me | Theorems.hex_2c.hex_03.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_oneBlockLin_powForm_3c42d0baee9c
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_oneBlockLin_powForm_3c42d0baee9c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:30:31.234642+00:00
-- url     : https://prove2.me/theorems/2c03cf3b-53b5-529e-94df-79b248516b0a
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close one Block Lin pow Form 3c42d0baee9c: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close one Block Lin pow
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close one Block Lin pow Form 3c42d0baee9c construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close one Block Lin pow Form 3c42d0baee9c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsOneBlockLinMonomial.lean#L127-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsOneBlockLinMonomial.lean#L127-L130

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_a2.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_POneBlockStandard
import Definitions.hex_21.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsOneBlockLinMonomial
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
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (IsMultiHomog IsArithVar mCoordIdeal secM MRing MRingOver)
noncomputable section
variable {K : Type} [Field K] {d : ℕ} (om : Module.Basis (Fin d) ℤ (𝓞 K)) (i : ℕ)

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_oneBlockLin_powForm_3c42d0baee9c (β : Fin (i + 1) →₀ ℕ) : oneBlockLin om i (powForm om i β) = monomial β 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«oneBlockLin_powForm» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_oneBlockLin_powForm_3c42d0baee9c
