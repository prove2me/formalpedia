-- Prove2me | Theorems.hex_1f.hex_31.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_exists_nat_mul_isIntegral_fin_0c6fc3184b5f
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_exists_nat_mul_isIntegral_fin_0c6fc3184b5f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:17:36.446112+00:00
-- url     : https://prove2.me/theorems/1f31e5f7-0b8d-5756-a2a3-4b2ff7e543c4
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close One Block Points exists nat mul is Integral fin 0c6fc3184b5f: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Heck
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close One Block Points exists nat mul is Integral fin 0c6fc3184b5f construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close One Block Points exists nat mul is Integral fin 0c6fc3184b5f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsNatMulIsIntegralFin.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsNatMulIsIntegralFin.lean#L27-L35

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_8b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsNatMulIsIntegralFin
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
open MvPolynomial NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo (mConeMap mCoordIdeal mcPts)
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
variable {K : Type} [Field K] [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_exists_nat_mul_isIntegral_fin_0c6fc3184b5f {ι : Type*} [Fintype ι] (x : ι → K) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, IsIntegral ℤ ((m : K) * x i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«OneBlockPoints».«exists_nat_mul_isIntegral_fin» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_exists_nat_mul_isIntegral_fin_0c6fc3184b5f
