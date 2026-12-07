-- Prove2me | Theorems.hex_0a.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_full_8837f31260aa
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_full_8837f31260aa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:51:32.489083+00:00
-- url     : https://prove2.me/theorems/0ae025e5-b31c-5fd0-a249-90ec09902af2
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean full 8837f31260aa: P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean full 8837f31260aa
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean full 8837f31260aa construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean full 8837f31260aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/Assembly.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/Assembly.lean#L39-L42

import Mathlib
import Definitions.hex_f3.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassMean
import Definitions.hex_03.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassEpstein
import Definitions.hex_ab.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PZetaFactor
import Definitions.hex_07.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PDeltaEta
import Definitions.hex_22.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPhTau
import Definitions.hex_99.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPhScale
import Definitions.hex_e9.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPhConj
import Definitions.hex_06.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PKroneckerLimit
import Definitions.hex_5d.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PKroneckerSplit
import Definitions.hex_ec.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPowerIntegral
import Definitions.hex_08.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PShiftedSumIntegral
import Definitions.hex_da.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PCotangentSum
import Definitions.hex_dc.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PLogEta
import Definitions.hex_fc.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PGammaZetaLimit
import Definitions.hex_a0.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassMeanOverEmbeddings
import Definitions.hex_51.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PMeanOverEmbeddings
import Definitions.hex_79.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_WCocycleFull
import Definitions.hex_38.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdeal
import Definitions.hex_08.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWUnitOffPrime
import Definitions.hex_5d.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PDeltaRatioIntegral
import Definitions.hex_44.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PSuperlatticeRatio
import Definitions.hex_0d.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioInvariant
import Definitions.hex_a2.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioExpansion
import Definitions.hex_47.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PLevelOneQExpansion
import Definitions.hex_c6.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Assembly
import Theorems.hex_9f.hex_06.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WCocycle_full_dd8a3fe500ac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic GroundTheory.Arith.Abelian

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_full_8837f31260aa {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    (S : PrimeDiscriminant K) : ClassMean.Statement S := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«ClassMean».«full» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_full_8837f31260aa
