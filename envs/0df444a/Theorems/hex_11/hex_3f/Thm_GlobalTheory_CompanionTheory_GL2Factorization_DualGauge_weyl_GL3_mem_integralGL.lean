-- Prove2me | Theorems.hex_11.hex_3f.Thm_GlobalTheory_CompanionTheory_GL2Factorization_DualGauge_weyl_GL3_mem_integralGL
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.DualGauge.weyl_GL3_mem_integralGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:58.14207+00:00
-- url     : https://prove2.me/theorems/113fb9ec-83f5-5698-a1c6-034d4b72c840
-- title:
--   Dual Gauge: weyl GL3 mem integral GL
-- statement:
--   The Dual Gauge construction uses the weyl GL3 mem integral GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteGrowthDualWhittaker.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteGrowthDualWhittaker.lean#L39-L45

import Mathlib
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_75.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteGrowthDualWhittaker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.DualGauge
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2Factorization.DualGauge.weyl_GL3_mem_integralGL : (GL2LocalData.w3 : GL (Fin 3) F) ∈ integralGL F 3 := by sorry
