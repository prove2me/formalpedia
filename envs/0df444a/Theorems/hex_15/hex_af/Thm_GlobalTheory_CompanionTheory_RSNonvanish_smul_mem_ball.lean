-- Prove2me | Theorems.hex_15.hex_af.Thm_GlobalTheory_CompanionTheory_RSNonvanish_smul_mem_ball
-- name    : GlobalTheory.CompanionTheory.RSNonvanish.smul_mem_ball
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:17.989356+00:00
-- url     : https://prove2.me/theorems/15af013d-9c7f-5a5f-aa41-f92163e118a9
-- title:
--   RSNonvanish: smul mem ball
-- statement:
--   The RSNonvanish construction uses the smul mem ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalNonvanishing.lean#L154-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalNonvanishing.lean#L154-L163

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a7.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSNonvanish
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RSNonvanish.smul_mem_ball {x y : F} {n : ℤ} (hx : x ∈ valBall F 0) (hy : y ∈ valBall F n) :
    x * y ∈ valBall F n := by sorry
