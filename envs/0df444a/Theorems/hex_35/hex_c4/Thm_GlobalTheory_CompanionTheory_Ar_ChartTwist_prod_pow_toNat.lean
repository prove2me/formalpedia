-- Prove2me | Theorems.hex_35.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_ChartTwist_prod_pow_toNat
-- name    : GlobalTheory.CompanionTheory.Ar.ChartTwist.prod_pow_toNat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:43:03.136864+00:00
-- url     : https://prove2.me/theorems/35c4a7e0-fe21-55bb-82e9-ebb96503c8b6
-- title:
--   Chart Twist: prod pow to Nat
-- statement:
--   The Chart Twist construction uses the prod pow to Nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValueScalingByMonomial.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValueScalingByMonomial.lean#L12-L19

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_86.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemPtsOverOfMemMcPts
import Definitions.hex_e6.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneMemChartLatNm
import Definitions.hex_6a.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValueScalingByMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChartTwist
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat.UnitChart

theorem GlobalTheory.CompanionTheory.Ar.ChartTwist.prod_pow_toNat {K : Type} [Fintype K] {F : Type} [Field F] (u : K → F) (hu : ∀ k, u k ≠ 0) (a : K → ℤ) :
    ∏ k, u k ^ (a k).toNat = (∏ k, u k ^ a k) * ∏ k, u k ^ (-a k).toNat := by sorry
