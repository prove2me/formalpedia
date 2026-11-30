-- Prove2me | Theorems.hex_05.hex_d9.Thm_GlobalTheory_CompanionTheory_TraceSpec_leftMulMatrix_gen
-- name    : GlobalTheory.CompanionTheory.TraceSpec.leftMulMatrix_gen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:23:41.705927+00:00
-- url     : https://prove2.me/theorems/05d90eb6-fd94-412b-9660-1301b57838df
-- title:
--   Trace Spec: left Mul Matrix gen
-- statement:
--   The Trace Spec construction uses the left Mul Matrix gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TraceIntegralSubringExtension.lean#L106-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TraceIntegralSubringExtension.lean#L106-L122

import Mathlib
import Definitions.hex_67.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TracePowerSumModEq
import Definitions.hex_1f.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TraceIntegralSubringExtension
import Theorems.hex_a6.hex_ad.Thm_GlobalTheory_TraceAeval_powMat_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Module
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceSpec
open GlobalTheory.TraceAeval (powMat powMat_map)

theorem GlobalTheory.CompanionTheory.TraceSpec.leftMulMatrix_gen {F S : Type*} [Field F] [CommRing S] [Algebra F S]
    (pb : PowerBasis F S) :
    Algebra.leftMulMatrix pb.basis pb.gen = powMat pb.dim (minpoly F pb.gen) := by sorry
