-- Prove2me | Theorems.hex_13.hex_07.Thm_GlobalTheory_CompanionTheory_TraceSpec_charpoly_powMat
-- name    : GlobalTheory.CompanionTheory.TraceSpec.charpoly_powMat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:20:12.354793+00:00
-- url     : https://prove2.me/theorems/13074081-7ae8-4ca0-bec4-f95ef357aa23
-- title:
--   Trace Spec: charpoly pow Mat
-- statement:
--   The Trace Spec construction uses the charpoly pow Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TraceIntegralSubringExtension.lean#L148-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TraceIntegralSubringExtension.lean#L148-L167

import Mathlib
import Definitions.hex_67.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TracePowerSumModEq
import Definitions.hex_1f.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TraceIntegralSubringExtension
import Theorems.hex_ca.hex_16.Thm_GlobalTheory_TraceAeval_charpoly_powMat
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

theorem GlobalTheory.CompanionTheory.TraceSpec.charpoly_powMat {C : Type*} [Field C] {ψ : C[X]} (h : ψ.Monic) (n : ℕ)
    (hn : ψ.natDegree = n) : (powMat n ψ).charpoly = ψ := by sorry
