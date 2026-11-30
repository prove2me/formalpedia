-- Prove2me | Theorems.hex_43.hex_65.Thm_GlobalTheory_CompanionTheory_TraceSpec_coe_aeval_restrict
-- name    : GlobalTheory.CompanionTheory.TraceSpec.coe_aeval_restrict
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:20:14.623582+00:00
-- url     : https://prove2.me/theorems/4365464d-e423-4bf4-beef-455a54d6bd34
-- title:
--   Trace Spec: coe aeval restrict
-- statement:
--   The Trace Spec construction uses the coe aeval restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TraceIntegralSubringExtension.lean#L30-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TraceIntegralSubringExtension.lean#L30-L40

import Mathlib
import Definitions.hex_67.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TracePowerSumModEq
import Definitions.hex_1f.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TraceIntegralSubringExtension
import Theorems.hex_bc.hex_93.Thm_GlobalTheory_TraceAeval_coe_aeval_restrict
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
variable {C : Type*} [Field C] [IsAlgClosed C]

theorem GlobalTheory.CompanionTheory.TraceSpec.coe_aeval_restrict {V : Type*} [AddCommGroup V] [Module C V] (f : Module.End C V)
    (N : Submodule C V) (hf : ∀ x ∈ N, f x ∈ N) (p : C[X]) (x : N) :
    ((aeval (f.restrict hf) p x : N) : V) = aeval f p x := by sorry
