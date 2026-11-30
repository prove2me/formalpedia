-- Prove2me | Theorems.hex_03.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Adapted_eigComp_spec
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Adapted.eigComp_spec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:36:00.30213+00:00
-- url     : https://prove2.me/theorems/030e1193-c7c1-5e52-8d67-4321d8912feb
-- title:
--   Adapted: eig Comp spec
-- statement:
--   The Adapted construction uses the eig Comp spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AdaptedGramDetPositive.lean#L74-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AdaptedGramDetPositive.lean#L74-L82

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_c9.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramDetNeZeroOfIndep
import Definitions.hex_dd.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdaptedGramDetPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Adapted
variable {k V O : Type} [Field k] [AddCommGroup V] [Module k V] [CommRing O]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Adapted.eigComp_spec {ρ : O →+* Module.End k V} {σ : O →+* k} {x : V} (h0 : eigComp ρ σ x ≠ 0) :
    eigComp ρ σ x ∈ eigSp ρ σ ∧ x - eigComp ρ σ x ∈ ⨆ τ ∈ {τ : O →+* k | τ ≠ σ}, eigSp ρ τ := by sorry
