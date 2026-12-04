-- Prove2me | Theorems.hex_29.hex_b8.Thm_P2M_Formalism_BasicNotions_Examples__NZ_lamDef_of_4575cbfd1932
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_lamDef_of_4575cbfd1932
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:30.448372+00:00
-- url     : https://prove2.me/theorems/29b840fe-9883-5d45-bed1-00c24de083d0
-- title:
--   P2 M Formalism Basic Notions Examples  NZ lam Def of 4575cbfd1932: P2 M Formalism Basic Notions Examples  NZ lam Def of 4575cbfd1932
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ lam Def of 4575cbfd1932 construction uses the P2 M Formalism Basic Notions Examples  NZ lam Def of 4575cbfd1932 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowD.lean#L89-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowD.lean#L89-L91

import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_f9.hex_6f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_DivXExample
import Definitions.hex_ea.hex_97.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowB
import Definitions.hex_33.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowC
import Definitions.hex_5b.hex_a4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (D : D7)

theorem P2M_Formalism_BasicNotions_Examples__NZ_lamDef_of_4575cbfd1932 (h : ∀ μ j π, ∀ x ∈ D.what₂.isot j π,
    D.what₂.thetaP μ j (D.what₂.thetaT μ j x) = ((D.what₂.lamP μ j π : ℝ) : ℂ) • x) : DV.LamDef D := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«lamDef_of» := P2M_Formalism_BasicNotions_Examples__NZ_lamDef_of_4575cbfd1932
