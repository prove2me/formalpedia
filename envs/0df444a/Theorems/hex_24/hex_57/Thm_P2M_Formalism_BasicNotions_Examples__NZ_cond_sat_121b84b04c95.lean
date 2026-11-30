-- Prove2me | Theorems.hex_24.hex_57.Thm_P2M_Formalism_BasicNotions_Examples__NZ_cond_sat_121b84b04c95
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_cond_sat_121b84b04c95
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:29.334941+00:00
-- url     : https://prove2.me/theorems/2457c8cb-4223-5823-8702-3bff4451b66b
-- title:
--   P2 M Formalism Basic Notions Examples  NZ cond sat 121b84b04c95: P2 M Formalism Basic Notions Examples  NZ cond sat 121b84b04c95
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ cond sat 121b84b04c95 construction uses the P2 M Formalism Basic Notions Examples  NZ cond sat 121b84b04c95 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColD.lean#L128-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColD.lean#L128-L142

import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_5b.hex_50.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColB
import Definitions.hex_85.hex_cb.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColD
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
open NumberField IsDedekindDomain Formalism.MainNotions.G Classical
variable {D : D7} (c : LatCmp D)
variable {c} (N : NuData c)

theorem P2M_Formalism_BasicNotions_Examples__NZ_cond_sat_121b84b04c95 (u : D.what₂.Word) (w : D.what₂.places.Pl) (s : 𝓞 D.what₂.LL) (hs : s ∉ (D.plEq w).asIdeal)
    (x : (D.div.Nu u).V) (h : s • x ∈ cond N u w) : x ∈ cond N u w := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«cond_sat» := P2M_Formalism_BasicNotions_Examples__NZ_cond_sat_121b84b04c95
