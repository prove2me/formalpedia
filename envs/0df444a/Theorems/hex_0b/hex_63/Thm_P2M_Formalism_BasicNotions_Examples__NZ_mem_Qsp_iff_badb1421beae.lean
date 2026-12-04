-- Prove2me | Theorems.hex_0b.hex_63.Thm_P2M_Formalism_BasicNotions_Examples__NZ_mem_Qsp_iff_badb1421beae
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_mem_Qsp_iff_badb1421beae
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:24:34.252265+00:00
-- url     : https://prove2.me/theorems/0b63fa63-a964-51af-9ee6-bdce472f7122
-- title:
--   P2 M Formalism Basic Notions Examples  NZ mem Qsp iff badb1421beae: P2 M Formalism Basic Notions Examples  NZ mem Qsp iff badb1421beae
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ mem Qsp iff badb1421beae construction uses the P2 M Formalism Basic Notions Examples  NZ mem Qsp iff badb1421beae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowP.lean#L42-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowP.lean#L42-L53

import Definitions.hex_f2.hex_aa.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowG
import Definitions.hex_fb.hex_54.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowP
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
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
  (S : RowSide D EE)
variable {μ : D.what₂.Tup} (s : EE →ₗ[ℂ] S.Amb μ) (hs : ∀ y, S.iota μ (s y) = y)
  (hV : ∀ y, s y ∈ S.V0 μ) (hU : ∀ y, ∀ u ∈ S.Usp μ, inner ℂ u (s y) = 0)
  (hiso : ∀ y z, inner ℂ (s y) (s z) = inner ℂ y z)
include hs hV hU

theorem P2M_Formalism_BasicNotions_Examples__NZ_mem_Qsp_iff_badb1421beae (x : S.Amb μ) : x ∈ S.Qsp μ ↔ x = s (S.iota μ x) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«mem_Qsp_iff» := P2M_Formalism_BasicNotions_Examples__NZ_mem_Qsp_iff_badb1421beae
