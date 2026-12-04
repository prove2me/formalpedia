-- Prove2me | Theorems.hex_2b.hex_c3.Thm_P2M_Formalism_BasicNotions_Examples__NZ_inner_eE_2cee75c9ac42
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_inner_eE_2cee75c9ac42
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:26:46.032481+00:00
-- url     : https://prove2.me/theorems/2bc3cb2c-1b52-5908-9c87-35dd7f7c1976
-- title:
--   P2 M Formalism Basic Notions Examples  NZ inner e E 2cee75c9ac42: P2 M Formalism Basic Notions Examples  NZ inner e E 2cee75c9ac42
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ inner e E 2cee75c9ac42 construction uses the P2 M Formalism Basic Notions Examples  NZ inner e E 2cee75c9ac42 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColH.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColH.lean#L19-L23

import Definitions.hex_5c.hex_c4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColC
import Definitions.hex_64.hex_bb.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColH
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
variable (ι : Type) [Fintype ι] [DecidableEq ι]

theorem P2M_Formalism_BasicNotions_Examples__NZ_inner_eE_2cee75c9ac42 (φ ψ : MuN ι) : inner ℂ φ ψ = ipS ι (eE ι φ) (eE ι ψ) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«inner_eE» := P2M_Formalism_BasicNotions_Examples__NZ_inner_eE_2cee75c9ac42
