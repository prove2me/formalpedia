-- Prove2me | Theorems.hex_47.hex_71.Thm_P2M_Formalism_BasicNotions_Examples__NZ_mem_locS_aabccf85f517
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_mem_locS_aabccf85f517
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:39.54767+00:00
-- url     : https://prove2.me/theorems/4771ec61-e93c-5612-8255-dec26980f731
-- title:
--   P2 M Formalism Basic Notions Examples  NZ mem loc S aabccf85f517: P2 M Formalism Basic Notions Examples  NZ mem loc S aabccf85f517
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ mem loc S aabccf85f517 construction uses the P2 M Formalism Basic Notions Examples  NZ mem loc S aabccf85f517 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColD.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColD.lean#L28-L28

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
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module (𝓞 K) V]

theorem P2M_Formalism_BasicNotions_Examples__NZ_mem_locS_aabccf85f517 (w : HeightOneSpectrum (𝓞 K)) (B : Submodule (𝓞 K) V) (x : V) : x ∈ locS w B ↔ InLoc w B x := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«mem_locS» := P2M_Formalism_BasicNotions_Examples__NZ_mem_locS_aabccf85f517
