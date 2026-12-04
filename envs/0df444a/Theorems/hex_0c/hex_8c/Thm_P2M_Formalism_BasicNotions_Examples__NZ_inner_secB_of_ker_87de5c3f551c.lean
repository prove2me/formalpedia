-- Prove2me | Theorems.hex_0c.hex_8c.Thm_P2M_Formalism_BasicNotions_Examples__NZ_inner_secB_of_ker_87de5c3f551c
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_inner_secB_of_ker_87de5c3f551c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:34:19.642057+00:00
-- url     : https://prove2.me/theorems/0c8c52b5-fd1f-5338-bc5d-106bf0ee97df
-- title:
--   P2 M Formalism Basic Notions Examples  NZ inner sec B of ker 87de5c3f551c: P2 M Formalism Basic Notions Examples  NZ inner sec B of ker 87de5c3f551c
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ inner sec B of ker 87de5c3f551c construction uses the P2 M Formalism Basic Notions Examples  NZ inner sec B of ker 87de5c3f551c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L128-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L128-L138

import Definitions.hex_fb.hex_54.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowP
import Definitions.hex_ec.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowQ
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
variable {n : ℕ} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  (b : OrthonormalBasis (Fin n) ℂ EE) (a n1 : ℕ) (hn : n ≤ n1) (h1 : n1 ≤ a)

theorem P2M_Formalism_BasicNotions_Examples__NZ_inner_secB_of_ker_87de5c3f551c (h : n ≤ a) {u : En a} (hu : prB b a h u = 0) (y : EE) :
    inner ℂ u (secB b a y) = 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«inner_secB_of_ker» := P2M_Formalism_BasicNotions_Examples__NZ_inner_secB_of_ker_87de5c3f551c
