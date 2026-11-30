-- Prove2me | Theorems.hex_47.hex_7d.Thm_P2M_Formalism_BasicNotions_Examples__mem_intW_iff_e93ada1b3216
-- name    : P2M_Formalism_BasicNotions_Examples__mem_intW_iff_e93ada1b3216
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:38:10.751058+00:00
-- url     : https://prove2.me/theorems/477dcc66-0073-49ea-8206-e16995e2ca74
-- title:
--   P2 M Formalism Basic Notions Examples  mem int W iff e93ada1b3216: P2 M Formalism Basic Notions Examples  mem int W iff e93ada1b3216
-- statement:
--   The P2 M Formalism Basic Notions Examples  mem int W iff e93ada1b3216 construction uses the P2 M Formalism Basic Notions Examples  mem int W iff e93ada1b3216 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExistsHomOfBasis.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExistsHomOfBasis.lean#L52-L59

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_3e.hex_6e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocG
import Definitions.hex_cd.hex_80.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsHomOfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain

theorem P2M_Formalism_BasicNotions_Examples__mem_intW_iff_e93ada1b3216 (D : D7) (w : D.what₂.places.Pl) (x : D.what₂.LL) :
    x ∈ intW D.what₂.places w ↔ (D.plEq w).valuation D.what₂.LL x ≤ 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«mem_intW_iff» := P2M_Formalism_BasicNotions_Examples__mem_intW_iff_e93ada1b3216
