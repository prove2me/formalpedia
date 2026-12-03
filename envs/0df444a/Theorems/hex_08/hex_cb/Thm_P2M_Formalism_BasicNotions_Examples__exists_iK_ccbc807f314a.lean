-- Prove2me | Theorems.hex_08.hex_cb.Thm_P2M_Formalism_BasicNotions_Examples__exists_iK_ccbc807f314a
-- name    : P2M_Formalism_BasicNotions_Examples__exists_iK_ccbc807f314a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:46:14.437903+00:00
-- url     : https://prove2.me/theorems/08cb8bd2-e0c9-529f-9986-4dc172a9d9c9
-- title:
--   P2 M Formalism Basic Notions Examples  exists i K ccbc807f314a: P2 M Formalism Basic Notions Examples  exists i K ccbc807f314a
-- statement:
--   The P2 M Formalism Basic Notions Examples  exists i K ccbc807f314a construction uses the P2 M Formalism Basic Notions Examples  exists i K ccbc807f314a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExistsHomOfBasis.lean#L127-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExistsHomOfBasis.lean#L127-L130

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

theorem P2M_Formalism_BasicNotions_Examples__exists_iK_ccbc807f314a {L K C : Type} [Field L] [NumberField L] [Field K] [Field C] [CharZero C] [IsAlgClosed C]
    (f : L →+* K) (i0 : K →+* C) (iL : L →+* C) : ∃ iK : K →+* C, ∀ x, iK (f x) = iL x := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«exists_iK» := P2M_Formalism_BasicNotions_Examples__exists_iK_ccbc807f314a
