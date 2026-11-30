-- Prove2me | Theorems.hex_2c.hex_be.Thm_P2M_Formalism_BasicNotions_Examples__PlOver_wt_sum_263e880b2fd8
-- name    : P2M_Formalism_BasicNotions_Examples__PlOver_wt_sum_263e880b2fd8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:53:10.59621+00:00
-- url     : https://prove2.me/theorems/2cbece8e-e1f2-4d00-b81a-4c9aaf765f92
-- title:
--   P2 M Formalism Basic Notions Examples  Pl Over wt sum 263e880b2fd8: P2 M Formalism Basic Notions Examples  Pl Over wt sum 263e880b2fd8
-- statement:
--   The P2 M Formalism Basic Notions Examples  Pl Over wt sum 263e880b2fd8 construction uses the P2 M Formalism Basic Notions Examples  Pl Over wt sum 263e880b2fd8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlOver.lean#L129-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlOver.lean#L129-L137

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4b.hex_58.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.PlOver
open NumberField IsDedekindDomain
variable (D : D7)

theorem P2M_Formalism_BasicNotions_Examples__PlOver_wt_sum_263e880b2fd8 (p : ℕ) [Fact p.Prime] :
    ∑ w : {w : D.what₂.places.Pl // D.what₂.places.resChar w = p}, wt D p w.1 = 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«PlOver».«wt_sum» := P2M_Formalism_BasicNotions_Examples__PlOver_wt_sum_263e880b2fd8
