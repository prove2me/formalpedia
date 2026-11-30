-- Prove2me | Theorems.hex_36.hex_3e.Thm_P2M_Formalism_BasicNotions_Examples__PlOver_exists_over_433e35f3a722
-- name    : P2M_Formalism_BasicNotions_Examples__PlOver_exists_over_433e35f3a722
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:51:51.949304+00:00
-- url     : https://prove2.me/theorems/363e9099-2598-45e0-806b-5ee283da1237
-- title:
--   P2 M Formalism Basic Notions Examples  Pl Over exists over 433e35f3a722: P2 M Formalism Basic Notions Examples  Pl Over exists over 433e35f3a722
-- statement:
--   The P2 M Formalism Basic Notions Examples  Pl Over exists over 433e35f3a722 construction uses the P2 M Formalism Basic Notions Examples  Pl Over exists over 433e35f3a722 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlOver.lean#L88-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlOver.lean#L88-L95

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

theorem P2M_Formalism_BasicNotions_Examples__PlOver_exists_over_433e35f3a722 (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 D.what₂.LL))
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 D.what₂.LL)) :
    ∃ w : {w : D.what₂.places.Pl // D.what₂.places.resChar w = p}, (D.plEq w.1).asIdeal = P := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«PlOver».«exists_over» := P2M_Formalism_BasicNotions_Examples__PlOver_exists_over_433e35f3a722
