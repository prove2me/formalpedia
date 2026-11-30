-- Prove2me | Theorems.hex_33.hex_2a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_sum_xz_65a01ae93e49
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_sum_xz_65a01ae93e49
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:40.754904+00:00
-- url     : https://prove2.me/theorems/332aadb4-0552-5030-b884-de55db9e658f
-- title:
--   P2 M Formalism Basic Notions Examples  NZ sum xz 65a01ae93e49: P2 M Formalism Basic Notions Examples  NZ sum xz 65a01ae93e49
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ sum xz 65a01ae93e49 construction uses the P2 M Formalism Basic Notions Examples  NZ sum xz 65a01ae93e49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowV.lean#L121-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowV.lean#L121-L128

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_56.hex_61.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowV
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
open Formalism.BasicNotions MvPolynomial
variable {Lt : Type} (N0 N1 : ℕ) (l : ℕ) [Fact l.Prime]

theorem P2M_Formalism_BasicNotions_Examples__NZ_sum_xz_65a01ae93e49 {p : ℕ} (hp : p ≤ N0) (s : Lt) (i : Fin p) (b : Fin N1) :
    (∑ a : Fin N0, xS N0 l (s, (i : ℕ), a) * zS N0 N1 l (s, a, b)) = if (i : ℕ) = (b : ℕ) then 1 else 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«sum_xz» := P2M_Formalism_BasicNotions_Examples__NZ_sum_xz_65a01ae93e49
