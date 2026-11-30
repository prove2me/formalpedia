-- Prove2me | Theorems.hex_05.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_two_inv_pow_inj_12db2392a80f
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_two_inv_pow_inj_12db2392a80f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:55:44.837145+00:00
-- url     : https://prove2.me/theorems/057e0e98-8c46-5001-b1ec-397d7378ed8c
-- title:
--   P2 M Formalism Basic Notions Examples  NZ two inv pow inj 12db2392a80f: P2 M Formalism Basic Notions Examples  NZ two inv pow inj 12db2392a80f
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ two inv pow inj 12db2392a80f construction uses the P2 M Formalism Basic Notions Examples  NZ two inv pow inj 12db2392a80f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevE.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevE.lean#L62-L65

import Definitions.hex_d6.hex_c3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevD
import Definitions.hex_18.hex_5b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)

theorem P2M_Formalism_BasicNotions_Examples__NZ_two_inv_pow_inj_12db2392a80f {a b : ℕ} (h : (2 : Kf)⁻¹ ^ a = (2 : Kf)⁻¹ ^ b) : a = b := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«two_inv_pow_inj» := P2M_Formalism_BasicNotions_Examples__NZ_two_inv_pow_inj_12db2392a80f
