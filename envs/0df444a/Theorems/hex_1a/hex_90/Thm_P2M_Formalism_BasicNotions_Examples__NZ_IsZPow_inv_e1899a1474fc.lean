-- Prove2me | Theorems.hex_1a.hex_90.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_inv_e1899a1474fc
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_inv_e1899a1474fc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:46.622695+00:00
-- url     : https://prove2.me/theorems/1a906667-8839-5071-a0f2-72ef338f3209
-- title:
--   P2 M Formalism Basic Notions Examples  NZ Is ZPow inv e1899a1474fc: P2 M Formalism Basic Notions Examples  NZ Is ZPow inv e1899a1474fc
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ Is ZPow inv e1899a1474fc construction uses the P2 M Formalism Basic Notions Examples  NZ Is ZPow inv e1899a1474fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevG.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevG.lean#L46-L47

import Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
import Definitions.hex_90.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataForm
import Definitions.hex_ba.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevG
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
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)

theorem P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_inv_e1899a1474fc {b x : Kf} (hx : IsZPow b x) : IsZPow b x⁻¹ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«IsZPow».«inv» := P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_inv_e1899a1474fc
