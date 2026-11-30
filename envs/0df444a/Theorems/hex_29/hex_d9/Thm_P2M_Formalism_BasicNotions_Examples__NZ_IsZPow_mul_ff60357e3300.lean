-- Prove2me | Theorems.hex_29.hex_d9.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_mul_ff60357e3300
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_mul_ff60357e3300
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:40:16.436834+00:00
-- url     : https://prove2.me/theorems/29d9d22f-f967-51f8-8813-fe21de7ddca4
-- title:
--   P2 M Formalism Basic Notions Examples  NZ Is ZPow mul ff60357e3300: P2 M Formalism Basic Notions Examples  NZ Is ZPow mul ff60357e3300
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ Is ZPow mul ff60357e3300 construction uses the P2 M Formalism Basic Notions Examples  NZ Is ZPow mul ff60357e3300 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevG.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevG.lean#L32-L33

import Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
import Definitions.hex_90.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataForm
import Definitions.hex_ba.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevG
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_mul_ff60357e3300 {b x y : Kf} (hb : b ≠ 0) (hx : IsZPow b x) (hy : IsZPow b y) : IsZPow b (x * y) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«IsZPow».«mul» := P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_mul_ff60357e3300
