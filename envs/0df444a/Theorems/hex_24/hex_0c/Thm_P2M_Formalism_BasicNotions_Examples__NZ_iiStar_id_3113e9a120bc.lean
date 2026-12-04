-- Prove2me | Theorems.hex_24.hex_0c.Thm_P2M_Formalism_BasicNotions_Examples__NZ_iiStar_id_3113e9a120bc
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_iiStar_id_3113e9a120bc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:22:24.537343+00:00
-- url     : https://prove2.me/theorems/240c2d3d-a859-58b3-97a1-22a90f489f79
-- title:
--   P2 M Formalism Basic Notions Examples  NZ ii Star id 3113e9a120bc: P2 M Formalism Basic Notions Examples  NZ ii Star id 3113e9a120bc
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ ii Star id 3113e9a120bc construction uses the P2 M Formalism Basic Notions Examples  NZ ii Star id 3113e9a120bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowD.lean#L98-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowD.lean#L98-L116

import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_f9.hex_6f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_DivXExample
import Definitions.hex_ea.hex_97.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowB
import Definitions.hex_33.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowC
import Definitions.hex_5b.hex_a4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowD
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
variable (D : D7)
variable {D} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
  (S : RowSide D EE)

theorem P2M_Formalism_BasicNotions_Examples__NZ_iiStar_id_3113e9a120bc (he : S.eOp D.what₂.mu0 = LinearMap.id)
    (hiso : ∀ x y, inner ℂ (S.iota D.what₂.mu0 x) (S.iota D.what₂.mu0 y) = inner ℂ x y)
    (hs : Function.Surjective (S.iota D.what₂.mu0)) : S.iiStar = LinearMap.id := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«iiStar_id» := P2M_Formalism_BasicNotions_Examples__NZ_iiStar_id_3113e9a120bc
