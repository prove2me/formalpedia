-- Prove2me | Theorems.hex_31.hex_48.Thm_P2M_Formalism_BasicNotions_Examples__NZ_kapOf_one_f53bd8fd31a6
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_kapOf_one_f53bd8fd31a6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:22:11.313681+00:00
-- url     : https://prove2.me/theorems/31482a9c-8334-5086-88be-0ec8feacc0a7
-- title:
--   P2 M Formalism Basic Notions Examples  NZ kap Of one f53bd8fd31a6: P2 M Formalism Basic Notions Examples  NZ kap Of one f53bd8fd31a6
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ kap Of one f53bd8fd31a6 construction uses the P2 M Formalism Basic Notions Examples  NZ kap Of one f53bd8fd31a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowD.lean#L118-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowD.lean#L118-L125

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_kapOf_one_f53bd8fd31a6 {n : ℕ} (ty : Fin n → D.what₂.FT) (hii : S.iiStar = LinearMap.id)
    (hl : ∀ j π, D.what₂.lamP D.what₂.mu0 j π = 1) : S.kapOf ty = 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«kapOf_one» := P2M_Formalism_BasicNotions_Examples__NZ_kapOf_one_f53bd8fd31a6
