-- Prove2me | Theorems.hex_39.hex_fc.Thm_P2M_Formalism_BasicNotions_Examples__NZ_LamSet_eq_a6589d12ddb3
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_LamSet_eq_a6589d12ddb3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:44:32.14948+00:00
-- url     : https://prove2.me/theorems/39fc62ab-727c-5c4e-916a-3bdc5bff25fc
-- title:
--   P2 M Formalism Basic Notions Examples  NZ Lam Set eq a6589d12ddb3: P2 M Formalism Basic Notions Examples  NZ Lam Set eq a6589d12ddb3
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ Lam Set eq a6589d12ddb3 construction uses the P2 M Formalism Basic Notions Examples  NZ Lam Set eq a6589d12ddb3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L26-L33

import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Definitions.hex_ea.hex_97.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowB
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
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] (S : RowSide D EE)

theorem P2M_Formalism_BasicNotions_Examples__NZ_LamSet_eq_a6589d12ddb3 {μ} (he : S.eOp μ = LinearMap.id) (hi : Function.Injective (S.iota μ)) :
    S.LamSet μ = (S.Mtilde μ).carrier := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«LamSet_eq» := P2M_Formalism_BasicNotions_Examples__NZ_LamSet_eq_a6589d12ddb3
