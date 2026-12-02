-- Prove2me | Theorems.hex_35.hex_55.Thm_P2M_Formalism_BasicNotions_Examples__NZ_stdSide_rrDef_19a5a76396bf
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_stdSide_rrDef_19a5a76396bf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:08:33.867347+00:00
-- url     : https://prove2.me/theorems/35555e1e-26b2-504b-bb50-eb649e9fa5ae
-- title:
--   P2 M Formalism Basic Notions Examples  NZ std Side rr Def 19a5a76396bf: P2 M Formalism Basic Notions Examples  NZ std Side rr Def 19a5a76396bf
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ std Side rr Def 19a5a76396bf construction uses the P2 M Formalism Basic Notions Examples  NZ std Side rr Def 19a5a76396bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L128-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L128-L134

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
variable (D : D7) (c : CentralCharacterOne D) (hO : OFull D) {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ EE)
include hO

theorem P2M_Formalism_BasicNotions_Examples__NZ_stdSide_rrDef_19a5a76396bf : (stdSide D c b).RRDef := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«stdSide_rrDef» := P2M_Formalism_BasicNotions_Examples__NZ_stdSide_rrDef_19a5a76396bf
