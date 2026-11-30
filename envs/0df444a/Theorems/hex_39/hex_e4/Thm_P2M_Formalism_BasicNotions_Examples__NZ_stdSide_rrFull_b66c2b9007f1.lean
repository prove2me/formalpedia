-- Prove2me | Theorems.hex_39.hex_e4.Thm_P2M_Formalism_BasicNotions_Examples__NZ_stdSide_rrFull_b66c2b9007f1
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_stdSide_rrFull_b66c2b9007f1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:56:51.447488+00:00
-- url     : https://prove2.me/theorems/39e43f56-de5d-5539-80a1-f7a9c6d1118e
-- title:
--   P2 M Formalism Basic Notions Examples  NZ std Side rr Full b66c2b9007f1: P2 M Formalism Basic Notions Examples  NZ std Side rr Full b66c2b9007f1
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ std Side rr Full b66c2b9007f1 construction uses the P2 M Formalism Basic Notions Examples  NZ std Side rr Full b66c2b9007f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L136-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L136-L136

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_stdSide_rrFull_b66c2b9007f1 : (stdSide D c b).RRFull := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«stdSide_rrFull» := P2M_Formalism_BasicNotions_Examples__NZ_stdSide_rrFull_b66c2b9007f1
