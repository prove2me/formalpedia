-- Prove2me | Theorems.hex_0d.hex_9e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_atTN_rank_3b71122ddd3b
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_atTN_rank_3b71122ddd3b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:22:37.733011+00:00
-- url     : https://prove2.me/theorems/0d9e6581-7124-5669-877a-7abaed8077f5
-- title:
--   P2 M Formalism Basic Notions Examples  NZ at TN rank 3b71122ddd3b: P2 M Formalism Basic Notions Examples  NZ at TN rank 3b71122ddd3b
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ at TN rank 3b71122ddd3b construction uses the P2 M Formalism Basic Notions Examples  NZ at TN rank 3b71122ddd3b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColC.lean#L152-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColC.lean#L152-L154

import Definitions.hex_01.hex_de.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ClassRecordRowDimensionZero
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialColumnsRamifiedTop
import Definitions.hex_5c.hex_c4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColC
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
variable {R : Ranks} {Tau : Type} [Fintype Tau] (hc : Tau → HCParam R) (K : ClsPkg)
variable (T : ℕ) [hT : Fact T.Prime]
variable (Dst : ℝ) (hD : 0 < Dst) (du : ℕ) (hdu : 0 < du) (Gam : ℝ) (hG : 1 < Gam)

theorem P2M_Formalism_BasicNotions_Examples__NZ_atTN_rank_3b71122ddd3b : Module.finrank ℂ (atTN hc K T Dst hD du hdu Gam hG).Mu0 = Fintype.card (K.cls 0) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«atTN_rank» := P2M_Formalism_BasicNotions_Examples__NZ_atTN_rank_3b71122ddd3b
