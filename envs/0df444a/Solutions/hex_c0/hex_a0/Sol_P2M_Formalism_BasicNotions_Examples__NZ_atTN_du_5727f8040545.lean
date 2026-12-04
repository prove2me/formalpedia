-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_atTN_du_5727f8040545
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:28:54.147941+00:00
-- url     : https://prove2.me/submissions/7bccdd40-54b2-4b22-8ec8-83008fa67b42

import Definitions.hex_01.hex_de.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ClassRecordRowDimensionZero
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialColumnsRamifiedTop
import Definitions.hex_5c.hex_c4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColC
import Theorems.hex_b0.hex_83.Thm_P2M_Formalism_BasicNotions_Examples__NZ_atTN_Mram_4e317154b103
import Theorems.hex_e2.hex_cf.Thm_P2M_Formalism_BasicNotions_Examples__NZ_finrank_FK_eb17c25eb70a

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
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (hT2 : T ≠ 2) : (atTN hc K T Dst hD du hdu Gam hG).du = Fintype.card (K.cls 0) := by
  unfold ColumnsAtT.du
  rw [atTN_Mram hc K T Dst hD du hdu Gam hG hT2, finrank_top, finrank_FK]
end Formalism.BasicNotions.Examples₂.NZ
