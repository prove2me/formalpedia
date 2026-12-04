-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_finrank_FK_eb17c25eb70a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:48:45.393957+00:00
-- url     : https://prove2.me/submissions/a923ef18-bdaa-45dc-8b8b-b3b7fb69c8e9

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
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (ι : Type) [Fintype ι] : Module.finrank ℂ (FK ι) = Fintype.card ι :=
  ((eF ι).finrank_eq).symm.trans (Module.finrank_fintype_fun_eq_card ℂ)
end Formalism.BasicNotions.Examples₂.NZ
