-- Prove2me | solution 1 for Formalism.BasicNotions.RowWeightLemmas.nuRow_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:15:01.554157+00:00
-- url     : https://prove2.me/submissions/38861e07-f6d9-49f2-a5f4-5f26e8f61bb4

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Theorems.hex_6f.hex_1f.Thm_Formalism_BasicNotions_RowWeightLemmas_nuRow_last_pos
import Theorems.hex_4c.hex_69.Thm_P2M_Formalism_BasicNotions_RowWeightLemmas_nuRow_anti__bb44c271fa92

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.RowWeightLemmas
namespace Formalism.BasicNotions.RowWeightLemmas
theorem _root_.solution (D : D7) (u : D.what₂.Word) (i : ℕ) (hi : i < D.R.m) (τ : D.what₂.Tau) (r : ℕ) (hr : r < D.R.N i) :
    0 < DV.nuRow D u (i + 1) τ r :=
  lt_of_lt_of_le (nuRow_last_pos D u i hi τ) (nuRow_anti' D u i hi τ (D.R.N i - 1) r (by omega) (by omega))
end Formalism.BasicNotions.RowWeightLemmas
