-- Prove2me | solution 1 for QEC.Coding.BDL26HistoryErrorTelescoping.word_add_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T11:00:47.480102+00:00
-- url     : https://prove2.me/submissions/ac82bf98-1b75-4b84-9859-3d275fd72856

import Definitions.hex_fe.hex_b4.Def_QEC_Coding_FiniteAlternatingConstruction_HistoryErrorTelescoping_HistorySums
import Definitions.hex_bc.hex_83.Def_QEC_Coding_FiniteAlternatingConstruction_HistorySyndromeSensitivity
import Definitions.hex_95.hex_18.Def_QEC_Coding_FiniteAlternatingConstruction_HistoryErrorTelescoping

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26HistoryErrorTelescoping
open MultiscaleDecoder BDL26HistorySyndromeSensitivity
open BDL26FiniteTannerSquare BDL26IndexedDecoder BDL26OwnerIncidenceMasks
open scoped Classical
universe u v w
namespace QEC.Coding.BDL26HistoryErrorTelescoping
theorem _root_.solution {I : Type u} (x : Word BDL26Field I) : x+x=0 := by
  funext i
  exact ZModModule.add_self (x i)
end QEC.Coding.BDL26HistoryErrorTelescoping
