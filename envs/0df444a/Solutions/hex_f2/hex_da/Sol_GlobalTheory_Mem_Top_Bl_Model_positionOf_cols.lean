-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.Model.positionOf_cols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:56:28.172244+00:00
-- url     : https://prove2.me/submissions/8ba7f1e0-1dc1-4017-9c93-9208510e9874

import Mathlib
import Definitions.hex_f7.hex_72.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionOfIntro
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_c2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnInputAssembled
import Definitions.hex_db.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColInJetsIn
import Definitions.hex_38.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PinsCoordPre
import Definitions.hex_e5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayFieldLeAndExistsBaseStatement
import Definitions.hex_7e.hex_de.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotConditionOfFalse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
namespace GlobalTheory.Mem.Top.Bl.Model
theorem _root_.solution {P : CP} {K : Ctx} {X : Stages} {f : Fr X.B.toPre} {T : TwDat X.B} {c : V4.Core K X f T}
    (h : positionOf P K X f T c) : ∃ w : ColW X.B f T, X.C = w.C :=
  let ⟨w, _, _, _, e⟩ := h; ⟨w, congrArg Sigma.fst e⟩
end GlobalTheory.Mem.Top.Bl.Model
