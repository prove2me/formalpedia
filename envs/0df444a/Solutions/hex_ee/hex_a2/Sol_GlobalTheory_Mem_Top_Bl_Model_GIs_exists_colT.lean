-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.Model.GIs.exists_colT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:51:00.892246+00:00
-- url     : https://prove2.me/submissions/6df30066-867c-4f06-9337-c8ed46f62c04

import Mathlib
import Definitions.hex_f7.hex_72.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionOfIntro
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_c2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnInputAssembled
import Definitions.hex_db.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColInJetsIn
import Definitions.hex_38.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PinsCoordPre
import Definitions.hex_e5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayFieldLeAndExistsBaseStatement
import Definitions.hex_7e.hex_de.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotConditionOfFalse
import Theorems.hex_47.hex_87.Thm_GlobalTheory_Mem_Top_Bl_Model_exists_later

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
namespace GIs
theorem _root_.solution {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} (hO : K.Over B.toPre) {w : ColW B f T}
    {G : GJStage B w.C} (h : GIs K w G) : ∃ Z : w.Lt, Z.G = G ∧ Formalism.L2.Theta.VolTieG (w.D Z) ∧ Nonempty (ColT w Z) := by
  obtain ⟨⟨W, V, S, N, G'⟩, rfl⟩ := exists_later hO w G
  exact ⟨_, rfl, (h W V S N).1, (h W V S N).2.2⟩
end GIs
end GlobalTheory.Mem.Top.Bl.Model
