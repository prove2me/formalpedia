-- Prove2me | solution 1 for GlobalTheory.FinGL.MultSharpObj.multSharp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:09:43.431648+00:00
-- url     : https://prove2.me/submissions/01b44b91-3e06-4b27-9556-ba36366ca715

import Mathlib
import Definitions.hex_83.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultSharpOfPlaceBound
import Definitions.hex_e5.hex_28.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueLevelMultiplicity
import Definitions.hex_19.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumNumBlockSetsMulGammaTwoSidedBounds
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicityParabolicInductStatement
import Definitions.hex_9f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceBound
import Theorems.hex_3a.hex_98.Thm_GlobalTheory_FinGL_MultSharpObj_placeBound
import Theorems.hex_63.hex_90.Thm_GlobalTheory_FinGL_MultSharpPf_multSharp_of_placeBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.MultSharpObj
open GlobalTheory.FinGL Formalism.L2.DIV
namespace GlobalTheory.FinGL.MultSharpObj
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.CuspidalProductMultiplicity.MultSharp := MultSharpPf.multSharp_of_placeBound placeBound
end GlobalTheory.FinGL.MultSharpObj
