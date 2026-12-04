-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Asm.uAsm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:24:30.963148+00:00
-- url     : https://prove2.me/submissions/02b297e9-6bb7-4b6b-8bae-f384cf87c927

import Definitions.hex_4c.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_TopMain
import Definitions.hex_1a.hex_43.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_DerCharBlkAtMirU
import Definitions.hex_b8.hex_93.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_NabsDetScalar
import Theorems.hex_fe.hex_89.Thm_PositivityTheory_RgUd_Form_U_Asm_derivTop_of
import Theorems.hex_1f.hex_0e.Thm_PositivityTheory_RgUd_Form_U_Asm_derivPos_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.LocGL GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Asm
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.U.Asm
theorem _root_.solution : UAsm k := fun hUA hUD hUS hUL hUSh hUE hUAd hTB =>
  ⟨derivTop_of hUA hUD hUS hUL hUAd hTB, derivPos_of hUA hUD hUS hUL hUSh hUE hTB⟩
end PositivityTheory.RgUd.Form.U.Asm
