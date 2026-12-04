-- Prove2me | Theorems.hex_0e.hex_1d.Thm_GlobalTheory_St_G_FrameClose_zmod_of_mL
-- name    : GlobalTheory.St.G.FrameClose.zmod_of_mL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:29:27.541277+00:00
-- url     : https://prove2.me/theorems/0e1d2f36-c947-5158-bbd0-059012d27c6a
-- title:
--   Frame Close: zmod of m L
-- statement:
--   The Frame Close construction uses the zmod of m L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProjectionMovesTypeVectorsModLevel.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProjectionMovesTypeVectorsModLevel.lean#L63-L67

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeRatioEqSignatureIndex
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProjectionMovesTypeVectorsModLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.FrameClose
variable {I : AutInst}

theorem GlobalTheory.St.G.FrameClose.zmod_of_mL {g : ℕ} {x w : VA I} (hx : x ∈ Formalism.L2.SG.HidaSetting.mL I g) (hw : w ∈ I.Lf) :
    ZMod' I g (Formalism.L2.SG.HidaSetting.hA I x w) := by sorry
