-- Prove2me | Theorems.hex_18.hex_7f.Thm_P2M_GlobalTheory_PhiEmbed_baseChange_injective__cbaacefd0e1b
-- name    : P2M_GlobalTheory_PhiEmbed_baseChange_injective__cbaacefd0e1b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:59:11.411793+00:00
-- url     : https://prove2.me/theorems/187f07ea-c611-5bb0-9738-7748dd4ea53f
-- title:
--   P2 M Global Theory Phi Embed base Change injective  cbaacefd0e1b: P2 M Global Theory Phi Embed base Change injective  cbaacefd0e1b
-- statement:
--   The P2 M Global Theory Phi Embed base Change injective  cbaacefd0e1b construction uses the P2 M Global Theory Phi Embed base Change injective  cbaacefd0e1b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameFixingIsometriesEmbedProdLocalUnitary.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameFixingIsometriesEmbedProdLocalUnitary.lean#L14-L19

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_a9.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemH0sub
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_c6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalAutomorphismLocalExtensionMovesLatticesStatement
import Definitions.hex_f1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameFixingIsometriesEmbedProdLocalUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PhiEmbed

theorem P2M_GlobalTheory_PhiEmbed_baseChange_injective__cbaacefd0e1b {D : D7} (p : PlF D) : Function.Injective (baseChange₂ D p) := by sorry

alias «GlobalTheory».«PhiEmbed».«baseChange_injective₂» := P2M_GlobalTheory_PhiEmbed_baseChange_injective__cbaacefd0e1b
