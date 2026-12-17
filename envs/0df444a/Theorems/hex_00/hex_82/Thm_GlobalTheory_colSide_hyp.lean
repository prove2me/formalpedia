-- Prove2me | Theorems.hex_00.hex_82.Thm_GlobalTheory_colSide_hyp
-- name    : GlobalTheory.colSide_hyp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:35:53.329453+00:00
-- url     : https://prove2.me/theorems/0082b96d-136a-5bde-a023-2ba5be5f73f3
-- title:
--   Global Theory: col Side hyp
-- statement:
--   The Global Theory construction uses the col Side hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelEntriesHypOfColumnSideProperties.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelEntriesHypOfColumnSideProperties.lean#L55-L61

import Mathlib
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Definitions.hex_99.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepDict
import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_dc.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
import Definitions.hex_90.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelEntriesHypOfHeckeCharacterConditionsStatement
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelEntriesHypOfColumnSideProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.L2.DIV
open GlobalTheory

theorem GlobalTheory.colSide_hyp : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), GlobalTheory.KerJ.ColSide t → t.TopPinned → t.Hyp := by sorry
