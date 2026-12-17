-- Prove2me | Theorems.hex_24.hex_57.Thm_PositivityTheory_SiegelWeilFormula_Ald_PCI_partCharInv_of
-- name    : PositivityTheory.SiegelWeilFormula.Ald.PCI.partCharInv_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:53:15.122566+00:00
-- url     : https://prove2.me/theorems/24577ead-fc33-5947-9245-ef4acd867e69
-- title:
--   PCI: part Char Inv of
-- statement:
--   The PCI construction uses the part Char Inv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/PartCharInvOf.lean#L10-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/PartCharInvOf.lean#L10-L113

import Definitions.hex_fb.hex_1f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SbSlice
import Definitions.hex_a5.hex_c9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_PartCharInvOf
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald PositivityTheory.SiegelWeilFormula.Ald.PCI

theorem PositivityTheory.SiegelWeilFormula.Ald.PCI.partCharInv_of (hfin : FinPart) : PartCharInv := by sorry
