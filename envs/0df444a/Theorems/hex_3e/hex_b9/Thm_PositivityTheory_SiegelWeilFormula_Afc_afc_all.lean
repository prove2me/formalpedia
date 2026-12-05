-- Prove2me | Theorems.hex_3e.hex_b9.Thm_PositivityTheory_SiegelWeilFormula_Afc_afc_all
-- name    : PositivityTheory.SiegelWeilFormula.Afc.afc_all
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:32:58.021685+00:00
-- url     : https://prove2.me/theorems/3eb9712a-2089-5d8c-ad0d-3fec96fa1824
-- title:
--   Afc: afc all
-- statement:
--   The Afc construction uses the afc all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicFormCongruences/JointT.lean#L7-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicFormCongruences/JointT.lean#L7-L7

import Definitions.hex_4e.hex_b7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_GramExtendZeroEmbedded
import Definitions.hex_85.hex_19.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_ProjectedBlockUpperSum
import Definitions.hex_75.hex_94.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_CongUnip
import Definitions.hex_f5.hex_9f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_JointT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Afc

theorem PositivityTheory.SiegelWeilFormula.Afc.afc_all : OrbRes ∧ UEx ∧ (AuxiliaryPrimeFunction → FcConj) := by sorry
