-- Prove2me | Theorems.hex_33.hex_17.Thm_PositivityTheory_SiegelWeilFormula_Ald_siegelSmall_of_slice
-- name    : PositivityTheory.SiegelWeilFormula.Ald.siegelSmall_of_slice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:51:01.442778+00:00
-- url     : https://prove2.me/theorems/331710a8-1337-5c25-af1a-1dfdc8b500c0
-- title:
--   Ald: siegel Small of slice
-- statement:
--   The Ald construction uses the siegel Small of slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/SiegelP.lean#L6-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/SiegelP.lean#L6-L6

import Definitions.hex_27.hex_d7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_Siegel
import Definitions.hex_78.hex_72.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DiagonalColumns_AdChar
import Definitions.hex_ce.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SiegelP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald

theorem PositivityTheory.SiegelWeilFormula.Ald.siegelSmall_of_slice (hF : SliceFacts) : SiegelSmall := by sorry
