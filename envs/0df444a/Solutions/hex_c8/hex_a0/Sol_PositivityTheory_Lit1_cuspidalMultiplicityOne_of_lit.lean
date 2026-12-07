-- Prove2me | solution 1 for PositivityTheory.Lit1.cuspidalMultiplicityOne_of_lit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:18.142462+00:00
-- url     : https://prove2.me/submissions/f1b84c28-43a6-4ef7-aa41-51a44f537b6b

import Mathlib
import Definitions.hex_bd.hex_f4.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CuspidalMultiplicityOne_CuspidalMultiplicityOneLit
import Definitions.hex_48.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OfUnitary
import Definitions.hex_10.hex_b8.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CuspidalMultiplicityOne_Bridge
import Theorems.hex_e5.hex_53.Thm_PositivityTheory_Lit1_cuspidalMultiplicityOneUnitary_of_lit
import Theorems.hex_d2.hex_8a.Thm_GlobalTheory_CuspMultOne_of_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host GlobalTheory.CuspRep
open PositivityTheory PositivityTheory.Lit1
namespace PositivityTheory.Lit1
theorem _root_.solution (h : CuspidalMultiplicityOneLit) : GlobalTheory.Published.CuspidalMultiplicityOne :=
  GlobalTheory.CuspMultOne.of_unitary (cuspidalMultiplicityOneUnitary_of_lit h)
end PositivityTheory.Lit1
