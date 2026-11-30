-- Prove2me | solution 1 for GlobalTheory.T.whittaker_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:53:17.242366+00:00
-- url     : https://prove2.me/submissions/8d09f76f-768a-4757-8bb6-ef4532b52f8e

import Mathlib
import Definitions.hex_fd.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetry
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_95.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetryStatement
import Theorems.hex_52.hex_ab.Thm_GlobalTheory_CompanionTheory_TyFin_WhSymProof_whSym


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ReciprocityTheory.Ty.Fin.St.WhSym := by
  first | exact @GlobalTheory.CompanionTheory.TyFin.WhSymProof.whSym | exact GlobalTheory.CompanionTheory.TyFin.WhSymProof.whSym | (intros; apply GlobalTheory.CompanionTheory.TyFin.WhSymProof.whSym <;> assumption)
end _root_.GlobalTheory.T
