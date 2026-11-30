-- Prove2me | Theorems.hex_19.hex_58.Thm_GlobalTheory_FlagPerm_permExp_comp_perm
-- name    : GlobalTheory.FlagPerm.permExp_comp_perm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:21:08.641021+00:00
-- url     : https://prove2.me/theorems/195835b0-2891-5683-a11d-c72c03f92f63
-- title:
--   Flag Perm: perm Exp comp perm
-- statement:
--   The Flag Perm construction uses the perm Exp comp perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeRenameInvariant.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeRenameInvariant.lean#L10-L20

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_59.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeRenameInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.FlagPerm

theorem GlobalTheory.FlagPerm.permExp_comp_perm {ι : Type} [Fintype ι] {N : ℕ} (σ : Equiv.Perm ι)
    (p : ι → Equiv.Perm (Fin N)) :
    permExp p = Finsupp.mapDomain (Prod.map σ id) (permExp (fun τ => p (σ τ))) := by sorry
