-- Prove2me | Theorems.hex_23.hex_92.Thm_GlobalTheory_JacLineFiltration_sizeMatrix_cases
-- name    : GlobalTheory.JacLineFiltration.sizeMatrix_cases
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:11:27.766567+00:00
-- url     : https://prove2.me/theorems/239207ef-0b42-5c92-baf8-bb03cad0d984
-- title:
--   Jac Line Filtration: size Matrix cases
-- statement:
--   The Jac Line Filtration construction uses the size Matrix cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetMirabolicInductionCharacter.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetMirabolicInductionCharacter.lean#L13-L29

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_b9.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockRepEquivFirstStatement
import Definitions.hex_b4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetPolynomialScalarEval
import Definitions.hex_88.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetMirabolicInductionCharacter
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.JacLineFiltration

theorem GlobalTheory.JacLineFiltration.sizeMatrix_cases {m : Type} [Fintype m] [DecidableEq m]
    (b : SizeMatrix (Two (Fin 1) m) (Two (Fin 1) m)) :
    (b.1 false false = 1 ∧ b.1 false true = 0 ∧ b.1 true false = 0 ∧ b.1 true true = Fintype.card m) ∨
    (b.1 false false = 0 ∧ b.1 false true = 1 ∧ b.1 true false = 1 ∧
      b.1 true true + 1 = Fintype.card m) := by sorry
