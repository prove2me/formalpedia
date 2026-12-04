-- Prove2me | Theorems.hex_32.hex_50.Thm_GlobalTheory_BCT_FinCentComm_aeval_mulVec_krylov
-- name    : GlobalTheory.BCT.FinCentComm.aeval_mulVec_krylov
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:43:04.411119+00:00
-- url     : https://prove2.me/theorems/325093eb-4e9a-54fa-a938-24ed7103883f
-- title:
--   Fin Cent Comm: aeval mul Vec krylov
-- statement:
--   The Fin Cent Comm construction uses the aeval mul Vec krylov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerRegularRationalPointFiniteAdelicComm.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerRegularRationalPointFiniteAdelicComm.lean#L21-L29

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Definitions.hex_3a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalComponentDefiniteUnitaryFinitePartEqLocalPo
import Definitions.hex_2b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerRegularRationalPointFiniteAdelicComm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.FinCentComm

theorem GlobalTheory.BCT.FinCentComm.aeval_mulVec_krylov {R : Type} [CommRing R] {r : ℕ} (A : Matrix (Fin r) (Fin r) R)
    (v c : Fin r → R) :
    aeval A (∑ j : Fin r, monomial (j : ℕ) (c j)) *ᵥ v = GlobalTheory.ClassParam.krylov A v *ᵥ c := by sorry
