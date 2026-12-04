-- Prove2me | Theorems.hex_23.hex_79.Thm_GlobalTheory_FunObj_StdReps_exists_nat_smul_mem
-- name    : GlobalTheory.FunObj.StdReps.exists_nat_smul_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:53:34.520675+00:00
-- url     : https://prove2.me/theorems/2379ed19-7694-56c6-a909-f503d140221c
-- title:
--   Std Reps: exists nat smul mem
-- statement:
--   The Std Reps construction uses the exists nat smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentSupportHermitianDecomposition.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentSupportHermitianDecomposition.lean#L25-L34

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemHatSwap
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_4f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatSmulLe
import Definitions.hex_83.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentSupportHermitianDecomposition
import Theorems.hex_6e.hex_e2.Thm_GlobalTheory_NatMulIntegral_exists_nat_smul_mem
import Theorems.hex_96.hex_01.Thm_GlobalTheory_NatMultipleIntegralSmulBound_exists_nat_smul_mem
import Theorems.hex_b9.hex_2d.Thm_GlobalTheory_UnRep_Correct_exists_nat_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.StdReps
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.FunObj.StdReps.exists_nat_smul_mem (L L' : Submodule (𝓞 E) (Fin n → E)) (hL : L.FG)
    (hsp : Submodule.span E (L' : Set (Fin n → E)) = ⊤) :
    ∃ c : ℕ, 0 < c ∧ ∀ x ∈ L, (c : E) • x ∈ L' := by sorry
