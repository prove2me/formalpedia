-- Prove2me | Theorems.hex_3b.hex_8c.Thm_GlobalTheory_DblVacSiegelAny_eq_one_of_comp
-- name    : GlobalTheory.DblVacSiegelAny.eq_one_of_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:13:06.569816+00:00
-- url     : https://prove2.me/theorems/3b8c004e-1f2e-54ab-b873-a0a1282f11c7
-- title:
--   Dbl Vac Siegel Any: eq one of comp
-- statement:
--   The Dbl Vac Siegel Any construction uses the eq one of comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoubledVacuumEigenvalueEqOneSplitPlace.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoubledVacuumEigenvalueEqOneSplitPlace.lean#L29-L33

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_4f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalStabilizerDoubledVacuumEigenvalueEqOne
import Definitions.hex_82.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubledVacuumEigenvalueEqOneSplitPlace
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.DblVacSiegelAny
open GlobalTheory.DblVacSiegel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.DblVacSiegelAny.eq_one_of_comp {x : (AE F E)ˣ} (h1 : infTens F E x = 1) (h2 : ∀ P, piE F P (x : AE F E) = 1) : x = 1 := by sorry
