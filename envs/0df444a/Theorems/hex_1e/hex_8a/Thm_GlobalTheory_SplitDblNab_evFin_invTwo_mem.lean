-- Prove2me | Theorems.hex_1e.hex_8a.Thm_GlobalTheory_SplitDblNab_evFin_invTwo_mem
-- name    : GlobalTheory.SplitDblNab.evFin_invTwo_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:03:55.471632+00:00
-- url     : https://prove2.me/theorems/1e8afa4e-026f-5336-a11f-cc224c618504
-- title:
--   Split Dbl Nab: ev Fin inv Two mem
-- statement:
--   The Split Dbl Nab construction uses the ev Fin inv Two mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NablaUnipotentMemIntegralDoubledUnipotent.lean#L132-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NablaUnipotentMemIntegralDoubledUnipotent.lean#L132-L143

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunction
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_d7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagOneNegOneConjAntidiagonalStabilizerMem
import Definitions.hex_40.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagonalFixingDoublingMatrix
import Definitions.hex_20.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NablaUnipotentMemIntegralDoubledUnipotent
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
open GlobalTheory GlobalTheory.SplitDblNab
open Matrix
local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SplitDblNab.evFin_invTwo_mem (v : Pl F) (h2 : (2 : 𝓞 F) ∉ v.asIdeal) :
    evFin F v (⅟(2 : AF F)) ∈ v.adicCompletionIntegers F := by sorry
