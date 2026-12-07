-- Prove2me | solution 2 for GlobalTheory.CMVal.Euler.add_coord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:32:05.570232+00:00
-- url     : https://prove2.me/submissions/e2288cf6-adcb-4f40-bb83-c00dc62ac4fb

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModFMulPosPrincipal
import Definitions.hex_fc.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValIotaLeOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.Euler
variable {E : Type} [Field E] [NumberField E]
theorem solution (z z' : Af E) (P : HeightOneSpectrum (𝓞 E)) : (z + z') P = z P + z' P := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
