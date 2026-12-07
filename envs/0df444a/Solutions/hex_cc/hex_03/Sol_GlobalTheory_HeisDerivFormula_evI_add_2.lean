-- Prove2me | solution 2 for GlobalTheory.HeisDerivFormula.evI_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:32:16.283717+00:00
-- url     : https://prove2.me/submissions/6eb3fec9-e3f7-4b03-a7cf-cdd3bab8a3d1

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ac.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergDerivativeArchimedeanDirectionStatement
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_8b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergLineDerivativeEqDirectionalAddPhase
import Theorems.hex_3a.hex_34.Thm_Formalism_L2_Pj_evI_add
import Theorems.hex_64.hex_7f.Thm_GlobalTheory_HeisDeriv_evI_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open scoped Classical
noncomputable section
open IsDedekindDomain
open GlobalTheory GlobalTheory.HeisDerivFormula
variable {F : Type} [Field F] [NumberField F]
theorem solution (a b : AF F) : evI F (a + b) = evI F a + evI F b := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
