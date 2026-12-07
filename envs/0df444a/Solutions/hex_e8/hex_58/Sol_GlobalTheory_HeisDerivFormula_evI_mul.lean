-- Prove2me | solution 1 for GlobalTheory.HeisDerivFormula.evI_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:36:43.106406+00:00
-- url     : https://prove2.me/submissions/bde56699-e196-49f3-9ce9-b9aa43d902a1

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ac.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergDerivativeArchimedeanDirectionStatement
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_8b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergLineDerivativeEqDirectionalAddPhase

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
namespace GlobalTheory.HeisDerivFormula
theorem _root_.solution (a b : AF F) : evI F (a * b) = evI F a * evI F b := map_mul (evIHom F) a b
end GlobalTheory.HeisDerivFormula
