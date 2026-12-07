-- Prove2me | solution 1 for GlobalTheory.ArchRhoPure.evHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:34:31.538486+00:00
-- url     : https://prove2.me/submissions/39f28f5a-18fb-4ae2-a231-84f878b3e36b

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_4a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergOpArchimedeanVectorActsBySchrodingerTr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix RealInnerProductSpace
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchRhoPure
namespace GlobalTheory.ArchRhoPure
theorem _root_.solution {F : Type} [Field F] [NumberField F] (a : AF F) : evHom F a = evI F a := rfl
end GlobalTheory.ArchRhoPure
