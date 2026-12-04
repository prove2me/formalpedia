-- Prove2me | solution 1 for GlobalTheory.UnitaryPlaceSplit.evFin_idemAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:38:27.734004+00:00
-- url     : https://prove2.me/submissions/288d9b0e-a493-4be7-9cf7-ddaa80b3a1b0

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_d6.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicPlaceDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
open GlobalTheory GlobalTheory.UnitaryPlaceSplit
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.UnitaryPlaceSplit
theorem _root_.solution (v : Pl F) : evFin F v (idemAt v) = 1 := evalV_singleFin_self v 1
end GlobalTheory.UnitaryPlaceSplit
