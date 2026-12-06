-- Prove2me | solution 1 for GlobalTheory.AdelicPlaceDecomp.evFin_one_sub_idemAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:38:15.995074+00:00
-- url     : https://prove2.me/submissions/651f94f2-9fac-4910-bb53-9b51bb8dd0ed

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_d6.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicPlaceDecomposition
import Definitions.hex_d2.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStableAlmostAllPlacesRight
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicElementPlaceFactorization
import Theorems.hex_c2.hex_48.Thm_GlobalTheory_UnitaryPlaceSplit_evFin_idemAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.AdelicPlaceDecomp
open Matrix GlobalTheory.UnitaryPlaceSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.AdelicPlaceDecomp
theorem _root_.solution (w : Pl F) : evFin F w (1 - idemAt w) = 0 := by
  rw [map_sub, map_one, evFin_idemAt, sub_self]
end GlobalTheory.AdelicPlaceDecomp
