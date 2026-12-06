-- Prove2me | solution 1 for GlobalTheory.ArchSch.darbouxLift_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:21:25.153304+00:00
-- url     : https://prove2.me/submissions/df07c7b9-e01a-4cea-bfcc-410ad13313ec

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_aa.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxLiftMulEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
open GlobalTheory GlobalTheory.ArchSch
namespace GlobalTheory.ArchSch
theorem _root_.solution (F : Type) [Field F] [NumberField F] (ξ : mixedEmbedding.mixedSpace F) :
    (liftA F ξ).2 = 0 := rfl
end GlobalTheory.ArchSch
