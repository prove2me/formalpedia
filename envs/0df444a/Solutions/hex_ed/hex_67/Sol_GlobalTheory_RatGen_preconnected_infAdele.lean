-- Prove2me | solution 1 for GlobalTheory.RatGen.preconnected_infAdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:29:42.6347+00:00
-- url     : https://prove2.me/submissions/2d94b2da-99a8-4328-8127-dc8284eb28e2

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_a2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealAdelesCmFieldEquivComplexCmType
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_1b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsGenerate
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RatGen
open scoped TensorProduct Matrix ComplexOrder
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RatGen
theorem _root_.solution (F : Type) [Field F] [NumberField F] : PreconnectedSpace (Ainf F) := by
  haveI : ∀ w : InfinitePlace F, PreconnectedSpace w.Completion := fun w => by
    rcases w.isReal_or_isComplex with hw | hw
    · let e := (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm
      exact (e.surjective.connectedSpace e.continuous).toPreconnectedSpace
    · let e := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).symm
      exact (e.surjective.connectedSpace e.continuous).toPreconnectedSpace
  exact inferInstanceAs (PreconnectedSpace (∀ w : InfinitePlace F, w.Completion))
end GlobalTheory.RatGen
