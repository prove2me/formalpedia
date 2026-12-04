-- Prove2me | solution 1 for CompanionTheory.jumpWindows.Rt_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:10:30.550039+00:00
-- url     : https://prove2.me/submissions/39c15cf7-edb1-44e6-8607-cf44d6f8f59e

import Definitions.hex_68.hex_8f.Def_CompanionTheory_AutomorphicTheory_SegmentRepresentations_RapidDecayFamilies_MirabolicColumnBlock
import Definitions.hex_a5.hex_80.Def_P2M_Def_CompanionTheory_AutomorphicTheory_SegmentRepresentations_JacquetShalikaBounds_lift_levelP_alt__1bfd2b3b745bef4e
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_b8.hex_d9.Def_CompanionTheory_AutomorphicTheory_SegmentRepresentations_RapidDecayFamilies_WhittakerVanishingImpliesZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open CompanionTheory CompanionTheory.jumpWindows
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace CompanionTheory.jumpWindows
theorem _root_.solution (h g : GA E a) (φ : XB E a) : Rt E a h φ g = φ (g * h) := rfl
end CompanionTheory.jumpWindows
