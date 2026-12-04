-- Prove2me | solution 1 for Formalism.L2.S.S7.ZsCovSum.FD_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:14:37.784343+00:00
-- url     : https://prove2.me/submissions/9a0c0fbf-8a92-4c8b-9288-06db4f66b128

import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovMeas
import Definitions.hex_c7.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_UnfoldingVolume
import Definitions.hex_8a.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_IwasawaCovolume
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Definitions.hex_4d.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovSum
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_2e.hex_85.Thm_Formalism_L2_S_S7_UnfoldingVolume_Ky_meas
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
  Formalism.MainNotions.LeviCoordinates
open scoped ENNReal Pointwise
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.ZsCovSum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.S.S7.ZsCovSum
theorem _root_.solution (I : AutInst) (ys : Finset I.Gf) (Dy : I.Gf → Set I.Ginf)
    (hD : ∀ y ∈ ys, Formalism.MainNotions.FundamentalDomainUnfolding.IsFundInf I y (Formalism.MainNotions.FundamentalDomainUnfolding.muInf I) (Dy y)) :
    MeasurableSet (UnfoldingVolume.FD I ys Dy) :=
  Finset.measurableSet_biUnion ys fun y hy => (hD y hy).1.prod (UnfoldingVolume.Ky_meas I y)
end Formalism.L2.S.S7.ZsCovSum
