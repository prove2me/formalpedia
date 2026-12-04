-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.volume_mass_of_low_ranks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:30:07.655026+00:00
-- url     : https://prove2.me/submissions/dd876043-34dd-44ac-b959-e97ac6f1f62f

import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_7a.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassZero
import Theorems.hex_5c.hex_9e.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_classItemsAt_zero
import Theorems.hex_34.hex_f1.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_volume_mass_of_items


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution (D : D7) (hT : VolTie D) (hV : VolRatioTrue D) (hI1 : ClassItemsAt D 1)
    (hI2 : ClassItemsAt D 2) : VolumeEqMass₂ D :=
  volume_mass_of_items D hT hV (classItemsAt_zero D) hI1 hI2
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
