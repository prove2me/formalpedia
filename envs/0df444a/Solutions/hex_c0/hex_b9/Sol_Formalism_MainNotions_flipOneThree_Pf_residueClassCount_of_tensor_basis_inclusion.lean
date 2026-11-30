-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.residueClassCount_of_tensor_basis_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:45:15.968139+00:00
-- url     : https://prove2.me/submissions/9d616aff-b17f-4383-a384-54520381609e

import Definitions.hex_46.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeLatRS
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Theorems.hex_09.hex_33.Thm_Formalism_MainNotions_flipOneThree_Pf_restOrdBound
import Theorems.hex_cb.hex_dd.Thm_Formalism_MainNotions_flipOneThree_Pf_tensor_bound_of_order_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hTen : RestTensor) (hD3 : DualHeightBasis) (hIncl : DualHeightInclusion) : ResidueClassCount :=
  tensor_bound_of_order_bound hTen restOrdBound hD3 hIncl
end Formalism.MainNotions.flipOneThree.Pf
