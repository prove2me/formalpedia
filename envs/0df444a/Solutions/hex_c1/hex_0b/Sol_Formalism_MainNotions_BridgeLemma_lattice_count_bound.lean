-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.lattice_count_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:56:15.072213+00:00
-- url     : https://prove2.me/submissions/719e3676-3ddb-4aff-88d9-b6d4f4c3304a

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_3c.hex_b1.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_IdealsOfNormEqIndexSet
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Theorems.hex_b0.hex_1f.Thm_Formalism_MainNotions_BridgeLemma_sublattice_count_polynomial_bound
import Theorems.hex_9f.hex_4b.Thm_Formalism_MainNotions_BridgeLemma_submodule_automorphism_count_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (CH C : ℝ) (hC : 1 ≤ C) : VanishingOnXAndXPlusMass.Conclusion5 D large₂ CH C := by
  unfold Formalism.MainNotions.VanishingOnXAndXPlusMass.Conclusion5 Formalism.MainNotions.S.UnitaryVolumeMass.SubmoduleIndexCount
  refine ⟨?_, ?_⟩
  · intro P _ _ _ _ hr j hj
    exact sublattice_count_polynomial_bound D P hr j hj
  · intro A _ _ _ e hs hH
    exact submodule_automorphism_count_bound _ A e hs _ C hC hH
end Formalism.MainNotions.BridgeLemma
