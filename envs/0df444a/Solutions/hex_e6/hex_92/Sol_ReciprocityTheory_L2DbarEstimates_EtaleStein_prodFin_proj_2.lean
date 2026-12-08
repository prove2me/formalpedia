-- Prove2me | solution 2 for ReciprocityTheory.L2DbarEstimates.EtaleStein.prodFin_proj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:16:11.811977+00:00
-- url     : https://prove2.me/submissions/7682461e-36c1-4276-9f4e-9f41c9efecb9

import Definitions.hex_68.hex_e9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_MeasurableSetImageOfIsLocalHomeomorph
import Definitions.hex_d2.hex_fd.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_TsupportDbSubset
import Definitions.hex_ac.hex_b2.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_IsLocalHomeomorphCompFst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates
open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal
noncomputable section
theorem solution {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] (n : ℕ) (X : EtaleStein n M)
    (p : ℕ) : (EtaleStein.prodFin n X p).z = fun q => X.z q.1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
