-- Prove2me | solution 1 for DiscreteGroups.sglob.LConvU.diagPow_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:35:08.711148+00:00
-- url     : https://prove2.me/submissions/58782572-a263-427f-b758-a24dc5b8ccfd

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_70.hex_c8.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnifA
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_b8.hex_1e.Def_GroundTheory_AutomorphicForms_Cartan
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
import Definitions.hex_38.hex_5d.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnifB
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvU
open GroundTheory.Automorphic GroundTheory.Automorphic.Cartan
  GroundTheory.Automorphic.Parabolic ValuativeRel Matrix
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace DiscreteGroups.sglob.LConvU
theorem _root_.solution (μ ν : Fin n → ℤ) : diagPow F n (μ + ν) = diagPow F n μ * diagPow F n ν := by
  refine Units.ext ?_
  rw [Units.val_mul, coe_diagPow, coe_diagPow, coe_diagPow, diagonal_mul_diagonal]
  congr 1
  funext i
  rw [Pi.add_apply, zpow_add₀ (GroundTheory.Automorphic.Cartan.uniformizer_ne_zero F)]
end DiscreteGroups.sglob.LConvU
