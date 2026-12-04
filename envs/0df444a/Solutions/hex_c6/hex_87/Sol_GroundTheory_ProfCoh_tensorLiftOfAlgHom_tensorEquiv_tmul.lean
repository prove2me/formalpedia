-- Prove2me | solution 1 for GroundTheory.ProfCoh.tensorLiftOfAlgHom_tensorEquiv_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:45.344567+00:00
-- url     : https://prove2.me/submissions/4286819c-ef5b-4950-803d-8d60ebda137a

import Mathlib
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
import Definitions.hex_f7.hex_d2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_IsScalarTowerFiniteSubfieldAlgebraicClosure
import Definitions.hex_5b.hex_10.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangePlaces
import Theorems.hex_56.hex_cc.Thm_GroundTheory_ProfCoh_tensorLiftOfAlgHom_tensorEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.SemiLocal
open scoped TensorProduct
universe u
noncomputable section
variable {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {v : HeightOneSpectrum (𝓞 F)}
variable (j : L →ₐ[F] AlgebraicClosure (v.adicCompletion F))
namespace GroundTheory.ProfCoh
theorem _root_.solution (a : v.adicCompletion F) (x : L) :
    tensorLiftOfAlgHom j (tensorEquiv L v (a ⊗ₜ x)) =
      algebraMap (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F)) a * j x := by
  rw [tensorLiftOfAlgHom_tensorEquiv, Algebra.TensorProduct.lift_tmul]
  rfl
end GroundTheory.ProfCoh
