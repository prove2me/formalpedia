-- Prove2me | solution 1 for GroundTheory.ProfCoh.finiteDimensional_adicCompletion_of_placesOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:30.86324+00:00
-- url     : https://prove2.me/submissions/59883dd6-4933-4727-ac6d-8144343c5b6b

import Mathlib
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
import Definitions.hex_f7.hex_d2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_IsScalarTowerFiniteSubfieldAlgebraicClosure
import Definitions.hex_5b.hex_10.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangePlaces
import Theorems.hex_12.hex_03.Thm_GroundTheory_Global_SemiLocal_finrank_eq_ramificationIdx_mul_inertiaDeg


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
theorem _root_.solution (w : PlacesOver L v) :
    FiniteDimensional (v.adicCompletion F) (w.1.adicCompletion L) :=
  Module.finite_of_finrank_pos (by
    rw [finrank_eq_ramificationIdx_mul_inertiaDeg]
    exact Nat.mul_pos (Ideal.ramificationIdx_pos w.1.asIdeal (𝓞 F))
      (Ideal.inertiaDeg_pos w.1.asIdeal (𝓞 F)))
end GroundTheory.ProfCoh
