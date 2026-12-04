-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_placeOfAlgHom_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:41:48.227502+00:00
-- url     : https://prove2.me/submissions/c21f4418-68a6-4fbd-b25d-c0f1a14dbedf

import Mathlib
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
import Definitions.hex_f7.hex_d2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_IsScalarTowerFiniteSubfieldAlgebraicClosure
import Definitions.hex_5b.hex_10.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangePlaces
import Theorems.hex_f4.hex_0f.Thm_GroundTheory_ProfCoh_eq_placeOfAlgHom
import Theorems.hex_dd.hex_60.Thm_GroundTheory_ProfCoh_finiteDimensional_adicCompletion_of_placesOver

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
    ∃ j : L →ₐ[F] AlgebraicClosure (v.adicCompletion F), placeOfAlgHom j = w := by
  have := finiteDimensional_adicCompletion_of_placesOver w
  let c : w.1.adicCompletion L →ₐ[v.adicCompletion F] AlgebraicClosure (v.adicCompletion F) :=
    IsAlgClosed.lift
  let j : L →ₐ[F] AlgebraicClosure (v.adicCompletion F) :=
    (c.restrictScalars F).comp (IsScalarTower.toAlgHom F L (w.1.adicCompletion L))
  exact ⟨j, (eq_placeOfAlgHom j c fun _ => rfl).symm⟩
end GroundTheory.ProfCoh
