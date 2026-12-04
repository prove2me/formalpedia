-- Prove2me | solution 1 for GroundTheory.ProfCoh.cochainOf_cocyclesOneOfHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:09:05.879391+00:00
-- url     : https://prove2.me/submissions/a375e6a7-8c71-4f3d-801d-90f0d8f73525

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (A : Rep.{u} k G) [IsDiscreteRep A]
    (hA : ∀ (g : G) (a : A), A.ρ g a = a) (f : G → A) (hf : IsLocallyConstant f)
    (hmul : ∀ g h : G, f (g * h) = f g + f h) (v : Fin 1 → G) :
    cochainOf A (cocycleι A 1 (cocyclesOneOfHom A hA f hf hmul)) v = f (v 0) := by
  have e : cocycleι A 1 (cocyclesOneOfHom A hA f hf hmul) =
      mkCochain A (fun v : Fin 1 → G => f (v 0)) (hf.comp_continuous (continuous_apply 0)) :=
    (cochainsComplex A).i_cyclesMk _ _ _ _
  rw [e, cochainOf_mkCochain]
end GroundTheory.ProfCoh
