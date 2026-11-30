-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_isIso___of_isZero_5ab139153291
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:58:31.000751+00:00
-- url     : https://prove2.me/submissions/24635729-201f-4d35-9271-3f6eab3d02b0

import Mathlib
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_7f.hex_41.Def_GroundTheory_ProfiniteCohomology_CoinducedModules_CohomologyCoindCokernelIsoHom
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Theorems.hex_33.hex_0b.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__5de6903b6f2d
import Theorems.hex_f7.hex_89.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__fb61531df879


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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {X : ShortComplex (Rep.{u} k G)} [IsDiscreteRep X.X₁] [IsDiscreteRep X.X₂]
  [IsDiscreteRep X.X₃]
namespace GroundTheory.ProfCoh
theorem _root_.solution (hX : X.ShortExact) (n : ℕ) (h₁ : IsZero (cohomology X.X₂ (n + 1)))
    (h₂ : IsZero (cohomology X.X₂ (n + 1 + 1))) : IsIso (δ hX (n + 1) (n + 1 + 1) rfl) := by
  have hm : Mono (δ hX (n + 1) (n + 1 + 1) rfl) :=
    (cohomology_exact₃ hX (n + 1) (n + 1 + 1) rfl).mono_g (h₁.eq_of_src _ _)
  have he : Epi (δ hX (n + 1) (n + 1 + 1) rfl) :=
    (cohomology_exact₁ hX (n + 1) (n + 1 + 1) rfl).epi_f (h₂.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _
end GroundTheory.ProfCoh
