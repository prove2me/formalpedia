-- Prove2me | solution 1 for Formalism.MainNotions.N.K.length_le_of_injTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:38:59.913215+00:00
-- url     : https://prove2.me/submissions/114fa920-1756-4552-8057-4d0ca0fa5415

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Finset
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {A T' G : Type} [Ring A] [Algebra O A] [CommRing T'] [Algebra T' A] [Group G] [TopologicalSpace G]
namespace Formalism.MainNotions.N.K
theorem _root_.solution {H H' : Type} [AddCommGroup H] [Module O H] [AddCommGroup H'] [Module O H']
    {S : Submodule O H} {S' : Submodule O H'} (h : InjTie S S') :
    Module.length O ↥S ≤ Module.length O ↥S' := by
  obtain ⟨f, hf⟩ := h
  exact Module.length_le_of_injective f hf
end Formalism.MainNotions.N.K
