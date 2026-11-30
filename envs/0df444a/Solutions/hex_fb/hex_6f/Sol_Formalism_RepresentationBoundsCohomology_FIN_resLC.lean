-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.FIN.resLC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:15:19.713476+00:00
-- url     : https://prove2.me/submissions/395f6e21-a175-4f2a-b532-22eaa6a98aef

import Definitions.hex_ba.hex_d1.Def_Formalism_WachLatticeTwists_RealClassMaps_StatClassMapReal
import Definitions.hex_c3.hex_0d.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_ClsRowVOfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (GK PadicCoeff FracTop IsCyc IsCycOn IsFGTop cupFG toH1Cocycles traceH1 transportCocycles)
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.FIN
namespace Formalism.RepresentationBoundsCohomology.FIN
theorem _root_.solution : StatResLC := by
  intro O G M _ _ _ _ _ ρ Dw
  rintro _ ⟨c, hc, rfl⟩
  have hc' : IsLocallyConstant (c : G → M) := hc
  refine ⟨restrictCocycles1 ρ Dw c, ?_, rfl⟩
  exact hc'.comp_continuous continuous_subtype_val
end Formalism.RepresentationBoundsCohomology.FIN
