-- Prove2me | solution 1 for Formalism.MainNotions.N.K.TBa.ytRep_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:53:17.147759+00:00
-- url     : https://prove2.me/submissions/6fc32f15-0a11-41e6-8776-80824e8a35ac

import Definitions.hex_1e.hex_33.Def_Formalism_AdmissibleDesigns_ContOfInjY
import Definitions.hex_f5.hex_13.Def_Formalism_AdmissibleDesigns_YtRepZero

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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBa
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.K.TB Formalism.MainNotions.N.KHf
variable {O : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
  {A T' GG : Type} [Ring A] [Algebra O A] [CommRing T'] [Algebra T' A] [Group GG]
  (r : GG →* A) (χ : GG →* T'ˣ) (E : A)
namespace Formalism.MainNotions.N.K.TBa
theorem _root_.solution (g : GG) (y : ↥(Ymod r χ E)) : ytRep O r χ E g (y, 0) = (uElt r χ g • y, 0) :=
  Prod.ext (by
    show uElt r χ g • y + (0 : O) • yY r χ E g = _
    rw [zero_smul, add_zero]) rfl
end Formalism.MainNotions.N.K.TBa
