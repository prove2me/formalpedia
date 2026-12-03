-- Prove2me | solution 1 for Formalism.MainNotions.N.K.inc_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:37:01.103564+00:00
-- url     : https://prove2.me/submissions/6bfd8c35-0d4d-4eda-bb74-1cbfd2dc4fa4

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.SF
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {A : Type} [Ring A] [Algebra O A]
  {n : Type} [Fintype n] [DecidableEq n] {T' G : Type} [CommRing T'] [Algebra T' A] [Group G]
namespace Formalism.MainNotions.N.K
theorem _root_.solution (r : G →* A) (χ : G →* T'ˣ) (e₁ : A) (ε : G →* Oˣ) (g : G) (b : FirstSummandSubmodule O e₁) :
    (FirstSummandSubmodule O e₁).subtype (firstSummandRep O r χ e₁ ε g b) =
      ((ε g : Oˣ) : O) • (((χ g : T'ˣ) : T') • ((FirstSummandSubmodule O e₁).subtype b * r g⁻¹)) := rfl
end Formalism.MainNotions.N.K
