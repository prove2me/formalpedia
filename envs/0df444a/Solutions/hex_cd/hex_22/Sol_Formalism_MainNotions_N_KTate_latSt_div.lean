-- Prove2me | solution 1 for Formalism.MainNotions.N.KTate.latSt_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:48:34.197321+00:00
-- url     : https://prove2.me/submissions/0e2492ef-48cc-45d3-a0e1-c4209b1b0dc2

import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
import Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Definitions.hex_32.hex_49.Def_Formalism_AdmissibleDesigns_MemIntegralSpanIffImage
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open Classical Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.NG
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KTate
open Formalism.MainNotions.N.KHf
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL OL : Type} [Field Qp] [Field LL] [Algebra Qp LL]
  [CommRing OL] [IsDomain OL] [Algebra OL LL] [TopologicalSpace LL] (A : GRep G Qp LL OL)
  {n : Type} [Fintype n] (b : Basis n LL A.V)
namespace Formalism.MainNotions.N.KTate
theorem _root_.solution [CompactSpace G] [IsNoetherianRing OL] [IsPrincipalIdealRing OL] [IsTopologicalRing LL]
    (hO : IsOpen (Set.range (algebraMap OL LL))) [IsFractionRing OL LL] : DivT A (latSt A b hO).T := fun v => by
  obtain ⟨a, ha, h⟩ := integral_span_divisible A b v
  exact ⟨a, ha, integral_span_le_stable A b h⟩
end Formalism.MainNotions.N.KTate
