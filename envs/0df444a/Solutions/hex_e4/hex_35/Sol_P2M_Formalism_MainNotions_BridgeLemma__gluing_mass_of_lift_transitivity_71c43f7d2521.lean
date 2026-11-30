-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_lift_transitivity_71c43f7d2521
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:12:05.775499+00:00
-- url     : https://prove2.me/submissions/b9564d40-5329-481a-a597-7ff995828e70

import Definitions.hex_a7.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FlagStabilizerMemIsotropic
import Definitions.hex_05.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_AutomorphismsOfLiftTransitivity
import Theorems.hex_66.hex_a9.Thm_P2M_Formalism_MainNotions_BridgeLemma__automorphisms_of_lift_transitivity_ac3a45c26c01
import Theorems.hex_be.hex_14.Thm_P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_iso_aut_count_genus_59ad9777578d
import Theorems.hex_31.hex_0c.Thm_P2M_Formalism_MainNotions_BridgeLemma__lattice_classes_of_lift_transitivity_5615c742e823


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hpos : IsPosDef (D.sp.X 0).hT)
    (hlat : ForPrimeFlagLattice D u fun F0 Λ => Submodule.IsLattice D.host.E (L0X D Λ (lf D F0)))
    (hL : LiftsConjugateUnderStabilizer D u) (h4 : GluingCount D u) (h5 : OrthLatticesOneGenus D u) : WordRowsGluing D u :=
  gluing_mass_of_iso_aut_count_genus D u hpos hlat (lattice_classes_of_lift_transitivity D u hL) (automorphisms_of_lift_transitivity D u hL) h4 h5
end Formalism.MainNotions.BridgeLemma₂
