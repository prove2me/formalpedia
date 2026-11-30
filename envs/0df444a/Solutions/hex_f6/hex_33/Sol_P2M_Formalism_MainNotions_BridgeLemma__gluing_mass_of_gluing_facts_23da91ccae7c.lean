-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_gluing_facts_23da91ccae7c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:52:57.995453+00:00
-- url     : https://prove2.me/submissions/11cad096-e9f2-4253-8eb5-3d82633d8dbe

import Definitions.hex_84.hex_e2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_CardOrbitMulCardStabilizer
import Definitions.hex_7b.hex_a6.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_LatLiftIndep
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_16.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfGluingFacts
import Theorems.hex_7b.hex_45.Thm_P2M_Formalism_MainNotions_BridgeLemma__fibres_of_gluing_facts_80144eda4140
import Theorems.hex_80.hex_2d.Thm_P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_fibre_structure_db01154265b1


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
open Classical
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (D : D7) (u : D.what₂.Word) (hpos : IsPosDef (D.sp.X 0).hT)
    (hlat : ForPrimeFlagLattice D u fun F0 Λ => Submodule.IsLattice D.host.E (L0X D Λ (lf D F0)))
    (h1 : LatticeClassesIff D u) (h2 : CardAutEqCardIsometryStabilizer D u) (h3 : IsometriesTransportLattices D u) (h4 : GluingCount D u)
    (h5 : OrthLatticesOneGenus D u) : WordRowsGluing D u :=
  gluing_mass_of_fibre_structure D u hpos hlat (fibres_of_gluing_facts D u hpos h1 h2 h3 h4 h5)
end Formalism.MainNotions.BridgeLemma₂
