-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClosedKudlaFamilyStandardLattice.packet_statement_of_independence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T20:37:48.831941+00:00
-- url     : https://prove2.me/submissions/9651b4db-fbb8-45ff-bb90-0f4d7fdda38c

import Definitions.hex_73.hex_e5.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PacketStatementOfGenusClasses
import Definitions.hex_b1.hex_6a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryClassMassHermitian
import Definitions.hex_82.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PacketStatementOfIndependence
import Theorems.hex_40.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_classMass_of_D7
import Theorems.hex_30.hex_5a.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ClosedKudlaFamilyStandardLattice_packet_statement_of_named
import Theorems.hex_f5.hex_f9.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ClosedKudlaFamilyStandardLattice_rowRec_of_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClosedKudlaFamilyStandardLattice
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.StandardLattice Formalism.L2.GlobalTheoryTheory.ConcTop
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClosedKudlaFamilyStandardLattice
theorem _root_.solution (𝒞 : FamClass) (C3 : ℝ) (hC3 : 1 ≤ C3)
    (hR : RowReal 𝒞)
    (hW : WeilSiegelCM)
    (hV : RowRec 𝒞 VolSigIndep)
    (hHC : RowRec 𝒞 HCFormalDegree)
    (hL : RowRec 𝒞 LandherrSig)
    (hG : RowRec 𝒞 GenusMassStd)
    (hN : RowCount 𝒞) : ClosedKudlaFamilyStandardLattice 𝒞 C3 :=
  packet_statement_of_named 𝒞 C3 hC3 hR hW hV (rowRec_of_all Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.classMass_of_D7 hR) hHC hL hG hN
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClosedKudlaFamilyStandardLattice
