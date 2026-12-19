-- Prove2me | solution 1 for GlobalTheory.RgGu.Unl.lUnlinkedIrr_pole
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T08:00:31.964236+00:00
-- url     : https://prove2.me/submissions/ca79a4ce-770f-4a26-a44d-b6cdd899263f

import Mathlib
import Definitions.hex_c7.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_UnlinkedIrreducibility_LUnlinkedIrrOfHeredity
import Definitions.hex_f3.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_CuspPairIrr
import Definitions.hex_85.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentJacquetAll
import Definitions.hex_f5.hex_9f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GeometricSplitting_Imports
import Definitions.hex_1d.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_UnlinkedIrreducibility_LUnlinkedCommPole
import Theorems.hex_c1.hex_02.Thm_GlobalTheory_CompanionTheory_SegCoarse_lSegJacquet
import Theorems.hex_d6.hex_88.Thm_GlobalTheory_RgGu_Unl_lUnlinkedIrr_nu
import Theorems.hex_f7.hex_0b.Thm_GlobalTheory_RgGu_irreducibleAdmissibleGL
import Theorems.hex_3e.hex_bb.Thm_PositivityTheory_Geo_geometricLemmaFiltration
import Theorems.hex_c9.hex_0a.Thm_PositivityTheory_RgGu_NR_nuPair
import Theorems.hex_58.hex_db.Thm_PositivityTheory_Tls2_BZGL_irreducibleAdmissibleGL_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RgGu GlobalTheory.RgGu.Unl
namespace GlobalTheory.RgGu.Unl
theorem _root_.solution (hZ : GlobalTheory.Published.SegmentRepresentation) :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
      GlobalTheory.BZSeg.LUnlinkedIrr k := by
  intro k _ _ _ _
  have hA : GlobalTheory.Published.IrreducibleAdmissibleGL := by
    first
    | exact PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top
    | exact PositivityTheory.Exh.irreducibleAdmissibleGL
    | exact GlobalTheory.RgGu.irreducibleAdmissibleGL
  exact lUnlinkedIrr_nu k (GlobalTheory.CompanionTheory.SegCoarse.lSegJacquet hA hZ)
    PositivityTheory.Geo.geometricLemmaFiltration (PositivityTheory.RgGu.NR.nuPair k)
end GlobalTheory.RgGu.Unl
