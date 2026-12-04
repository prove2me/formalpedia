-- Prove2me | solution 1 for PositivityTheory.JsR.localSpread_of_localExpBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:03:36.590479+00:00
-- url     : https://prove2.me/submissions/13ebd3ab-9820-46b7-b4a3-f6e5ebebae62

import Definitions.hex_6e.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_Development
import Definitions.hex_09.hex_fe.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_AddOneLeOfPrecedes
import Definitions.hex_e8.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LanglandsQuotientOfSpehTypeProductIsL
import Definitions.hex_6a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProductsStatement
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLe
import Definitions.hex_4b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenericUnitaryDualGl
import Definitions.hex_90.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSqIntCoeffOfIsSquareIntegrable
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_7e.hex_32.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_RamifiedExponentBounds_LocalSpreadOfLocalExpBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open PositivityTheory PositivityTheory.JsR
namespace PositivityTheory.JsR
theorem _root_.solution (H : LocalExpBound) : LocalSpread := by
  intro k _ _ _ _ _ N V _ _ π hs hi hu hg
  obtain ⟨h, δ, Δ, s, hΔ, hc, hb, hd, e⟩ := H k N V π hs hi hu hg
  refine ⟨h, δ, Δ, s, hΔ, hc, fun j j' => ?_, hd, e⟩
  have h1 := abs_lt.1 (hb j)
  have h2 := abs_lt.1 (hb j')
  linarith [h1.1, h2.2]
end PositivityTheory.JsR
