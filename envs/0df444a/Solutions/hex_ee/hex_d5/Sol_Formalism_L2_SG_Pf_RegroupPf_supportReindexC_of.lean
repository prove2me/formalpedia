-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RegroupPf.supportReindexC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:23:50.998911+00:00
-- url     : https://prove2.me/submissions/9b1e6a36-ad2e-4788-85c6-9dce9d3b18e8

import Definitions.hex_f4.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DoubleCosetSingleUnfolding
import Definitions.hex_61.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfUnfold
import Definitions.hex_ba.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPf
import Theorems.hex_3b.hex_0b.Thm_Formalism_L2_SG_Pf_RegroupPf_supportReindex_of
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
namespace Formalism.L2.SG.Pf.RegroupPf
theorem _root_.solution (h1 : ColUniqC) (h2 : ColCoverC) : SupportReindexC := by
  unfold SupportReindexC
  intro D X Y u u' hH
  have hH' := hH
  obtain ⟨-, -, hF', -, hI', -, -, -, -, -⟩ := hH'
  obtain ⟨-, Ω₀, a, hc, -, hT⟩ := hF'
  exact supportReindex_of (Y.cs u) (Y.cs u') Y.hK (Y.Dt u') (Y.reps u')
    (fun T' => ((hT T').1 Ω₀ hc subset_rfl).2.1)
    (fun T' => (hI' T' (Y.Dt u') (Y.reps u')).1) (h1 D X Y u u' hH) (h2 D X Y u u' hH)
end Formalism.L2.SG.Pf.RegroupPf
