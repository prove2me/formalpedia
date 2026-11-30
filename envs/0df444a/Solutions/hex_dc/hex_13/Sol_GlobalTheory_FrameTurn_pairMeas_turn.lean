-- Prove2me | solution 1 for GlobalTheory.FrameTurn.pairMeas_turn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:48:11.334362+00:00
-- url     : https://prove2.me/submissions/bc778990-91cf-437a-baea-be40b688c186

import Mathlib
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_38.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormSqLeadMinorTurnP
import Theorems.hex_fb.hex_08.Thm_GlobalTheory_FrameTurn_haarLie_map_cj
import Theorems.hex_24.hex_42.Thm_GlobalTheory_FrameTurn_cj_mem_N
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open Formalism.QuantumDeterminants Formalism.MainNotions.S.ThB MeasureTheory Matrix
noncomputable section
open GlobalTheory GlobalTheory.FrameTurn
variable {k r : ℕ}
namespace GlobalTheory.FrameTurn
theorem _root_.solution (L : LocBessel k r) : pairMeas (turnL L) = (pairMeas L).map (cj4 k r) := by
  have : SFinite L.μN := by unfold LocBessel.μN haarLie; infer_instance
  have := L.hμW.1.1
  have := L.hμW'.1.1
  have hN : (turnL L).μN = L.μN.map (cjE (tor_dT k r).uni) :=
    (haarLie_map_cj (tor_dT k r).uni (fun _ => cj_mem_N (tor_dT k r)) L.κN).symm
  have hm := (cjE (tor_dT k r).uni).measurable
  unfold pairMeas
  rw [hN]
  show ((L.μW.map _).prod _).prod ((L.μW'.map _).prod _) = _
  rw [Measure.map_prod_map _ _ hm hm, Measure.map_prod_map _ _ hm hm,
    Measure.map_prod_map _ _ (hm.prodMap hm) (hm.prodMap hm)]
  rfl
end GlobalTheory.FrameTurn
