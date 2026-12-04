-- Prove2me | Theorems.hex_35.hex_84.Thm_PositivityTheory_jumpWindows_CornerGLContinuity_locGL_mul_comm
-- name    : PositivityTheory.jumpWindows.CornerGLContinuity.locGL_mul_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:21:35.259125+00:00
-- url     : https://prove2.me/theorems/3584b45c-288c-5707-9a2b-9720808d790f
-- title:
--   Corner GLContinuity: loc GL mul comm
-- statement:
--   The Corner GLContinuity construction uses the loc GL mul comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/CornerGLContinuity.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/CornerGLContinuity.lean#L38-L45

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_87.hex_0b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_CornerGLContinuity
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.CornerGLContinuity
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem PositivityTheory.jumpWindows.CornerGLContinuity.locGL_mul_comm {v : Pl E} (h : GL (Fin a) (v.adicCompletion E)) {k : GL (Fin a) (Af E)}
    (hk : GeneralLinearGroup.map (pLoc E v) k = 1) : locGL E a v h * k = k * locGL E a v h := by sorry
