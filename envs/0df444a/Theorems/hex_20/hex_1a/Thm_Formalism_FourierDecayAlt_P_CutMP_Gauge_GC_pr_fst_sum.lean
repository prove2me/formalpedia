-- Prove2me | Theorems.hex_20.hex_1a.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_pr_fst_sum
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.pr_fst_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:42:26.64657+00:00
-- url     : https://prove2.me/theorems/201a5863-ef7a-5596-a078-547d670363e0
-- title:
--   GC: pr fst sum
-- statement:
--   The GC construction uses the pr fst sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCRefTraceCut.lean#L102-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCRefTraceCut.lean#L102-L103

import Definitions.hex_8f.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCTheta
import Definitions.hex_24.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheSectionStab
import Definitions.hex_b8.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLocal
import Definitions.hex_04.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCRefTraceCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.pr_fst_sum {V : Type*} [AddCommGroup V] [Module ℂ V] (s : Finset ℕ) (f : ℕ → Q.Pr V) :
    (∑ j ∈ s, f j).1 = ∑ j ∈ s, (f j).1 := by sorry
