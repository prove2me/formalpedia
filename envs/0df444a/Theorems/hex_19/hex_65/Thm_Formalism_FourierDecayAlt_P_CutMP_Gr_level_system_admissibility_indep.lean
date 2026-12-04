-- Prove2me | Theorems.hex_19.hex_65.Thm_Formalism_FourierDecayAlt_P_CutMP_Gr_level_system_admissibility_indep
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gr.level_system_admissibility_indep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:18:09.609202+00:00
-- url     : https://prove2.me/theorems/1965f7cc-72c2-5d1b-a614-41641740f552
-- title:
--   Gr: level system admissibility indep
-- statement:
--   The Gr construction uses the level system admissibility indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGraded.lean#L160-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGraded.lean#L160-L165

import Definitions.hex_32.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutRegFFName
import Definitions.hex_b8.hex_36.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGraded
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory NumberField
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gr
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.Gr.level_system_admissibility_indep (P : M.Par) (l : ℕ) (L : R.LevelData (MA.A P (MA.DQ P)) P.r)
    (j j' : M.Ty P → MA.SmQ P.r P.TT) (lam : Fin (P.k + 2 * P.r + 1) → ℝ) (α β Lb : ℝ) (c : LE.Cut) (N : ℕ)
    (w : List (Bool × ℝ)) :
    ((MA.sysQ P l L j lam α β Lb c N).admitted w ↔ (MA.sysQ P l L j' lam α β Lb c N).admitted w) ∧
      (MA.sysQ P l L j lam α β Lb c N).size w = (MA.sysQ P l L j' lam α β Lb c N).size w := by sorry
