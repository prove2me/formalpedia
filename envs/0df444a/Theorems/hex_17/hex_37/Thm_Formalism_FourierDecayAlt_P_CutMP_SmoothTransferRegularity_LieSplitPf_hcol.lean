-- Prove2me | Theorems.hex_17.hex_37.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_LieSplitPf_hcol
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf.hcol
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:25:12.190144+00:00
-- url     : https://prove2.me/theorems/17374f54-16d1-5f47-a68f-63e56afddf63
-- title:
--   Lie Split Pf: hcol
-- statement:
--   The Lie Split Pf construction uses the hcol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StabilizerFixesTailCoords.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StabilizerFixesTailCoords.lean#L65-L70

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Definitions.hex_dd.hex_22.Def_Formalism_PeriodIntegrals_ContinuousExpLie
import Definitions.hex_8f.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFixesTailCoords
import Theorems.hex_2e.hex_34.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_hcol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf.hcol {z : Fin (2 * r + k + 1) → ℂ} {h : PI.Mx k r} (hh : h ∈ Formalism.QuantumDeterminants.UWset k r z)
    (i l : Fin (2 * r + k + 1)) (hl : l.val < r) : h i l = if i = l then 1 else 0 := by sorry
