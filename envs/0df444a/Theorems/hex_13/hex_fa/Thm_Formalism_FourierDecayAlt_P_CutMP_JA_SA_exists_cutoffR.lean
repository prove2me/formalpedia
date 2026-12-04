-- Prove2me | Theorems.hex_13.hex_fa.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_exists_cutoffR
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.exists_cutoffR
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:34:09.951996+00:00
-- url     : https://prove2.me/theorems/13fa40c1-fbc3-58fb-96c3-6c8fc421634e
-- title:
--   SA: exists cutoff R
-- statement:
--   The SA construction uses the exists cutoff R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpModelAdj.lean#L234-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpModelAdj.lean#L234-L277

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_0b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAIsAdj
import Definitions.hex_a0.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpModelAdj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
noncomputable section
variable {r : ℕ} {TT : ℝ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.exists_cutoffR {K : Set (E r)} (hK : IsCompact K) (hKQ : K ⊆ Qset r TT) :
    ∃ (f : E r → ℝ) (V W : Set (E r)), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ IsOpen V ∧ K ⊆ V ∧
      (∀ y ∈ V, f y = 1) ∧ IsCompact W ∧ W ⊆ Qset r TT ∧ ∀ y, y ∉ W → f y = 0 := by sorry
