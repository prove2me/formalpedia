-- Prove2me | Theorems.hex_2e.hex_54.Thm_Formalism_FourierDecayAlt_P_PositiveSemidefinitePullback_sum_ind_Xs
-- name    : Formalism.FourierDecayAlt.P.PositiveSemidefinitePullback.sum_ind_Xs
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:35:43.082796+00:00
-- url     : https://prove2.me/theorems/2e54c06f-ba6f-48d6-a4e1-e5c0b6e568db
-- title:
--   Positive Semidefinite Pullback: sum ind Xs
-- statement:
--   The Positive Semidefinite Pullback construction uses the sum ind Xs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveSemidefinitePullback.lean#L69-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveSemidefinitePullback.lean#L69-L85

import Mathlib
import Definitions.hex_31.hex_97.Def_Formalism_HermitianCurvature_StatementTB
import Definitions.hex_b1.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveSemidefinitePullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PositiveSemidefinitePullback
open Finset Matrix Formalism.FourierDecayAlt.TB Formalism.FourierDecayAlt.TB.Data
open scoped ComplexOrder
noncomputable section
open Classical
variable {E W : Type} [Field E]

theorem Formalism.FourierDecayAlt.P.PositiveSemidefinitePullback.sum_ind_Xs (T : Tower E) {i : ℕ} (hi : 1 ≤ i) :
    ∑ s ∈ Icc 1 i, ind (T.X i) (Xs T i s) = ind (T.X i) (T.X i) := by sorry
