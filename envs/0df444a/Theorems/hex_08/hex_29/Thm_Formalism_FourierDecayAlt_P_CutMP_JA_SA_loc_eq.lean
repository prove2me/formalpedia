-- Prove2me | Theorems.hex_08.hex_29.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_loc_eq
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.loc_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:34:06.655577+00:00
-- url     : https://prove2.me/theorems/08291eda-cd52-5c81-9690-39ace64ec837
-- title:
--   SA: loc eq
-- statement:
--   The SA construction uses the loc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpModelAdj.lean#L312-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpModelAdj.lean#L312-L318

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
open Formalism.FourierDecayAlt.P.MAx2.Adj
variable {r : ℕ} {TT : ℝ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.loc_eq {X : Module.End ℂ (SmQ r TT)} (hX : IsLoc X) {u u' : SmQ r TT} {V : Set (E r)} (hV : IsOpen V)
    (h : ∀ q : Qp r TT, q.1 ∈ V → (u : Qp r TT → ℂ) q = (u' : Qp r TT → ℂ) q) :
    ∀ q : Qp r TT, q.1 ∈ V → ((X u : SmQ r TT) : Qp r TT → ℂ) q = ((X u' : SmQ r TT) : Qp r TT → ℂ) q := by sorry
