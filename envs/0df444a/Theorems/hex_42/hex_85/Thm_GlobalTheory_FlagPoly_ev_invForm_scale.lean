-- Prove2me | Theorems.hex_42.hex_85.Thm_GlobalTheory_FlagPoly_ev_invForm_scale
-- name    : GlobalTheory.FlagPoly.ev_invForm_scale
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:39:46.400478+00:00
-- url     : https://prove2.me/theorems/428515bf-38f7-4879-b8fd-3bccf9d53f9e
-- title:
--   Flag Poly: ev inv Form scale
-- statement:
--   The Flag Poly construction uses the ev inv Form scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApproximationByDiscriminantMultiple.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApproximationByDiscriminantMultiple.lean#L14-L19

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_27.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqDiscriminantMultipleStatement
import Definitions.hex_7d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetricDiscriminantInvariantStatement
import Definitions.hex_f3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallOnWallsNearDiscriminantStatement
import Definitions.hex_b4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominantStatement
import Definitions.hex_5d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproximationByDiscriminantMultiple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly

theorem GlobalTheory.FlagPoly.ev_invForm_scale {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (j : ℕ) (al be : ι → ℝ) (k : ℝ)
    (lam : ι → Fin N → ℝ) :
    ev lam (invForm j (fun τ => k * al τ) (fun τ => k * be τ)) = k * ev lam (invForm j al be) := by sorry
