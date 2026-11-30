-- Prove2me | Theorems.hex_38.hex_e5.Thm_GlobalTheory_FlagPoly_rename_perm_invForm
-- name    : GlobalTheory.FlagPoly.rename_perm_invForm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:15:13.087006+00:00
-- url     : https://prove2.me/theorems/38e50598-15e0-4dc8-b755-7ee19fadfb1b
-- title:
--   Flag Poly: rename perm inv Form
-- statement:
--   The Flag Poly construction uses the rename perm inv Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqualCoeffsOfSymmetric.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqualCoeffsOfSymmetric.lean#L10-L17

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_1a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualCoeffsOfSymmetric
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

theorem GlobalTheory.FlagPoly.rename_perm_invForm {ι : Type} [Fintype ι] (N j : ℕ) (σ : ι ≃ ι) (al be : ι → ℝ) :
    rename (fun x : ι × Fin N => (σ x.1, x.2)) (invForm (N := N) j al be)
      = invForm j (fun τ => al (σ.symm τ)) (fun τ => be (σ.symm τ)) := by sorry
