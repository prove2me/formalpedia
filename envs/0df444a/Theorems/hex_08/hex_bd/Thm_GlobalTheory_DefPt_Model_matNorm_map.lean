-- Prove2me | Theorems.hex_08.hex_bd.Thm_GlobalTheory_DefPt_Model_matNorm_map
-- name    : GlobalTheory.DefPt.Model.matNorm_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:27:26.638924+00:00
-- url     : https://prove2.me/theorems/08bd40bc-a7c5-5bf3-929d-7a44d0c76afc
-- title:
--   Model: mat Norm map
-- statement:
--   The Model construction uses the mat Norm map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L58-L63

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTvalNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefPt GlobalTheory.DefPt.Model
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl MvPolynomial GlobalTheory.DefPt
open scoped Matrix
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.DefPt.Model.matNorm_map (g : Matrix ι ι K) (σ : K →+* ℂ) (x : ι → K) :
    matNorm (fun σ => g.map σ) σ x = matNorm (fun _ => 1) σ (g *ᵥ x) := by sorry
