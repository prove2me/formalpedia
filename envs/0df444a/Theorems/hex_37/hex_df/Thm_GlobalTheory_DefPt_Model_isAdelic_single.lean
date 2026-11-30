-- Prove2me | Theorems.hex_37.hex_df.Thm_GlobalTheory_DefPt_Model_isAdelic_single
-- name    : GlobalTheory.DefPt.Model.isAdelic_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:44:48.118317+00:00
-- url     : https://prove2.me/theorems/37dfbe1a-e688-5a38-b1d7-3c787343f43d
-- title:
--   Model: is Adelic single
-- statement:
--   The Model construction uses the is Adelic single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L41-L48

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
open Classical

theorem GlobalTheory.DefPt.Model.isAdelic_single (v : HeightOneSpectrum (𝓞 K)) {g : Matrix ι ι K} (hg : g.det ≠ 0) :
    IsAdelic (fun w : HeightOneSpectrum (𝓞 K) => if w = v then g else 1) := by sorry
