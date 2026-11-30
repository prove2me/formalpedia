-- Prove2me | Theorems.hex_42.hex_5e.Thm_GlobalTheory_CurvConstVec_form_curv_const_vec
-- name    : GlobalTheory.CurvConstVec.form_curv_const_vec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:41:20.597742+00:00
-- url     : https://prove2.me/theorems/425ef66d-4199-4c48-bf79-a79a012e9659
-- title:
--   Curv Const Vec: form curv const vec
-- statement:
--   The Curv Const Vec construction uses the form curv const vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernCurvatureHermitianFormula.lean#L8-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernCurvatureHermitianFormula.lean#L8-L51

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_df.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCurvatureHermitianFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
open ComplexConjugate
open GlobalTheory GlobalTheory.CurvConstVec

theorem GlobalTheory.CurvConstVec.form_curv_const_vec {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    {K : (ι → ℂ) → Matrix n n ℂ} {z : ι → ℂ} (hK : MContDiffAt 2 K z)
    (hh : ∀ᶠ x in 𝓝 z, (K x).IsHermitian) (hu : IsUnit (K z).det) (ξ : ι → ℂ) (v : n → ℂ) :
    form (K z) (curv K z ξ ξ *ᵥ v) v = form (K z) (conn K z ξ *ᵥ v) (conn K z ξ *ᵥ v) -
      GlobalTheory.ddbar (fun x => form (K x) v v) z ξ ξ := by sorry
