-- Prove2me | Theorems.hex_32.hex_dd.Thm_GlobalTheory_PsCo_Pc1_B_sb_degrp
-- name    : GlobalTheory.PsCo.Pc1.B.sb_degrp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:16:45.880274+00:00
-- url     : https://prove2.me/theorems/32dd4747-94dc-5c7c-98f9-948c14557db0
-- title:
--   B: sb degrp
-- statement:
--   The B construction uses the sb degrp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffPolynomialConjugationDerivMemShapeSpan.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffPolynomialConjugationDerivMemShapeSpan.lean#L67-L71

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_bb.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffPolynomialConjugationDerivMemShapeSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped ContDiff
open GlobalTheory.PsCo.Pc1
noncomputable section
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.B

theorem GlobalTheory.PsCo.Pc1.B.sb_degrp {n : ℕ} (ε : Fin n → Bool) : (rP ε : Poly n).totalDegree ≤ 2 := by sorry
