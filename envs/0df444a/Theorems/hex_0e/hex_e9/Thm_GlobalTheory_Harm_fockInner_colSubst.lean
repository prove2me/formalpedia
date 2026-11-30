-- Prove2me | Theorems.hex_0e.hex_e9.Thm_GlobalTheory_Harm_fockInner_colSubst
-- name    : GlobalTheory.Harm.fockInner_colSubst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:03:06.282774+00:00
-- url     : https://prove2.me/theorems/0ee90002-29c5-4911-83ae-955a8adbbf8d
-- title:
--   Harm: fock Inner col Subst
-- statement:
--   The Harm construction uses the fock Inner col Subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/EventuallyExistsMulIsLowerTriangular.lean#L72-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/EventuallyExistsMulIsLowerTriangular.lean#L72-L87

import Mathlib
import Definitions.hex_a8.hex_25.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SumFinsuppAntidiagProdPowDivMultiFactorial
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Topology Filter
open GlobalTheory.MvPoly
open GlobalTheory GlobalTheory.Harm
variable {σ τ : Type*} [Fintype σ] [Fintype τ]
variable {T κ : Type*} [Fintype T] [Fintype κ] {p q : ℕ}

theorem GlobalTheory.Harm.fockInner_colSubst (A B : T → Matrix κ κ ℂ) (P Q : Poly ℂ T p q κ) :
    fockInner (colSubst A B P) Q =
      fockInner P (colSubst (fun t => (A t)ᴴ) (fun t => (B t)ᴴ) Q) := by sorry
