-- Prove2me | Theorems.hex_02.hex_71.Thm_GlobalTheory_AlgWtHW_LowerTransv_eval_evalRingHom
-- name    : GlobalTheory.AlgWtHW.LowerTransv.eval_evalRingHom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:52:37.118618+00:00
-- url     : https://prove2.me/theorems/02719df4-22c6-45fa-b742-5f253d6407be
-- title:
--   Lower Transv: eval eval Ring Hom
-- statement:
--   The Lower Transv construction uses the eval eval Ring Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowerTransvectionMulVecMemSpanWeightVectorsDomin.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowerTransvectionMulVecMemSpanWeightVectorsDomin.lean#L22-L28

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_a4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowerTransvectionMulVecMemSpanWeightVectorsDomin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW
noncomputable section
open GlobalTheory GlobalTheory.AlgWtHW GlobalTheory.AlgWtHW.LowerTransv
open Polynomial

theorem GlobalTheory.AlgWtHW.LowerTransv.eval_evalRingHom {σ : Type} (g : σ → ℂ[X]) (Q : MvPolynomial σ ℂ) (s : ℂ) :
    (MvPolynomial.aeval g Q).eval s = MvPolynomial.eval (fun v => (g v).eval s) Q := by sorry
