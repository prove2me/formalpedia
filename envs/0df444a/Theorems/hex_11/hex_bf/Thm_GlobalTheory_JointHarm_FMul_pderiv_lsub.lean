-- Prove2me | Theorems.hex_11.hex_bf.Thm_GlobalTheory_JointHarm_FMul_pderiv_lsub
-- name    : GlobalTheory.JointHarm.FMul.pderiv_lsub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:09:38.168644+00:00
-- url     : https://prove2.me/theorems/11bf5e97-16b0-5d73-98b0-43c77b9783b5
-- title:
--   FMul: pderiv lsub
-- statement:
--   The FMul construction uses the pderiv lsub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockPolynomialActionOneMulAdjoint.lean#L47-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockPolynomialActionOneMulAdjoint.lean#L47-L71

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.FMul
open MvPolynomial Matrix Formalism.L2.DIV
variable {σ : Type} [Fintype σ]

theorem GlobalTheory.JointHarm.FMul.pderiv_lsub [DecidableEq σ] (M : Matrix σ σ ℂ) (s : σ) (g : MvPolynomial σ ℂ) :
    pderiv s (lsub M g) = ∑ w, C (M s w) * lsub M (pderiv w g) := by sorry
