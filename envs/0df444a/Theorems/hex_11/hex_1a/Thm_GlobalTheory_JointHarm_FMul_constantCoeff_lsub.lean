-- Prove2me | Theorems.hex_11.hex_1a.Thm_GlobalTheory_JointHarm_FMul_constantCoeff_lsub
-- name    : GlobalTheory.JointHarm.FMul.constantCoeff_lsub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:10:29.86147+00:00
-- url     : https://prove2.me/theorems/111a2ebb-53d3-587d-995b-016a35390ca9
-- title:
--   FMul: constant Coeff lsub
-- statement:
--   The FMul construction uses the constant Coeff lsub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockPolynomialActionOneMulAdjoint.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockPolynomialActionOneMulAdjoint.lean#L39-L45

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

theorem GlobalTheory.JointHarm.FMul.constantCoeff_lsub (M : Matrix σ σ ℂ) (g : MvPolynomial σ ℂ) :
    constantCoeff (lsub M g) = constantCoeff g := by sorry
