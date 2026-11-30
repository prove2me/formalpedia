-- Prove2me | solution 1 for GlobalTheory.QNorm.Defect.not_isSquare_mul_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T13:50:33.237544+00:00
-- url     : https://prove2.me/submissions/6ffe0eb6-c327-4e80-a390-e50bfded6688

import Mathlib
import Definitions.hex_e1.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_SqSubLeNormSub
import Definitions.hex_b8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareOfValuedSubOneLt
import Definitions.hex_9b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGlobalUniformizerResidueRepresentativesStatement
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSubSqLtOneOfTwoLtOne
import Definitions.hex_b9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EvenOrderNormsOneAddFourMulOfNoRootStatement
import Definitions.hex_d1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitMulSqQuadraticDefectStepStatement
import Definitions.hex_5e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormalFormNonsquareAdicCompletion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.QNorm
open scoped WithZero
open GlobalTheory GlobalTheory.QNorm
open GlobalTheory.QNorm.Defect
variable {K : Type} [Field K] (w : Valuation K ℤᵐ⁰)
namespace GlobalTheory.QNorm.Defect
theorem _root_.solution {δ c : K} (hc : c ≠ 0) (hns : ¬ IsSquare δ) :
    ¬ IsSquare (δ * c ^ 2) := by
  intro h
  apply hns
  have : δ = δ * c ^ 2 * (c⁻¹) ^ 2 := by field_simp
  rw [this]
  exact h.mul (IsSquare.sq _)
end GlobalTheory.QNorm.Defect
