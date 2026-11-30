-- Prove2me | solution 1 for GlobalTheory.ProdThetaConj.wdPh_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:41:18.226547+00:00
-- url     : https://prove2.me/submissions/de58943a-2948-440e-a929-9b3a459f46ac

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_58.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LineDerivListCompForm
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_b3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilPairingGaloisEquivariantCmTorsionStatement
import Definitions.hex_67.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLatticeStatement
import Definitions.hex_6d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPointsStatement
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTaylorThetaTranslateStatement
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmQuadraticPhaseEquivariantEmbeddingsStatement
import Definitions.hex_7d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTorsionTranslatesOddThetaProduct
import Theorems.hex_bd.hex_25.Thm_GlobalTheory_ProdThetaConj_ee_sum
import Theorems.hex_23.hex_ef.Thm_GlobalTheory_ProdThetaConj_Hf_sum
import Theorems.hex_72.hex_3c.Thm_GlobalTheory_ProdThetaConj_coordB_sum
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ProdThetaConj
variable {D : D7} {N N' r : ℕ} (T : Tor D) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E)
variable {T b} (hT : ∀ i j, coordB D T b j (embV D T (b i)) = if i = j then 1 else 0)
include hT
namespace GlobalTheory.ProdThetaConj
theorem _root_.solution (c : Fin r → ℂ) :
    wdPh D T (∑ j, c j • embV D T (b j)) = ∏ j, ee (q1 D T.abelian₂ (c j) / 2) := by
  rw [wdPh, ← ee_sum, qH, Hf_sum, Complex.re_sum, Finset.mul_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coordB_sum hT, q1, Complex.mul_conj, ← Complex.ofReal_div, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
end GlobalTheory.ProdThetaConj
