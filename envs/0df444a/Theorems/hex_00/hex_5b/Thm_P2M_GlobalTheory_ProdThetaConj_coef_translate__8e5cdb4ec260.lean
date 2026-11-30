-- Prove2me | Theorems.hex_00.hex_5b.Thm_P2M_GlobalTheory_ProdThetaConj_coef_translate__8e5cdb4ec260
-- name    : P2M_GlobalTheory_ProdThetaConj_coef_translate__8e5cdb4ec260
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:23:15.375215+00:00
-- url     : https://prove2.me/theorems/005b7975-1611-417a-bfab-7fc064faac92
-- title:
--   P2 M Global Theory Prod Theta Conj coef translate  8e5cdb4ec260: P2 M Global Theory Prod Theta Conj coef translate  8e5cdb4ec260
-- statement:
--   The P2 M Global Theory Prod Theta Conj coef translate  8e5cdb4ec260 construction uses the P2 M Global Theory Prod Theta Conj coef translate  8e5cdb4ec260 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisConjTorsionTranslatesOddThetaProduct.lean#L185-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisConjTorsionTranslatesOddThetaProduct.lean#L185-L210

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
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {s : ℂ →+* ℂ}

theorem P2M_GlobalTheory_ProdThetaConj_coef_translate__8e5cdb4ec260 (hc : Crv D cc δ) (hK : FixK D ⊤ (topHom s)) {m : ℕ} (hm : 0 < m)
    {x x' t t' : ℂ} (hx : (m : ℂ) * x ∈ lamOf D cc δ) (ht : (m : ℂ) * t ∈ lamOf D cc δ)
    (hxa : Adp1 ⊤ (topHom s) (lamOf D cc δ) (2 * m) x x')
    (ha : Adp1 ⊤ (topHom s) (lamOf D cc δ) (2 * (2 * m)) t t')
    (n : ℕ) : s (coef1 (U1 (lamOf D cc δ) x (U1 (lamOf D cc δ) t (sgStar (lamOf D cc δ)))) n) =
      coef1 (U1 (lamConj ⊤ (topHom s) (lamOf D cc δ)) x' (U1 (lamConj ⊤ (topHom s) (lamOf D cc δ)) t'
        (sgStar (lamConj ⊤ (topHom s) (lamOf D cc δ))))) n := by sorry

alias «GlobalTheory».«ProdThetaConj».«coef_translate₂» := P2M_GlobalTheory_ProdThetaConj_coef_translate__8e5cdb4ec260
