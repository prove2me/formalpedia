-- Prove2me | Theorems.hex_2e.hex_b7.Thm_GlobalTheory_ProdThetaConj_exists_conjPair
-- name    : GlobalTheory.ProdThetaConj.exists_conjPair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:38:28.987524+00:00
-- url     : https://prove2.me/theorems/2eb70085-7e95-531f-aec0-89a6f87ad291
-- title:
--   Prod Theta Conj: exists conj Pair
-- statement:
--   The Prod Theta Conj construction uses the exists conj Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisConjTorsionTranslatesOddThetaProduct.lean#L357-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisConjTorsionTranslatesOddThetaProduct.lean#L357-L404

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
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {s : ℂ →+* ℂ} {N N' r : ℕ}
  {b : Fin r → Matrix (Fin N') (Fin N) D.host.E}

theorem GlobalTheory.ProdThetaConj.exists_conjPair (hc : Crv D cc δ) (hK : FixK D ⊤ (topHom s)) (hb : OnB D b) {k : ℕ}
    (c : Fin k → ℂ) (t : Fin k → VC D N N') (u u' : Fin r → ℂ) {m : ℕ} (hm : 0 < m)
    (hx : m • (∑ j, u j • embV D (tor0 D cc δ) (b j)) ∈ LaB D (tor0 D cc δ) b)
    (ht : ∀ i, m • t i ∈ LaB D (tor0 D cc δ) b)
    (hu : ∀ j, Adp1 ⊤ (topHom s) (lamOf D cc δ) (2 * m) (u j) (u' j)) :
    (∃ G', ConjPair D s (comb D (tor0 D cc δ) c t (pullB D (tor0 D cc δ) b (sgStar (lamOf D cc δ)))) G' ∧
      ConjPair D s (U D (tor0 D cc δ) (∑ j, u j • embV D (tor0 D cc δ) (b j))
          (comb D (tor0 D cc δ) c t (pullB D (tor0 D cc δ) b (sgStar (lamOf D cc δ)))))
        (U D (torConj D (tor0 D cc δ) ⊤ (topHom s))
          (∑ j, u' j • embV D (torConj D (tor0 D cc δ) ⊤ (topHom s)) (b j)) G')) ∧
    s (wdPh D (tor0 D cc δ) (∑ j, u j • embV D (tor0 D cc δ) (b j))) =
      wdPh D (torConj D (tor0 D cc δ) ⊤ (topHom s))
        (∑ j, u' j • embV D (torConj D (tor0 D cc δ) ⊤ (topHom s)) (b j)) := by sorry
