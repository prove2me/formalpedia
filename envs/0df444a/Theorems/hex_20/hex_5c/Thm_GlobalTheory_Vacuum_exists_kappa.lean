-- Prove2me | Theorems.hex_20.hex_5c.Thm_GlobalTheory_Vacuum_exists_kappa
-- name    : GlobalTheory.Vacuum.exists_kappa
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:07:49.12777+00:00
-- url     : https://prove2.me/theorems/205ca6a7-323b-5bdb-9a76-4faf901e85b7
-- title:
--   Vacuum: exists kappa
-- statement:
--   The Vacuum construction uses the exists kappa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormSqMulGaussianLatticeTranslateEqShifted.lean#L185-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormSqMulGaussianLatticeTranslateEqShifted.lean#L185-L255

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_93.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTaylorCoeffsAlgebraicAtComplexMultiplicatioStatement
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_3e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackConstantSqEqDetStatement
import Definitions.hex_e2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleCharactersExistStatement
import Definitions.hex_f9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardPairLatticeLocallyOrthonormalBasisStatement
import Definitions.hex_f6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitaryStatement
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_c0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermitianPairingRationalValuesStatement
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_78.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmQuadraticFormEqAlternatingForm
import Definitions.hex_f1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordsAlongOrthonormalRealSubfieldBasisStatement
import Definitions.hex_85.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthoProductThetaMemThetaSpaceOfLatticeStatement
import Definitions.hex_49.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetAverageProdFundamentalDomainPlaneLatticePowStatement
import Definitions.hex_18.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalBasisLatticeIndexCoprimeStatement
import Definitions.hex_16.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGeneratorPowFractionalIdealNonarchSizeStatement
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDeterminantIdealHermitianLatticeBasisStatement
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalTransitionDetMulConjEqOneStatement
import Definitions.hex_bd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSqMulGaussianLatticeTranslateEqShifted
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open GlobalTheory GlobalTheory.Vacuum

theorem GlobalTheory.Vacuum.exists_kappa (D : D7) (N N' r : ℕ) (b₀ : Fin r → Matrix (Fin N') (Fin N) D.host.E) (hb₀ : OnB D b₀)
    (hl₀ : LocBasis D 2 (YYl D (stdL D N) (stdL D N')) b₀) (hS : SD D (stdL D N)) (hS' : SD D (stdL D N')) :
    ∃ κ : ℂ, Mod1All κ ∧ ∀ (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
      (b : Fin r → Matrix (Fin N') (Fin N) D.host.E), OnB D b →
      LocBasis D p (YYl D (stdL D N) (stdL D N')) b →
      ‖lamC lam κ‖ ^ 2 =
        ‖lam (phiQ D (((Matrix.of fun i j => hYY D (b j) (b₀ i)).det : D.host.K) : D.host.E))‖ := by sorry
