-- Prove2me | Theorems.hex_18.hex_6d.Thm_GlobalTheory_TauFrame_mulMat_comm
-- name    : GlobalTheory.TauFrame.mulMat_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:40:16.398469+00:00
-- url     : https://prove2.me/theorems/186df4ad-fbc0-5b24-9966-811a25a41db2
-- title:
--   Tau Frame: mul Mat comm
-- statement:
--   The Tau Frame construction uses the mul Mat comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTauComponentFrameOfLattice.lean#L78-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTauComponentFrameOfLattice.lean#L78-L90

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_ba.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubBasis
import Definitions.hex_38.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompletionFrameOfLattice
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_88.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisOfFullLattice
import Definitions.hex_c5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteJumpsInfFiltration
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamTensorCoordinatesOfBasis
import Definitions.hex_b6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TmulMemFilV
import Definitions.hex_1f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralFactorOfIdempotentSubfield
import Definitions.hex_c2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeAutLeOneIff
import Definitions.hex_31.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDimensionalKsOfGood
import Definitions.hex_6d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSymbolBasis
import Definitions.hex_c5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTauComponentFrameOfLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TauFrame

theorem GlobalTheory.TauFrame.mulMat_comm {F LL V : Type} (C : Type) [Field F] [Field LL] [Algebra F LL] [AddCommGroup V]
    [Module LL V] [Module F V] [IsScalarTower F LL V] [CommRing C] [Algebra F C] {d : ℕ}
    (b : Module.Basis (Fin d) F V) (a : LL) (f : V →ₗ[LL] V) (N : Matrix (Fin d) (Fin d) C)
    (hN : ∀ i k, N i k = algebraMap F C (b.repr (f (b k)) i)) :
    mulMat C b a * N = N * mulMat C b a := by sorry
