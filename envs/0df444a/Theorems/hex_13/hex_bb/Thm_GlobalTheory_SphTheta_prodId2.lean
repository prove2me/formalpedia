-- Prove2me | Theorems.hex_13.hex_bb.Thm_GlobalTheory_SphTheta_prodId2
-- name    : GlobalTheory.SphTheta.prodId2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:03:27.681488+00:00
-- url     : https://prove2.me/theorems/13bb9937-560f-5da0-a165-1b26b15d0abd
-- title:
--   Sph Theta: prod Id2
-- statement:
--   The Sph Theta construction uses the prod Id2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SatakeTransformEqAtThetaLiftOfVacuumEq.lean#L39-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SatakeTransformEqAtThetaLiftOfVacuumEq.lean#L39-L79

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_c3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UpperTriangularUnitaryLowerHalfBlockTriangularStatement
import Definitions.hex_92.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelMultiplicativeEqProdDiagonalValuationsStatement
import Definitions.hex_0a.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumDiagOrderEqOfIntegralTranslateIndicatorRelatiStatement
import Definitions.hex_6d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelInvariantFormUpperTriangularPairActionStatement
import Definitions.hex_83.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMixedModelSelfDualLatticeInvariantLinearFoStatement
import Definitions.hex_de.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelFormValueTorusGeneratorFirstGroupStatement
import Definitions.hex_6f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedFormTorusTranslateVacuumValueStatement
import Definitions.hex_c2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeVecSatakeSumUnitaryBorelRepresentativesStatement
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeTransformEqAtThetaLiftOfVacuumEq
import Theorems.hex_20.hex_41.Thm_GlobalTheory_InertThetaCompare_Good_rev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
open GlobalTheory GlobalTheory.SphTheta

theorem GlobalTheory.SphTheta.prodId2 : ∀ (n n' : ℕ) (hn : n ≤ n') (qu : ℂˣ) (α : Fin (n / 2) → ℂˣ) (d : Fin (n' / 2) → ℤ), (∏ k, ((-1) ^ n * (qu : ℂ) ^ (-(n : ℤ))) ^ d k) * ∏ r : Fin (n / 2), ((-1) ^ n' * (qu : ℂ) ^ (2 * ((n' / 2 : ℕ) : ℤ) - n') * (qu : ℂ) ^ ((n : ℤ) - 1 - 2 * (((n / 2 : ℕ) : ℤ) - 1 - (r : ℤ))) / (α r.rev : ℂ)) ^ d ⟨n' / 2 - n / 2 + r.1, by omega⟩ = ∏ k, ((liftPar qu n n' α k : ℂ) * (qu : ℂ) ^ (-((n' : ℤ) - 1 - 2 * (k : ℤ)))) ^ d k := by sorry
