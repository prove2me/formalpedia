-- Prove2me | Theorems.hex_24.hex_af.Thm_GlobalTheory_DefiniteForms_isCompact_unitary
-- name    : GlobalTheory.DefiniteForms.isCompact_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:05:54.385517+00:00
-- url     : https://prove2.me/theorems/24afb29f-b4ce-5e9a-bf1b-b06335899711
-- title:
--   Definite Forms: is Compact unitary
-- statement:
--   The Definite Forms construction uses the is Compact unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MulAntiOfUnitary.lean#L226-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MulAntiOfUnitary.lean#L226-L232

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_8a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeAlongLieSmoothAndLinear
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLieGeneratorsRep
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_2f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalEigenspaceSumSqInvariantFieldsAStatement
import Definitions.hex_79.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalKerAevalOfEigenspacesStatement
import Definitions.hex_99.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothOfFiniteDimensionalTranslationStableStatement
import Definitions.hex_9a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticGelfandInvariantEqNegSumSqDefiniteStatement
import Definitions.hex_90.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteHermitianEqPmGramUnitaryCompactStatement
import Definitions.hex_ef.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntertwineAeval
import Definitions.hex_32.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulAntiOfUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefiniteForms
open GlobalTheory.SmoothForms Filter Topology
open scoped ContDiff
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfF D} {V : HSp D}

theorem GlobalTheory.DefiniteForms.isCompact_unitary (R : RealPoints θ V) (hs : V.SigOK) (hd : V.IsDefinite) :
    IsCompact {u : AlgInf V | sigInf V u * u = 1} := by sorry
