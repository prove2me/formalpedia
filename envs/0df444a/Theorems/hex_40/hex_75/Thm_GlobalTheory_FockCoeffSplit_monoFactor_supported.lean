-- Prove2me | Theorems.hex_40.hex_75.Thm_GlobalTheory_FockCoeffSplit_monoFactor_supported
-- name    : GlobalTheory.FockCoeffSplit.monoFactor_supported
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:29:50.151687+00:00
-- url     : https://prove2.me/theorems/40758e8f-7a4f-5826-931e-e847b897cb1c
-- title:
--   Fock Coeff Split: mono Factor supported
-- statement:
--   The Fock Coeff Split construction uses the mono Factor supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockVectorPureTensorCoefficientSplitsTrivialPlac.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockVectorPureTensorCoefficientSplitsTrivialPlac.lean#L39-L44

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_33.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsPureTensors
import Definitions.hex_2b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepActsOnPureTensorsPlacewise
import Definitions.hex_0a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PureTensorInnerProductEqFinprodLocalInnerProduct
import Definitions.hex_9d.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitian
import Definitions.hex_b1.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockVectorPureTensorCoefficientSplitsTrivialPlac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockCoeffSplit

theorem GlobalTheory.FockCoeffSplit.monoFactor_supported {D : D7} {m n : ℕ} (k : FVar D m n →₀ ℕ) (τ : D.what₂.Tau) :
    monoFactor k τ ∈ MvPolynomial.supported ℂ {y : FVar D m n | y.1 = τ} := by sorry
