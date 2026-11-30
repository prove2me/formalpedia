-- Prove2me | Theorems.hex_1e.hex_12.Thm_GlobalTheory_GardingVec_hasDerivAt_exp_mul
-- name    : GlobalTheory.GardingVec.hasDerivAt_exp_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:45:45.798118+00:00
-- url     : https://prove2.me/theorems/1e1296bb-7153-4d72-a335-397d7daae77f
-- title:
--   Garding Vec: has Deriv At exp mul
-- statement:
--   The Garding Vec construction uses the has Deriv At exp mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedVectorDifferentiable.lean#L127-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedVectorDifferentiable.lean#L127-L136

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_59.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DFactsHolds
import Definitions.hex_47.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContDiffExtensionOfIsClosed
import Definitions.hex_76.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedVectorDifferentiable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open Filter Topology
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GardingVec

theorem GlobalTheory.GardingVec.hasDerivAt_exp_mul {n : ℕ} (X y : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) :
    HasDerivAt (F := Fin n → Fin n → ℂ) (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • X) * y : Matrix _ _ ℂ))
      (NormedSpace.exp ((s : ℂ) • X) * X * y : Matrix _ _ ℂ) s := by sorry
