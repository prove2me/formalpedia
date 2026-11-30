-- Prove2me | Theorems.hex_05.hex_ed.Thm_GlobalTheory_IsoTorus_mem_NW
-- name    : GlobalTheory.IsoTorus.mem_NW
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:14:32.614164+00:00
-- url     : https://prove2.me/theorems/05ed88d0-b7d8-5939-b7a2-4f634ca66d5c
-- title:
--   Iso Torus: mem NW
-- statement:
--   The Iso Torus construction uses the mem NW property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicSplitTorusIwasawaUnitaryGroup.lean#L193-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicSplitTorusIwasawaUnitaryGroup.lean#L193-L271

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_52.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.IsoTorus
variable {n : ℕ}

theorem GlobalTheory.IsoTorus.mem_NW {ε : Fin n → Bool} {W : Submodule ℂ (Fin n → ℂ)} {P : Matrix (Fin n) (Fin n) ℂ}
    (h : Pᴴ = P) (h' : P * P = P) (hW : ∀ x, x ∈ W ↔ P *ᵥ x = x) (m : UJ ε) :
    m ∈ NW ε W ↔ (umat m - 1) * P = 0 ∧ (Jm ε * P * Jm ε) * (umat m - 1) = 0 ∧
      (1 - P) * (umat m - 1) * (1 - Jm ε * P * Jm ε) = 0 := by sorry
