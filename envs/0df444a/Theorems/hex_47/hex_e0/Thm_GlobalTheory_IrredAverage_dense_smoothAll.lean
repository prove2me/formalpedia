-- Prove2me | Theorems.hex_47.hex_e0.Thm_GlobalTheory_IrredAverage_dense_smoothAll
-- name    : GlobalTheory.IrredAverage.dense_smoothAll
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:54:30.457081+00:00
-- url     : https://prove2.me/theorems/47e07337-6da0-5b8d-adcd-e6a52e890d06
-- title:
--   Irred Average: dense smooth All
-- statement:
--   The Irred Average construction uses the dense smooth All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/KAverageSmoothFunctional.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/KAverageSmoothFunctional.lean#L15-L28

import Mathlib
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_46.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KAverageSmoothFunctional
import Theorems.hex_69.hex_2e.Thm_GlobalTheory_TypeSum_Std_dense_smoothAll

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.IrredAverage
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mx n → (H →L[ℂ] H)}

theorem GlobalTheory.IrredAverage.dense_smoothAll (hσ : IsURepOn (UJset ε) σ) (hi : IsIrredOn (UJset ε) σ) :
    Dense (smoothAll (Jm ε) σ : Set H) := by sorry
