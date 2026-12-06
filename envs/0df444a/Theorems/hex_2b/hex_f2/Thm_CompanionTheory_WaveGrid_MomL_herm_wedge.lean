-- Prove2me | Theorems.hex_2b.hex_f2.Thm_CompanionTheory_WaveGrid_MomL_herm_wedge
-- name    : CompanionTheory.WaveGrid.MomL.herm_wedge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:52:37.588539+00:00
-- url     : https://prove2.me/theorems/2bf2ffbe-2ab7-5758-9672-6966739ae454
-- title:
--   Mom L: herm wedge
-- statement:
--   The Mom L construction uses the herm wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/ProductMoment.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/ProductMoment.lean#L44-L50

import Definitions.hex_29.hex_5a.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_BigCellDerivativeExpansionOfIsDSOfCoefOf
import Mathlib
import Definitions.hex_8a.hex_2c.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_ProductMoment
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset CompanionTheory.WaveGrid.Ball
open scoped InnerProductSpace ENNReal
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.MomL
variable {k r j : ℕ}

theorem CompanionTheory.WaveGrid.MomL.herm_wedge (hj : j ≤ r) (z z' : Fin (2 * r + k + 1) → ℂ) (g : Mx k r) :
    Formalism.QuantumDeterminants.herm (cmp (j + 1) (Formalism.QuantumDeterminants.Hpk k r)) (cmp (j + 1) g *ᵥ wedge (fvL hj z')) (wedge (fvL hj z)) =
      ((Formalism.QuantumDeterminants.Zhat k r z z' g).submatrix (Fin.castLE (by omega : j + 1 ≤ r + 1))
        (Fin.castLE (by omega : j + 1 ≤ r + 1))).det := by sorry
