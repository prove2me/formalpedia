-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.trunc_floor_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:56:49.531596+00:00
-- url     : https://prove2.me/submissions/4a086081-cfc3-4ac2-ad5d-517fcbedb3e1

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Theorems.hex_a5.hex_37.Thm_Formalism_KernelCokernelLengths_length_theorems_with_earlier


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs
open Formalism.BasicNotions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.CrystallineLiftingInputs
theorem _root_.solution (O : Type) [CommRing O] (l : ℕ) [Fact l.Prime] (hl : 3 ≤ l)
    (ε u' w : PowerSeries O) (X y : ℕ) :
    PowerSeries.C ((l : O) ^ ⌊(X : ℝ) / ((l : ℝ) - 1) ^ 2 + 1⌋₊) *
        (w * (PowerSeries.X - PowerSeries.C (l : O)) * PowerSeries.X ^ (l - 1) *
          (PowerSeries.C (l : O) * ε + u' * PowerSeries.X ^ l) ^ (l - 1)) ^ y ∈
      Ideal.span {PowerSeries.C ((l : O) ^ eY l y),
        (PowerSeries.X - PowerSeries.C (l : O)) * PowerSeries.X ^ X} := by
  have h0 : 0 ≤ (X : ℝ) / ((l : ℝ) - 1) ^ 2 := by positivity
  rw [Nat.floor_add_one h0]
  exact Formalism.KernelCokernelLengths.length_theorems_with_earlier.2.2.2.2.2.1 O l hl ε u' w X y
end Formalism.MainNotions.CrystallineLiftingInputs
