-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.DegI.gap_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:09:12.451534+00:00
-- url     : https://prove2.me/submissions/aae6589f-00a7-4a3b-bd3d-c8ee5f377b8d

import Definitions.hex_df.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HCFiniteKMultiplicityGapped
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_48.hex_86.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyDegreeRatioOfL2Uniqueness
import Definitions.hex_9e.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MemLpFrobCoef
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.DegI
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.BridgeLemma Formalism.MainNotions.PlaceDegreeData
namespace Formalism.MainNotions.S.Pv.DegI
theorem _root_.solution {N : ℕ} {ε : Fin N → Bool} {lam ν : Fin N → ℝ} {G ρ : ℝ} (hG : GapAtLeast ε lam G)
    (hν : l1dist ν lam ≤ ρ) : GapAtLeast ε ν (G - 2 * ρ) := by
  intro a b hab
  have h1 := hG a b hab
  have hco : ∀ j, |ν j - lam j| ≤ ρ := fun j =>
    le_trans (Finset.single_le_sum (f := fun j => |ν j - lam j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)) hν
  have h2 := hco a
  have h3 := hco b
  have h4 : |lam a - lam b| ≤ |ν a - ν b| + |ν a - lam a| + |ν b - lam b| := by
    have e : lam a - lam b = (ν a - ν b) - (ν a - lam a) + (ν b - lam b) := by ring
    rw [e]
    exact le_trans (abs_add_le _ _) (by have := abs_sub (ν a - ν b) (ν a - lam a); linarith)
  linarith
end Formalism.MainNotions.S.Pv.DegI
