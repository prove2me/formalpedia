-- Prove2me | Theorems.hex_01.hex_e0.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_cayley_change
-- name    : Formalism.MainNotions.LowestKTypeMultiplicity.cayley_change
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:53:24.810528+00:00
-- url     : https://prove2.me/theorems/01e05e4a-5b6c-57ef-92e9-c755192a94df
-- title:
--   Lowest KType Multiplicity: cayley change
-- statement:
--   The Lowest KType Multiplicity construction uses the cayley change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L2311-L2334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L2311-L2334

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {ε : Fin (2 * r + k + 1) → Bool} {P P' : Mx k r}

theorem Formalism.MainNotions.LowestKTypeMultiplicity.cayley_change (hP : IsCayleyU k r ε P) (hP' : IsCayleyU k r ε P') :
    P * P'⁻¹ ∈ Formalism.REAL.Kset ε ∧ ∀ g : Mx k r, P'⁻¹ * ((P * P'⁻¹)⁻¹ * g * (P * P'⁻¹)) * P' = P⁻¹ * g * P := by sorry
