-- Prove2me | Theorems.hex_0b.hex_97.Thm_Formalism_MainNotions_LeviCoordinates_cu_range_le_kernel
-- name    : Formalism.MainNotions.LeviCoordinates.cu_range_le_kernel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:23:26.421312+00:00
-- url     : https://prove2.me/theorems/0b97d68a-f36f-5733-8bbd-f4931eff599d
-- title:
--   Levi Coordinates: cu range le kernel
-- statement:
--   The Levi Coordinates construction uses the cu range le kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReproUnipotent.lean#L288-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReproUnipotent.lean#L288-L327

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
attribute [instance] cu_NObj.sN cu_NObj.sNf

theorem Formalism.MainNotions.LeviCoordinates.cu_range_le_kernel (X : CData) (hK : X.KernelDiag) (T : X.L2 →L[ℂ] X.L2) (hT : X.IsOp T)
    (hP : IsStarProjection T) [FiniteDimensional ℂ (X.rg T)] (Fv : X.L2) (hFv : Fv ∈ X.rg T) :
    ∀ᵐ y ∂X.μ, Summable (fun γ : X.I.GFset => X.φ (y⁻¹ * (γ : X.I.GA) * y)) ∧
      ‖(Fv : X.I.GA → ℂ) y‖ ^ 2 ≤ (∫ z, ‖(Fv : X.I.GA → ℂ) z‖ ^ 2 ∂X.μ) * (X.kerD y).re := by sorry
