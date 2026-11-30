-- Prove2me | Theorems.hex_45.hex_47.Thm_Formalism_MainNotions_BridgeLemma_matrix_coefficient_norm_le
-- name    : Formalism.MainNotions.BridgeLemma.matrix_coefficient_norm_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:57:56.813138+00:00
-- url     : https://prove2.me/theorems/454703f7-9d50-5e53-aa1d-b04d79fe5031
-- title:
--   Bridge Lemma: matrix coefficient norm le
-- statement:
--   The Bridge Lemma construction uses the matrix coefficient norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionConvolutionIdentity.lean#L301-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionConvolutionIdentity.lean#L301-L304

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory
open scoped InnerProductSpace ComplexOrder ENNReal
variable {G : Type} [Group G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
open Formalism.MainNotions.PlaceDegreeData (phA IsOpIntA)
variable {Hp : Type} [NormedAddCommGroup Hp] [InnerProductSpace ℂ Hp] [CompleteSpace Hp]

theorem Formalism.MainNotions.BridgeLemma.matrix_coefficient_norm_le (π : G →* (Hp →L[ℂ] Hp)) (hU : ∀ g x, ‖π g x‖ = ‖x‖) (u y : Hp) (h : G) :
    ‖⟪u, π h y⟫_ℂ‖ ≤ ‖u‖ * ‖y‖ := by sorry
