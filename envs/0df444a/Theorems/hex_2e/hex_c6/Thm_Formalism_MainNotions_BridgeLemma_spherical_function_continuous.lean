-- Prove2me | Theorems.hex_2e.hex_c6.Thm_Formalism_MainNotions_BridgeLemma_spherical_function_continuous
-- name    : Formalism.MainNotions.BridgeLemma.spherical_function_continuous
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:21:31.521832+00:00
-- url     : https://prove2.me/theorems/2ec6755d-d096-4b91-9103-0f5be4a4bdc2
-- title:
--   Bridge Lemma: spherical function continuous
-- statement:
--   The Bridge Lemma construction uses the spherical function continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionConvolutionIdentity.lean#L215-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionConvolutionIdentity.lean#L215-L219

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

theorem Formalism.MainNotions.BridgeLemma.spherical_function_continuous (d : ℝ) (σ : G →* (H →L[ℂ] H)) (hc : ∀ x, Continuous fun g => σ g x) (w : H) :
    Continuous (phA d σ w) := by sorry
