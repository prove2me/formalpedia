-- Prove2me | Theorems.hex_32.hex_36.Thm_Formalism_MainNotions_BridgeLemma_continuous_inner_rep_apply
-- name    : Formalism.MainNotions.BridgeLemma.continuous_inner_rep_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:39:01.869343+00:00
-- url     : https://prove2.me/theorems/3236d899-13b2-4cbc-b212-809ccf755a47
-- title:
--   Bridge Lemma: continuous inner rep apply
-- statement:
--   The Bridge Lemma construction uses the continuous inner rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionConvolutionIdentity.lean#L94-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionConvolutionIdentity.lean#L94-L95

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

theorem Formalism.MainNotions.BridgeLemma.continuous_inner_rep_apply (σ : G →* (H →L[ℂ] H)) (hc : ∀ x, Continuous fun g => σ g x) (x y : H) :
    Continuous fun g => ⟪y, σ g x⟫_ℂ := by sorry
