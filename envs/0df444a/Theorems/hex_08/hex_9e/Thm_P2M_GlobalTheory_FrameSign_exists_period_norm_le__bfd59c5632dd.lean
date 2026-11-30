-- Prove2me | Theorems.hex_08.hex_9e.Thm_P2M_GlobalTheory_FrameSign_exists_period_norm_le__bfd59c5632dd
-- name    : P2M_GlobalTheory_FrameSign_exists_period_norm_le__bfd59c5632dd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:09:34.195051+00:00
-- url     : https://prove2.me/theorems/089ebd17-9534-54ba-9f95-f5d568a041a3
-- title:
--   P2 M Global Theory Frame Sign exists period norm le  bfd59c5632dd: P2 M Global Theory Frame Sign exists period norm le  bfd59c5632dd
-- statement:
--   The P2 M Global Theory Frame Sign exists period norm le  bfd59c5632dd construction uses the P2 M Global Theory Frame Sign exists period norm le  bfd59c5632dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/AhFrameFactorEqNegOnePowRiemannForm.lean#L137-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/AhFrameFactorEqNegOnePowRiemannForm.lean#L137-L147

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_78.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TripleProductTorusPeriodicBounded
import Definitions.hex_62.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AhFrameFactorEqNegOnePowRiemannForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameSign
open GlobalTheory.AppellHumbertTrivial GlobalTheory.FrameUnits GlobalTheory.CubeValues

theorem P2M_GlobalTheory_FrameSign_exists_period_norm_le__bfd59c5632dd {g : ℕ} {La : Type} [AddCommGroup La] (P : La →+ (Fin g → ℂ))
    (hd : DiscreteTopology P.range) (hs : Submodule.span ℝ (Set.range P) = ⊤) :
    ∃ R : ℝ, ∀ z : Fin g → ℂ, ∃ l ∈ Set.range P, ‖z + l‖ ≤ R := by sorry

alias «GlobalTheory».«FrameSign».«exists_period_norm_le'» := P2M_GlobalTheory_FrameSign_exists_period_norm_le__bfd59c5632dd
