-- Prove2me | Theorems.hex_08.hex_86.Thm_CompanionTheory_D_gk_RF_setLIntegral_right
-- name    : CompanionTheory.D.gk.RF.setLIntegral_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:15:23.632516+00:00
-- url     : https://prove2.me/theorems/0886ca8a-9525-54be-96c0-3199d5eb4314
-- title:
--   RF: set LIntegral right
-- statement:
--   The RF construction uses the set LIntegral right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/FiniteDimensionalFromLinearForms.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/FiniteDimensionalFromLinearForms.lean#L30-L39

import Definitions.hex_ba.hex_b0.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_IntegrableMulBc
import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_07.hex_1b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_FiniteDimensionalFromLinearForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set
open scoped ENNReal Pointwise
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  {Γ : Subgroup G} [Countable Γ] {D : Set G}

theorem CompanionTheory.D.gk.RF.setLIntegral_right [μ.IsMulRightInvariant] (hD : IsFundamentalDomain Γ D μ) {f : G → ℝ≥0∞}
    (hΓ : LInv Γ f) (y : G) : ∫⁻ x in D, f (x * y) ∂μ = ∫⁻ x in D, f x ∂μ := by sorry
