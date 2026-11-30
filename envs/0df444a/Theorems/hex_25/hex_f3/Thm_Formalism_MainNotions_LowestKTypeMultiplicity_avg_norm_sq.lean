-- Prove2me | Theorems.hex_25.hex_f3.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_avg_norm_sq
-- name    : Formalism.MainNotions.LowestKTypeMultiplicity.avg_norm_sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:25:41.07346+00:00
-- url     : https://prove2.me/theorems/25f3ddf7-b151-5c14-bb2f-d2f7d426dac2
-- title:
--   Lowest KType Multiplicity: avg norm sq
-- statement:
--   The Lowest KType Multiplicity construction uses the avg norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L1788-L1860
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L1788-L1860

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
open MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.MainNotions.BridgeCSchur
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] [MeasurableInv G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {μ : Measure G} {ρ : G → (V →L[ℂ] V)}

theorem Formalism.MainNotions.LowestKTypeMultiplicity.avg_norm_sq [μ.IsMulLeftInvariant] [μ.IsInvInvariant] [μ.IsOpenPosMeasure] [IsFiniteMeasure μ] [Nontrivial V]
    (h1 : ρ 1 = 1) (hm : ∀ a b, ρ (a * b) = (ρ a).comp (ρ b)) (hiso : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (hc : ∀ v, Continuous fun g => ρ g v)
    (hirr : ∀ S : Submodule ℂ V, (∀ g, ∀ v ∈ S, ρ g v ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ d : ℝ, 0 < d ∧ ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] (T : V →ₗ[ℂ] W) (u : V),
      Integrable (fun κ => ‖T (ρ κ u)‖ ^ 2) μ ∧
      ∫ κ, ‖T (ρ κ u)‖ ^ 2 ∂μ = ‖u‖ ^ 2 / d * ∑ j, ‖T (stdOrthonormalBasis ℂ V j)‖ ^ 2 := by sorry
