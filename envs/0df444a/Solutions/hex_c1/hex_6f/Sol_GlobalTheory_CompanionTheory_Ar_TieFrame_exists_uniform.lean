-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TieFrame.exists_uniform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:02:20.044934+00:00
-- url     : https://prove2.me/submissions/5b3de876-f953-4fa0-952f-3410f85bb507

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_f6.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermGenPtInjectiveRangeRegAt
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Theorems.hex_36.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_unitAt_mul
import Theorems.hex_d2.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_unitAt_pow
import Theorems.hex_73.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_chart_le_regAt
import Theorems.hex_fa.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_smul_mem_reg
import Theorems.hex_d0.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_exists_den_span
import Theorems.hex_e9.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_exists_frame_basic
import Theorems.hex_48.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_exists_pow_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TieFrame
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
variable {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.TieFrame
theorem _root_.solution (hT : CoordTie o ξ x) {L : Lat ξ E} {r : ℕ} (hVB : L.IsVB r ⊤) {c : κ} (hc : x c ≠ 0)
    {q : Cpt ξ} (hq : InChart ξ x c q) {e : E} (he : e ∈ L q) :
    ∃ s ∈ chartRing o x c, unitAt ξ q s ∧ ∀ p : Cpt ξ, InChart ξ x c p → s • e ∈ L p := by
  obtain ⟨h, hh, b₀, huq, -, hfr₀⟩ := exists_frame_basic hT hVB hq
  let M : AddSubgroup E :=
    { carrier := {v | ∀ p : Cpt ξ, InChart ξ x c p → unitAt ξ p h → v ∈ L p}
      add_mem' := fun ha hb p hp hu => add_mem (ha p hp hu) (hb p hp hu)
      zero_mem' := fun p _ _ => zero_mem _
      neg_mem' := fun ha p hp hu => neg_mem (ha p hp hu) }
  have hMs : ∀ a ∈ chartRing o x c, ∀ v ∈ M, a • v ∈ M := fun a ha v hv p hp hu =>
    smul_mem_reg (L p) (chart_le_regAt hT hp ha) (hv p hp hu)
  have he' : e ∈ Submodule.span (regAt ξ q) (M : Set E) := by
    rw [(hfr₀ q hq huq).2] at he
    refine Submodule.span_mono ?_ he
    rintro _ ⟨i, rfl⟩ p hp hu
    rw [(hfr₀ p hp hu).2]
    exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨s₀, hs₀, hu₀, hM⟩ := exists_den_span hT hq M hMs he'
  obtain ⟨n, hn⟩ := exists_pow_smul_mem hT hVB hc hh hM
  refine ⟨h ^ n * s₀, mul_mem (pow_mem hh n) hs₀, unitAt_mul (unitAt_pow huq n) hu₀, fun p hp => ?_⟩
  rw [mul_smul]
  exact hn p hp
end GlobalTheory.CompanionTheory.Ar.TieFrame
