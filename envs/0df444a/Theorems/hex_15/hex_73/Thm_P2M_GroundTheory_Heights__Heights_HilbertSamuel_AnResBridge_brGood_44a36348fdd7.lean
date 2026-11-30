-- Prove2me | Theorems.hex_15.hex_73.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brGood_44a36348fdd7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brGood_44a36348fdd7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:14:12.44854+00:00
-- url     : https://prove2.me/theorems/157334a2-41c3-48cc-928b-3716c58eafb4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge br Good 44a36348fdd7: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge br Good 44a36348fdd7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge br Good 44a36348fdd7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge br Good 44a36348fdd7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgeProj.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgeProj.lean#L35-L41

import Mathlib
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_30.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgePot
import Definitions.hex_7f.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
open ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P J : Ideal (MRing ι)} {e : ℕ}
variable (R : AnRes P J e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brGood_44a36348fdd7 : ∀ x ∉ brBad R Ψ, ∀ j, x ∈ (R.A.chart j).source →
    AnalyticAt ℂ (brQ R Ψ ∘ (R.A.chart j).symm) (R.A.chart j x) ∧
      LinearMap.det (fderiv ℂ (brQ R Ψ ∘ (R.A.chart j).symm) (R.A.chart j x) :
        (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResBridge».«brGood» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brGood_44a36348fdd7
