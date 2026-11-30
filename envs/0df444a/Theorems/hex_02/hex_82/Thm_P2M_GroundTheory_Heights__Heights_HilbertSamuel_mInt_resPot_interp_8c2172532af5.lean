-- Prove2me | Theorems.hex_02.hex_82.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_mInt_resPot_interp_8c2172532af5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_mInt_resPot_interp_8c2172532af5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:28:27.786774+00:00
-- url     : https://prove2.me/theorems/0282b23e-c366-502e-b788-e578053ebf3b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel m Int res Pot interp 8c2172532af5: P2 M Ground Theory Heights  Heights Hilbert Samuel m Int res Pot interp 8c2172532af5
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel m Int res Pot interp 8c2172532af5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel m Int res Pot interp 8c2172532af5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionInterpIntegral.lean#L48-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionInterpIntegral.lean#L48-L86

import Mathlib
import Definitions.hex_b8.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionInterpIntegral
import Definitions.hex_9c.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionPotentials
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_a8.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionInterpIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
noncomputable section
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_mInt_resPot_interp_8c2172532af5 (d : HSMDatum D Ω κ) {m₁ : ConeMetric ℂ (Ix κ)} (hm₁ : IsSmoothMetric m₁)
    (t : ℝ) :
    mInt d.R.A (fun _ => resPot d (interp d.m m₁ t)) (fun y => logRatio d.m m₁ (resPt d y)) =
      ∑ i ∈ Finset.range (D + 1), (D.choose i : ℝ) * t ^ i * (1 - t) ^ (D - i) *
        mInt d.R.A (fun k : Fin D => if k.val < i then resPot d m₁ else resPot d d.m)
          (fun y => logRatio d.m m₁ (resPt d y)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«mInt_resPot_interp» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_mInt_resPot_interp_8c2172532af5
