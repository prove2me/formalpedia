-- Prove2me | Theorems.hex_27.hex_79.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_cellRes_comp_ab5be039d9c8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_cellRes_comp_ab5be039d9c8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:21:54.946135+00:00
-- url     : https://prove2.me/theorems/277953a1-83f1-4836-acc8-54cb22909f39
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen cell Res comp ab5be039d9c8: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen cell Res comp ab5be039d9c8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen cell Res comp ab5be039d9c8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen cell Res comp ab5be039d9c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenAgree.lean#L255-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenAgree.lean#L255-L262

import Mathlib
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_12.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenSESStep
import Definitions.hex_27.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenAgree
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_cellRes_comp_ab5be039d9c8 {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] {J P U : ∀ k, Finset (ι k)}
    (h₁ : ∀ k, J k ⊆ P k) (h₂ : ∀ k, P k ⊆ U k) (w : LocalizedModule (KH.cellMon S J) M) :
    KH.cellRes S M P U (KH.cellRes S M J P w) = KH.cellRes S M J U w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartNakayamaGen».«cellRes_comp» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_cellRes_comp_ab5be039d9c8
