-- Prove2me | Theorems.hex_1d.hex_11.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_res_eq_of_pair_7c4cd7a96d68
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_res_eq_of_pair_7c4cd7a96d68
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:18:19.459735+00:00
-- url     : https://prove2.me/theorems/1d11b0a8-d149-5bfe-acd7-67fb7483decc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen res eq of pair 7c4cd7a96d68: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen res eq of pair 7c4cd7a96d68
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen res eq of pair 7c4cd7a96d68 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen res eq of pair 7c4cd7a96d68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenAgree.lean#L159-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenAgree.lean#L159-L253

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_res_eq_of_pair_7c4cd7a96d68 {M : Type*} [AddCommGroup M] [Module (MRingOver S ι) M] (c : ∀ k, ι k) (k : K)
    (j : ι k) (hj : j ≠ c k) (f : KH.CechC S ι M 0) (hf : KH.cechD S ι M 0 f = 0) :
    KH.cellRes S M (chart c).1 (pairCell c k j hj).1 (f (chart c)) =
      KH.cellRes S M (chart (Function.update c k j)).1 (pairCell c k j hj).1
        (f (chart (Function.update c k j))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartNakayamaGen».«res_eq_of_pair» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_res_eq_of_pair_7c4cd7a96d68
