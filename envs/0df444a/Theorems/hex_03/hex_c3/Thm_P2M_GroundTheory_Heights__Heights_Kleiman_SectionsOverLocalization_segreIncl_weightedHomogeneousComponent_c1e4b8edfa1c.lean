-- Prove2me | Theorems.hex_03.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreIncl_weightedHomogeneousComponent_c1e4b8edfa1c
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreIncl_weightedHomogeneousComponent_c1e4b8edfa1c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:15.17727+00:00
-- url     : https://prove2.me/theorems/03c31c6e-897b-567f-ad90-d99f44e44bd9
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Incl weighted Homogeneous Component c1e4b8edfa1c: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization se
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Incl weighted Homogeneous Component c1e4b8edfa1c construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Incl weighted Homogeneous Component c1e4b8edfa1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreInclWeightedHomogeneousComponent.lean#L31-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreInclWeightedHomogeneousComponent.lean#L31-L56

import Mathlib
import Definitions.hex_f9.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideLast
import Definitions.hex_e6.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreInclWeightedHomogeneousComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiProjPrime)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {F : Type} [Field F]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreIncl_weightedHomogeneousComponent_c1e4b8edfa1c (b : K → ℕ) (f : MRing ι F) :
    segreIncl ι F (weightedHomogeneousComponent (NumbersDVR.blockWeight ι) b f) =
      weightedHomogeneousComponent (NumbersDVR.blockWeight (segreIdx ι)) (Sum.elim (fun _ => 0) b)
        (segreIncl ι F f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«segreIncl_weightedHomogeneousComponent» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreIncl_weightedHomogeneousComponent_c1e4b8edfa1c
