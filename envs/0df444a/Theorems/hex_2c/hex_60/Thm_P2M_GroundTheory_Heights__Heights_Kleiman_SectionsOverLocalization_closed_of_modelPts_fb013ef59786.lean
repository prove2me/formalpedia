-- Prove2me | Theorems.hex_2c.hex_60.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_closed_of_modelPts_fb013ef59786
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_closed_of_modelPts_fb013ef59786
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:34:09.233211+00:00
-- url     : https://prove2.me/theorems/2c602821-0859-5ff2-9548-f820a5b35028
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization closed of model Pts fb013ef59786: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization closed of model Pts fb01
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization closed of model Pts fb013ef59786 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization closed of model Pts fb013ef59786 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L552-L641
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L552-L641

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_closed_of_modelPts_fb013ef59786 (Q : Kleiman.LineBundle S x) (n : ℤ) {m : ℕ} (s : Fin m → Ω)
    (hgen : IsGraphGen Q n s) {r : ℕ} (x' : Fin (r + 1) → Ω)
    (hgo : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.GeneratesOver S (graphVec x s) (graphDeg n) x')
    (hpts : IndefiniteRowSideFullHecke.Kleiman2.modelPts S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') =
      IndefiniteRowSideFullHecke.Kleiman2.modelPts S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x))
    (j : Fin (r + 1)) (hj : x' j ≠ 0) :
    Kleiman.ampleRing Q.toSubSystem 1 (x' j) ⊆ Kleiman.ampleBase (S := S) x' j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«closed_of_modelPts» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_closed_of_modelPts_fb013ef59786
