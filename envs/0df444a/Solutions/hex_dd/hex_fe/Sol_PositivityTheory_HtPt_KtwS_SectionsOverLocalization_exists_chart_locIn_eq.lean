-- Prove2me | solution 1 for PositivityTheory.HtPt.KtwS.SectionsOverLocalization.exists_chart_locIn_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:28:35.176863+00:00
-- url     : https://prove2.me/submissions/26031af4-133f-4c94-861b-02b3fa4ccf4a

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_5a.hex_8c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsAmpleBaseLocalizationEq
import Theorems.hex_ea.hex_f8.Thm_PositivityTheory_HtPt_KtwS_SectionsOverLocalization_chartRingOver_oneBlock_eq_adjoin
import Theorems.hex_0c.hex_bc.Thm_PositivityTheory_HtPt_KtwS_SectionsOverLocalization_exists_chart_localization_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.KtwS PositivityTheory.HtPt.KtwS.SectionsOverLocalization
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace PositivityTheory.HtPt.KtwS.SectionsOverLocalization
theorem _root_.solution (Q : Kleiman.LineBundle S x) {r : ℕ} {h : Fin (r + 1) → Ω}
    (hva : Kleiman.IsVeryAmpleBy Q.toSubSystem h) {l : Fin (r + 1)} (hl : h l ≠ 0)
    (q : Ideal (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock h) (fun _ => l))) (hq : q.IsPrime) :
    ∃ i, x i ≠ 0 ∧ ∃ p : Ideal (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => i)), p.IsPrime ∧
      IndefiniteRowSideFullHecke.Kleiman2.locIn _ p = IndefiniteRowSideFullHecke.Kleiman2.locIn _ q := by
  have hB : chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock h) (fun _ => l) = Kleiman.ampleBase (S := S) h l := by
    rw [chartRingOver_oneBlock_eq_adjoin]
    rfl
  exact exists_chart_localization_eq Q hva hl _ hB q
end PositivityTheory.HtPt.KtwS.SectionsOverLocalization
