-- Prove2me | Theorems.hex_37.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_exists_rep_84bbc8ee05b1
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_exists_rep_84bbc8ee05b1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:39:44.269153+00:00
-- url     : https://prove2.me/theorems/375cb59e-45ed-5181-b077-e9074b91bfa6
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Point Eval exists rep 84bbc8ee05b1: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Point Eval e
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Point Eval exists rep 84bbc8ee05b1 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Point Eval exists rep 84bbc8ee05b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsHomogOfMemQuotPart.lean#L234-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsHomogOfMemQuotPart.lean#L234-L284

import Mathlib
import Definitions.hex_a2.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellResMemLocPart
import Definitions.hex_56.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsHomogOfMemQuotPart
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (cellMon cellRes locPart mIdealOver mConeMapOver chartRingOver quotPart)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechPointEval
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {V : Ideal (MRingOver F ι)}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_exists_rep_84bbc8ee05b1 {T : Submonoid (MRingOver F ι)} {β : K → ℤ}
    {x : LocalizedModule T (MRingOver F ι ⧸ V)} (hx : x ∈ locPart ι (quotPart F V) T β) :
    ∃ (g : MRingOver F ι) (t : T) (a : K → ℕ), IsMultiHomog (t : MRingOver F ι) a ∧
      IsMultiHomog g (fun k => (β k + a k).toNat) ∧ ((∀ k, 0 ≤ β k + a k) ∨ g = 0) ∧
      x = LocalizedModule.mk (Ideal.Quotient.mk V g) t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CechPointEval».«exists_rep» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_exists_rep_84bbc8ee05b1
