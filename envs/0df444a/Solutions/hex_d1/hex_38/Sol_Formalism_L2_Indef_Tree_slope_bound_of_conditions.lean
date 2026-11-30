-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.slope_bound_of_conditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:22:26.899185+00:00
-- url     : https://prove2.me/submissions/d731e678-14be-4848-89e6-1958326b9a96

import Mathlib
import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_76.hex_50.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_IndefiniteTreeX
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_9f.hex_ea.Def_Formalism_ThetaSupremumBounds_LiftOperatorBoundOfFockJet
import Definitions.hex_ab.hex_0f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundSingleLiftOfDefinitions
import Theorems.hex_44.hex_cc.Thm_Formalism_L2_Indef_Tree_slope_bound_single_lift
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Module NumberField Formalism.HN
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree
attribute [instance] SlopeBoundParameters.fPl SlopeBoundParameters.dimNeZero
attribute [instance] SlopeBoundLiftData.fι SlopeBoundLiftData.nι
namespace Formalism.L2.Indef.Tree
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] {Bs : DefBase K}
    {Df : DefSide Bs} (Ca Cb Cf Cc C1 Cm Cn : ℝ) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hCf : 0 ≤ Cf) (hCc : 0 ≤ Cc)
    (hC1 : 0 ≤ C1) (hCm : 0 ≤ Cm) (S : IndefData Df) (Zs : IndefScale Bs) (CH : ℝ) (P : SlopeBoundParameters)
    (F : Bs.J → SlopeBoundLiftData K P) (XWr : ∀ j, InfinitePlace K → Matrix (Fin (S.dW j)) (Fin (S.dW j)) ℂ)
    (hKL : LeafKL P) (hCN : LeafCN P) (hFE : LeafFE P) (hDi : LeafDiff P) (hNo : LeafNorm P)
    (hPg : PageParams P) (hFa : ∀ j, FacParams Cf (F j)) (hDF : ∀ j, LeafDegFlat Cc (F j))
    (hEx : ∀ j, LeafExport Cf (F j)) (hCu : ∀ j, LeafCut (F j)) (hSB : ∀ j, LeafShareBad (F j))
    (hBR : ∀ j, LeafBadRows (F j)) (hMN : ∀ j, LeafMuN (F j)) (hLa : ∀ j, LeafLam (F j))
    (hRe : ∀ j, LeafRecord (XWr j) (S.M j) (F j)) (hN2 : ∀ j, LeafNote2 Cn (F j))
    (hMe : ∀ j, LeafMeasure Cm (D := S.D) (S.XW j) (XWr j) (S.M j) P)
    (hDef : ∀ j, (F j).q' = 0 → LeafDef C1 Cf (F j))
    (hRo : ∀ j, (F j).q' ≠ 0 → LeafRoot (F j)) (hFl : ∀ j, (F j).q' ≠ 0 → LeafFlat Cf (F j))
    (hDg : ∀ j, (F j).q' ≠ 0 → LeafDeg (F j)) (hRh : ∀ j, (F j).q' ≠ 0 → LeafRho (F j))
    (hSh : ∀ j, (F j).q' ≠ 0 → LeafShare (F j)) (hSm : ∀ j, (F j).q' ≠ 0 → LeafSmall (F j))
    (hMs : ∀ j, (F j).q' ≠ 0 → LeafMeans Ca Cb (F j)) (hHS : ∀ j, (F j).q' ≠ 0 → LeafHS (F j))
    (hSu : ∀ j, (F j).q' ≠ 0 → LeafSum (F j)) (hI13 : ∀ j, (F j).q' ≠ 0 → CrudeSizeBound (F j))
    (hEp : ∀ j, (F j).q' ≠ 0 → LeafEps (F j)) (hDs : ∀ j, (F j).q' ≠ 0 → LeafDescent (F j))
    (hPh : ∀ j, (F j).q' ≠ 0 → LeafPh (F j)) (hGm : ∀ j, (F j).q' ≠ 0 → LeafGmin (F j))
    (hCP : ∀ j, (F j).q' ≠ 0 → CompParams Ca Cb (F j))
    (hD : 0 < S.D) (hdW : ∀ j, S.dW j = S.D) (hF : S.Frames) (hT : ScaleTies Zs P F) :
    S.L3 (Zs.num (slopeBoundConstant Ca Cb Cf Cc C1 Cm) CH) := by
  obtain ⟨-, -, -, hmain, hunit, -⟩ := hT
  intro j
  have key := slope_bound_single_lift Ca Cb Cf Cc C1 Cm Cn hCa hCb hCf hCc hC1 hCm (S.dW j) S.D hD (hdW j) (S.XW j) (XWr j)
    (S.M j) (hF.2.2 j) P (F j) hKL hCN hFE hDi hNo hPg (hFa j) (hDF j) (hEx j) (hCu j) (hSB j) (hBR j) (hMN j)
    (hLa j) (hRe j) (hN2 j) (hMe j) (hDef j)
    (fun hq => ⟨hRo j hq, hFl j hq, hDg j hq, hRh j hq, hSh j hq, hSm j hq, hMs j hq, hHS j hq, hSu j hq,
      hI13 j hq, hEp j hq, hDs j hq, hPh j hq, hGm j hq, hCP j hq⟩)
  show Formalism.DivisionValues.lcv (S.XW j) (S.M j) / (S.D : ℝ) ≤ Zs.l3m j + slopeBoundConstant Ca Cb Cf Cc C1 Cm * Zs.l3u
  rw [hmain j, hunit]
  exact key
end Formalism.L2.Indef.Tree
