-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.FamilyHypotheses.hypCP_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:33:26.24031+00:00
-- url     : https://prove2.me/submissions/b6912338-2635-4f7b-a022-f87dec7cf6f7

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_2e.hex_75.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GlobalFamilyData
import Definitions.hex_13.hex_1c.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsC
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Theorems.hex_52.hex_c9.Thm_Formalism_MainNotions_Gaps_FamilyHypotheses_hypC_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Geo NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.FamilyHypotheses
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
variable (F : ShimFam D G Lev) (I : Type) (dat : I → Dat D Lev) (hI : ∀ i, (dat i).Indef) (iW : ℕ → I)
  (hiW : ∀ j, 1 ≤ j → j < D.R.m → dat (iW j) = datW D F.κg j)
namespace Formalism.MainNotions.Gaps.FamilyHypotheses
theorem _root_.solution {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D} {p : ℕ} {large₂ : SizeData₂ D} {H : KHyp} {C2 A2 CR CT : ℝ} (hown : OwnPr D p)
    (hS : ScalStP F I dat hI iW hiW hinj EX p large₂ H C2 A2 CR CT) (h2n : IntegralityAtPrime F I dat hI iW hiW hinj EX p large₂ H C2 A2 CR CT)
    (hI4 : FourthHypothesisIndexBound F I dat hI iW hiW large₂ H C2 A2 CR CT)
    (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (ka wL wF : WeightFamilies.Wt D j) (T nP nW : ℕ) (h0 : ℝ)
    (nus : HeightOneSpectrum (𝓞 (toWeightFamilies F).KO) → ℝ)
    (hp : HypPage large₂ (toWeightAlgebra F I dat hI iW hiW j h1 h2) H C2 A2 CR CT ka wL wF T nP nW h0) (hc : SupBoundPageRows D large₂ ka)
    (hH1 : Formalism.MainNotions.Gaps.EtaleWeightGaps.WeightedPrimeSumBoundAlt large₂ (toWeightAlgebra F I dat hI iW hiW j h1 h2) wL nus) :
    Formalism.MainNotions.Gaps.EtaleWeightGaps.HypC large₂ (toWeightAlgebra F I dat hI iW hiW j h1 h2) H C2 A2 CR 0 CT
      (Formalism.MainNotions.DIV.Cons.scalOfP (toWeightFamilies F) hinj EX p ka wL wF T) ka wL wF T nP nW h0 nus :=
  (hypC_iff ..).2 ⟨hp, hS hown j h1 h2 ka wL wF T nP nW h0 hp hc, hH1, h2n hown j h1 h2 ka wL wF T nP nW h0 hp,
    hI4 j h1 h2 ka wL wF T nP nW h0 hp⟩
end Formalism.MainNotions.Gaps.FamilyHypotheses
