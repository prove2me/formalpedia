-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.T0.concl_of_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:50:18.15528+00:00
-- url     : https://prove2.me/submissions/387be182-f016-4985-8c7a-4de62a30a3d6

import Definitions.hex_a9.hex_ae.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_QlenEqZeroOfLe
import Definitions.hex_eb.hex_61.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_Thm0ConclOf
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Definitions.hex_a7.hex_92.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ConclOfHyp
import Theorems.hex_04.hex_fa.Thm_Formalism_MainNotions_Gaps_T0_thm0Concl
import Theorems.hex_1d.hex_b0.Thm_Formalism_MainNotions_Gaps_T0_theta_le_msup_of_hyp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.T0
theorem _root_.solution (large₂ : SizeData₂ D) (X : PJ D B P j) (H : KHyp) (C2 A2 CR Bx CT : ℝ) (S : Scal B)
    (ka wL wF : WeightFamilies.Wt D j) (T nP nW : ℕ) (h0 : ℝ) (nus : HeightOneSpectrum (𝓞 B.KO) → ℝ) (β : ℝ)
    (r : HeightOneSpectrum (𝓞 B.KO) → ℝ)
    (hH : Hyp large₂ X H C2 A2 CR Bx CT S ka wL wF T nP nW h0 nus)
    (hc : 0 ≤ cc D large₂ H.Cc H.Ac H.CRc wL)
    (hr0 : ∀ la, 0 ≤ r la) (hrs : Summable (fun la => r la * X.lN la)) (hrb : (∑' la, r la * X.lN la) ≤ β)
    (hloc : ∀ la (e : ℕ), (T : ℝ) * nus la ≤ (e : ℝ) →
      ∃ L : LocDat X ka la, L.Ok S wL wF T e ∧ L.err T (cc D large₂ H.Cc H.Ac H.CRc wL) ≤ r la) :
    Concl X S ka wL wF T nus β := by
  have hT : 1 ≤ T := by
    obtain ⟨_, hS, _⟩ := hH
    exact (hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : 0 < T)
  exact thm0Concl large₂ X H S ka wL wF T nus β r hH.2.2.2.1 hT hc
    (theta_le_msup_of_hyp X S hH) hr0 hrs hrb hloc
end Formalism.MainNotions.Gaps.T0
