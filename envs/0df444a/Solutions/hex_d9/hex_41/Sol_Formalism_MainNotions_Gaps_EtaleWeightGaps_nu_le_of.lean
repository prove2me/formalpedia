-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.nu_le_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:55:54.421577+00:00
-- url     : https://prove2.me/submissions/4c071f53-00b6-42ab-8ad8-02bf20df0f41

import Definitions.hex_e3.hex_d3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LenAtEqZeroOfSubsingleton
import Definitions.hex_a8.hex_ac.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_VEtNonnegOfTied
import Theorems.hex_04.hex_0e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_phiC_le_vEt
import Theorems.hex_5c.hex_d8.Thm_Formalism_MainNotions_Gaps_T0_phiC_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {large₂ : SizeData₂ D} {H : KHyp} {S : Scal B} {nus : HeightOneSpectrum (𝓞 B.KO) → ℝ}
    (hH1 : H1 large₂ X H S wL nus) (Q : LocalPointData G la) (ζ : PtsG G la) (c : ℝ) (hc : cc D large₂ H.Cc H.Ac H.CRc wL ≤ c)
    (hd1 : X.depth S.sW wL la (Q.y ζ) ≠ ⊤) (hd2 : X.depth S.sW wL la (Q.y ζ) ≠ ⊥)
    (hfin : j < D.R.m → X.vAt la (Q.y ζ) (X.inc _ G.et) ≠ ⊤)
    (hEt : j < D.R.m → 0 < G.iet ∧
      ∀ y : X.Pt la, ((2 * G.iet * X.phiC la y : ℝ) : EReal) ≤ X.vAt la y (X.inc _ G.et)) :
    Q.nu S ζ ≤ nus la + max 0 c * vEt Q ζ := by
  have h1 := hH1.2.2.2 la (Q.y ζ)
  rw [← EReal.coe_toReal hd1 hd2, EReal.coe_le_coe_iff] at h1
  have h2 := Formalism.MainNotions.Gaps.T0.phiC_nonneg X la (Q.y ζ)
  have h3 := phiC_le_vEt Q ζ hfin hEt
  have h4 : cc D large₂ H.Cc H.Ac H.CRc wL * X.phiC la (Q.y ζ) ≤ max 0 c * X.phiC la (Q.y ζ) :=
    mul_le_mul_of_nonneg_right (hc.trans (le_max_right _ _)) h2
  have h5 : max 0 c * X.phiC la (Q.y ζ) ≤ max 0 c * vEt Q ζ := mul_le_mul_of_nonneg_left h3 (le_max_left _ _)
  unfold LocalPointData.nu
  linarith
end Formalism.MainNotions.Gaps.EtaleWeightGaps
