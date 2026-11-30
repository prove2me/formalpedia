-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.DepthTie.sprimeRam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:33:55.054132+00:00
-- url     : https://prove2.me/submissions/f8c5181f-51d0-4e2b-a550-f938af4e8cd8

import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_4e.hex_f0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_VwEqZeroOfNotMem
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_f1.hex_70.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCondPf
import Definitions.hex_f0.hex_73.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthTie
import Theorems.hex_e4.hex_62.Thm_Formalism_L2_Indef_Tree_DepthTie_resChar_below
import Theorems.hex_a3.hex_ec.Thm_Formalism_L2_Indef_Tree_DepthTie_vw_nonneg_of_isIntegral
import Theorems.hex_a9.hex_d3.Thm_Formalism_L2_Indef_Tree_DepthTie_nnK_isIntegral
import Theorems.hex_cf.hex_34.Thm_Formalism_L2_Indef_Tree_DepthTie_Nsig_ne_zero
import Theorems.hex_6b.hex_eb.Thm_Formalism_L2_Indef_Tree_DepthTie_vw_sig
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_05.hex_44.Thm_Formalism_EigenvalueLevelCeiling_plc_conjPl
import Theorems.hex_25.hex_02.Thm_Formalism_EigenvalueLevelCeiling_plc_prime
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_18.hex_f5.Thm_PI_UnitaryGroupMassFormula_UnipVal_Main_plc_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthTie
open NumberField IsDedekindDomain
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.DIV Formalism.BasicNotions Formalism.L2.Indef.Tree.DepthCond
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H}
  {Dw : ℕ → Datum H} (Xo : ∀ j, Moduli (Dw j) l) (c : Coeff l) [StarRing (𝓞 E)] (Dd : DepData E)
variable {K : Type} [Field K] [NumberField K] [StarRing K] [Algebra (𝓞 c.F) (𝓞 K)]
  [Algebra.IsIntegral (𝓞 c.F) (𝓞 K)] [Algebra (𝓞 E) K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
  (O : OnObj S P oc) (ι : Bs.J → ℕ)
namespace Formalism.L2.Indef.Tree.DepthTie
theorem _root_.solution (hT : O.T = ((Dd.Q.T : ℕ) : ℝ))
    (hpr : O.g1 = Dd.Q.g1 ∧ O.g2 = Dd.Q.g2 ∧ O.q1 = Dd.Q.q1 ∧ O.dd = Dd.Q.dd ∧ O.sm = Dd.Q.sm)
    (hσ : ∀ v j, O.σ v j = sigAt (Dw := Dw (ι j)) (H := H) (LL := K) Dd (ι j)) (hsp : PiSplit (H := H) Dd)
    (hprime : Dd.Q.g1.Prime ∧ Dd.Q.g2.Prime ∧ Dd.Q.q1.Prime ∧ Dd.Q.dd.Prime)
    (hqg : O.q1 ≠ O.g1 ∧ O.q1 ≠ O.g2 ∧ O.dd ≠ O.g1 ∧ O.dd ≠ O.g2) :
    SprimeRam O (s1T Xo c Dd O ι) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hpr
  have key : ∀ v j, (plc v = O.q1 ∨ plc v = O.dd) → 0 ≤ s1T Xo c Dd O ι v j := by
    intro v j hv
    have hn1 : plc v ≠ Dd.Q.g1 := by
      rw [← h1]; rcases hv with h | h <;> rw [h]; exacts [hqg.1, hqg.2.2.1]
    have hn2 : plc v ≠ Dd.Q.g2 := by
      rw [← h2]; rcases hv with h | h <;> rw [h]; exacts [hqg.2.1, hqg.2.2.2]
    have hs : sWT Xo c Dd ι v j = (Dd.Q.cP (DF (Dw (ι j)) (Dd.aL (ι j))) (plc v) : ℝ) := by
      unfold sWT nuT nuWT nuStarAt DepPage.nuN e2
      rw [resChar_below (F := c.F) v, if_neg hn1, if_neg hn2]
      ring
    set N := Nsig Dd.Q (DF (Dw (ι j)) (Dd.aL (ι j))) (DF (Dw (ι j)) (Dd.aF (ι j))) with hNdef
    have hN : N ≠ 0 := Nsig_ne_zero Dd.Q hprime _ _
    have : Fact (plc v).Prime := ⟨plc_prime v⟩
    have hdvd : (plc v) ^ ((Dd.Q.T : ℕ) * Dd.Q.cP (DF (Dw (ι j)) (Dd.aL (ι j))) (plc v)) ∣ N := by
      rw [hNdef]
      unfold Nsig DepPage.Z1
      refine Dvd.dvd.mul_left ?_ _
      rcases hv with h | h
      · rw [h, h3]
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow _ (Nat.le_add_right _ _)) _) _
      · rw [h, h4]
        exact Dvd.dvd.mul_left (pow_dvd_pow _ (Nat.le_add_right _ _)) _
    have hle : ((Dd.Q.T : ℕ) : ℝ) * (Dd.Q.cP (DF (Dw (ι j)) (Dd.aL (ι j))) (plc v) : ℝ) ≤ (padicValNat (plc v) N : ℝ) := by
      exact_mod_cast (padicValNat_dvd_iff_le hN).1 hdvd
    have hnn0 : (0 : ℝ) ≤ (vw v (nnKAt (H := H) (LL := K) Dd (ι j)) : ℝ) :=
      by exact_mod_cast vw_nonneg_of_isIntegral v _ (nnK_isIntegral Dd (ι j))
    have he := ramw_pos v
    unfold s1T
    rw [hs, hσ v j, vw_sig Dd hsp hprime v, add_div, mul_div_cancel_right₀ _ he.ne', hT]
    have : 0 ≤ (vw v (nnKAt (H := H) (LL := K) Dd (ι j)) : ℝ) / (ramw v : ℝ) := div_nonneg hnn0 he.le
    linarith
  intro w _ hw j
  refine ⟨key w j hw, key (conjPl w) j ?_⟩
  rw [plc_conjPl]; exact hw
end Formalism.L2.Indef.Tree.DepthTie
