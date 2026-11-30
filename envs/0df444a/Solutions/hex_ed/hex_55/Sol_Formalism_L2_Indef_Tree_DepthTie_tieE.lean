-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.DepthTie.tieE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:53:19.363303+00:00
-- url     : https://prove2.me/submissions/72574f8b-4bf3-45bb-9a19-9c62a5706ca9

import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_4e.hex_f0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_VwEqZeroOfNotMem
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_f1.hex_70.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCondPf
import Definitions.hex_f0.hex_73.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthTie
import Theorems.hex_e3.hex_dc.Thm_Formalism_L2_Indef_Tree_DepthTie_ramw_eq_below
import Theorems.hex_e2.hex_f4.Thm_Formalism_L2_Indef_Tree_DepthTie_one_le_ramOver_below
import Theorems.hex_44.hex_54.Thm_Formalism_L2_Indef_Tree_DepthTie_nuStar_nonneg
import Theorems.hex_15.hex_33.Thm_Formalism_L2_Indef_Tree_DepthTie_bad_iff
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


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
theorem _root_.solution (hE : ∀ v j, O.E v j = EAt (Xo := Xo (ι j)) (c := c) (LL := K) Dd v (ι j))
    (hT : O.T = ((Dd.Q.T : ℕ) : ℝ)) (hpr : O.g1 = Dd.Q.g1 ∧ O.g2 = Dd.Q.g2 ∧ O.q1 = Dd.Q.q1 ∧ O.dd = Dd.Q.dd ∧ O.sm = Dd.Q.sm) :
    TieE O (e1 c) (e2 c) (nuT Xo c Dd ι) := by
  have key : ∀ v : HeightOneSpectrum (𝓞 K), 1 ≤ e1 c v ∧ 1 ≤ e2 c v ∧ ramw v = (e1 c v : ℤ) * (e2 c v : ℤ) ∧
      ∀ j, (O.E v j : ℤ) ≤ (e1 c v : ℤ) *
        ⌈(e2 c v : ℝ) * O.T * (nuT Xo c Dd ι v j + if plc v ∈ O.Bad then 1 else 0)⌉ := by
    intro v
    classical
    obtain ⟨h1, h2⟩ := one_le_ramOver_below (F := c.F) v
    refine ⟨h1, h2, ramw_eq_below (F := c.F) v, fun j => ?_⟩
    have hb : (if Dd.Q.IsBad (resCharOf (placeBelow (K := c.F) v)) then (1 : ℝ) else 0) =
        (if plc v ∈ O.Bad then 1 else 0) := by
      by_cases h : plc v ∈ O.Bad
      · rw [if_pos h, if_pos ((bad_iff c Dd O hpr v).2 h)]
      · rw [if_neg h, if_neg (fun h' => h ((bad_iff c Dd O hpr v).1 h'))]
    have hnn := nuStar_nonneg Xo c Dd ι v j
    have hbn : (0 : ℝ) ≤ (if plc v ∈ O.Bad then 1 else 0) := by split_ifs <;> norm_num
    have hc : (0 : ℤ) ≤ ⌈(e2 c v : ℝ) * O.T * (nuT Xo c Dd ι v j + if plc v ∈ O.Bad then 1 else 0)⌉ := by
      apply Int.ceil_nonneg
      have hT0 : (0 : ℝ) ≤ O.T := by rw [hT]; positivity
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hT0) (add_nonneg hnn hbn)
    rw [hE v j]
    unfold EAt expE DepPage.eLam
    rw [hb]
    rw [Nat.cast_mul, Int.natCast_toNat_eq_self.2 (by rw [← hT]; exact hc)]
    rw [← hT]
    rfl
  intro w _
  exact ⟨key w, key (conjPl w)⟩
end Formalism.L2.Indef.Tree.DepthTie
