-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.gens_totalDegree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:42:28.972061+00:00
-- url     : https://prove2.me/submissions/27b9d94b-4321-4727-a443-b373c9f4198a

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Theorems.hex_ee.hex_30.Thm_Formalism_MainNotions_ColumnSystems_Pf_totalDegree_Ehat
import Theorems.hex_39.hex_7d.Thm_Formalism_MainNotions_ColumnSystems_Pf_totalDegree_Eplus
import Theorems.hex_83.hex_56.Thm_Formalism_MainNotions_ColumnSystems_Pf_totalDegree_chPol
import Theorems.hex_06.hex_d5.Thm_Formalism_MainNotions_ColumnSystems_Pf_totalDegree_xi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {O : Type} [CommRing O] [IsDomain O] {N r : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution [NeZero r] (D : BlockData N) (j : Fin D.T.t → ℕ) (jp : ℕ) (hl : D.LevelOK j jp)
    (x : MvPolynomial (BVar N r D.T.t) (KK O)) (hx : x ∈ D.gens O (r := r) j jp) : x.totalDegree ≤ degBound D := by
  obtain ⟨y, hy, g, hg, rfl⟩ := hx
  have hy1 : y.totalDegree ≤ ∑ a, D.LL.deg a := by
    have h1 : y ∈ chPol (KK O) r (D.lettersAt j jp) := hy.1.1
    refine (totalDegree_chPol _ y h1).trans (Finset.sum_le_sum fun a _ => ?_)
    show D.LL.deg a - _ - _ ≤ D.LL.deg a
    omega
  have hg1 : g.totalDegree ≤ D.B := (totalDegree_xi _ _ g hg).trans (Nat.sub_le _ _)
  have hE : (∏ i, D.Ehat O (r := r) i ^ j i).totalDegree ≤ ∑ i, D.LL.deg (D.letterAt (D.T.pos i)) * 2 := by
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    exact Nat.mul_le_mul (hl.1 i).1 (totalDegree_Ehat D i)
  have hP : (D.Eplus O (r := r) ^ jp).totalDegree ≤ D.B * 2 := by
    refine (totalDegree_pow _ _).trans ?_
    exact Nat.mul_le_mul (le_trans hl.2 (min_le_right _ _)) (totalDegree_Eplus D)
  have hZ : (∏ i, (X (scalZ N r D.T.t (Fin.castSucc i)) : MvPolynomial (BVar N r D.T.t) (KK O)) ^ D.T.z i).totalDegree ≤
      ∑ i, D.T.z i := by
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [totalDegree_X, mul_one]
  have hX : ((X (scalZ N r D.T.t (Fin.last D.T.t)) : MvPolynomial (BVar N r D.T.t) (KK O)) ^ D.zPlus).totalDegree ≤
      D.zPlus := by
    refine (totalDegree_pow _ _).trans ?_
    rw [totalDegree_X, mul_one]
  have hr : (rename (chainEmb N r D.T.t) y).totalDegree ≤ ∑ a, D.LL.deg a := (totalDegree_rename_le _ _).trans hy1
  unfold degBound
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ hg1)
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ hr)
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ hX)
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ hZ)
  exact (totalDegree_mul _ _).trans (Nat.add_le_add hE hP)
end Formalism.MainNotions.ColumnSystems.Pf
