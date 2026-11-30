-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.gens_totalDegree_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:55:20.523637+00:00
-- url     : https://prove2.me/submissions/2933fbf6-9080-42d7-8922-a1ea277dc46e

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_3e.hex_d8.Thm_Formalism_MainNotions_G_CountingStatementReduction_totalDegree_pol_le
import Theorems.hex_1b.hex_2b.Thm_Formalism_MainNotions_G_CountingStatementReduction_totalDegree_xi_le
import Theorems.hex_59.hex_b4.Thm_Formalism_MainNotions_G_CountingStatementReduction_totalDegree_pair_le
import Theorems.hex_ec.hex_20.Thm_Formalism_MainNotions_G_CountingStatementReduction_totalDegree_Xpow_le
import Theorems.hex_51.hex_d7.Thm_Formalism_MainNotions_G_CountingStatementReduction_lettersAt_deg_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {O : Type} [CommRing O] [IsDomain O] {N r : ℕ}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution [NeZero r] (D : BlockData N) (j : Fin D.T.t → ℕ) (jp : ℕ) (hl : D.LevelOK j jp)
    (x : MvPolynomial (BVar N r D.T.t) (KK O)) (hx : x ∈ D.gens O (r := r) j jp) : x.totalDegree ≤ degBound D := by
  obtain ⟨y, hy, g, hg, rfl⟩ := hx
  have hy1 : y ∈ Pol (KK O) r (D.lettersAt j jp).deg := hy.1.1
  have h1 : (∏ i, D.Ehat O (r := r) i ^ j i).totalDegree ≤ ∑ i, D.LL.deg (D.letterAt (D.T.pos i)) * 2 := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    exact Nat.mul_le_mul (hl.1 i).1 (totalDegree_pair_le _ _ _ _)
  have h2 : (D.Eplus O (r := r) ^ jp).totalDegree ≤ D.B * 2 := by
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    exact Nat.mul_le_mul (hl.2.trans (min_le_right _ _)) (totalDegree_pair_le _ _ _ _)
  have h3 : (∏ i, (X (scalZ N r D.T.t (Fin.castSucc i)) : MvPolynomial (BVar N r D.T.t) (KK O)) ^ D.T.z i).totalDegree ≤
      ∑ i, D.T.z i :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => totalDegree_Xpow_le _ _)
  have h4 : ((X (scalZ N r D.T.t (Fin.last D.T.t)) : MvPolynomial (BVar N r D.T.t) (KK O)) ^ D.zPlus).totalDegree ≤
      D.zPlus := totalDegree_Xpow_le _ _
  have h5 : (rename (chainEmb N r D.T.t) y).totalDegree ≤ ∑ a, D.LL.deg a :=
    (MvPolynomial.totalDegree_rename_le _ _).trans ((totalDegree_pol_le _ y hy1).trans
      (Finset.sum_le_sum fun a _ => lettersAt_deg_le D j jp a))
  have h6 : g.totalDegree ≤ D.B := (totalDegree_xi_le _ _ g hg).trans (Nat.sub_le _ _)
  unfold degBound
  refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ h6)
  refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ h5)
  refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ h4)
  refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ h3)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)
end Formalism.MainNotions.G.CountingStatementReduction
