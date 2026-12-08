-- Prove2me | solution 1 for GlobalTheory.FinPtsGen.mem_of_finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T02:45:46.571006+00:00
-- url     : https://prove2.me/submissions/ff6421e7-a0b4-4b37-8ddf-10b65ac0a497

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralBasisOfLatticeAtPlaceStable
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_13.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteUnitaryPointsMemOfLevelAndSplitPlace
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_0b.hex_be.Thm_GlobalTheory_IdemModTwo_cA_fj
import Theorems.hex_e0.hex_6b.Thm_GlobalTheory_IdemModTwo_isSplitIdem_iff
import Theorems.hex_69.hex_fa.Thm_GlobalTheory_IdemModTwo_pl_mul_pl
import Theorems.hex_da.hex_fa.Thm_GlobalTheory_IdemModTwo_singleV_mul
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b7.hex_8a.Thm_GlobalTheory_LatVac_evalV_singleV_same
import Theorems.hex_74.hex_f2.Thm_GlobalTheory_MovedSplit_exists_splitAt
import Theorems.hex_08.hex_3a.Thm_GlobalTheory_SplitCharTrivial_cutA_mul
import Theorems.hex_50.hex_f6.Thm_GlobalTheory_SplitCharTrivial_mt_cutA
import Theorems.hex_e0.hex_2c.Thm_GlobalTheory_SplitCharTrivial_mt_ext
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_06.hex_22.Thm_GlobalTheory_WeilTieCompare_isSplitIdem_iff
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FinPtsGen
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts IsDedekindDomain NumberField
open GlobalTheory.IdemModTwo GlobalTheory.Member GlobalTheory.UnRep GlobalTheory.UnitarySplit GlobalTheory.SplitCharTrivial
open scoped TensorProduct
variable {D : D7} {V : HSp D} (H : Subgroup (GA D V))
namespace GlobalTheory.FinPtsGen
theorem _root_.solution (hs : ∀ e, IsSplitIdem D e → ∀ g, Formalism.L2.Theta.SuppAt e V g → g ∈ H)
    (S : Finset (HeightOneSpectrum (𝓞 D.host.F))) (hS : ∀ v ∈ S, SplitPl (cF D) v) :
    ∀ g : GA D V, (∑ v ∈ S, pl D v) • (Formalism.L2.Theta.mt V g - 1) = Formalism.L2.Theta.mt V g - 1 → g ∈ H := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro g hg
    rw [Finset.sum_empty, zero_smul] at hg
    rw [show g = 1 from mt_ext (sub_eq_zero.1 hg.symm)]
    exact one_mem H
  | insert v S hv ih =>
    intro g hg
    obtain ⟨e, he⟩ := GlobalTheory.MovedSplit.exists_splitAt D v (hS v (Finset.mem_insert_self _ _))
    have hp : pl D v * pl D v = pl D v := by
      rw [← map_mul, singleV_mul, GlobalTheory.SplitIdem.evalV_singleV_same, one_mul]
    have hp' : (1 - pl D v) * (1 - pl D v) = 1 - pl D v := by linear_combination hp
    have hσ : cA D (pl D v) = pl D v := cA_fj D _
    have hσ' : cA D (1 - pl D v) = 1 - pl D v := by rw [map_sub, map_one, hσ]
    have hq : pl D v * ∑ w ∈ S, pl D w = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun w hw => pl_mul_pl fun h => hv (h ▸ hw)
    rw [Finset.sum_insert hv] at hg
    rw [← cutA_mul V _ hp hσ hp' hσ' g]
    refine mul_mem (hs e ((isSplitIdem_iff e).2 ⟨v, he⟩) _ ?_)
      (ih (fun w hw => hS w (Finset.mem_insert_of_mem hw)) _ ?_)
    · intro i j
      rw [mt_cutA, add_sub_cancel_left, he.2.2, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hp]
    · rw [mt_cutA, add_sub_cancel_left, smul_smul]
      conv_rhs => rw [← hg, smul_smul]
      congr 1
      linear_combination hp
end GlobalTheory.FinPtsGen
