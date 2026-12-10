-- Prove2me | solution 1 for GlobalTheory.ClassRank.d_eq_of_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T10:48:39.275883+00:00
-- url     : https://prove2.me/submissions/99ad8ee1-0bc2-4aa6-9991-2aef8a14d8e9

import Mathlib
import Definitions.hex_bf.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FrobOrderSpec
import Definitions.hex_91.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRepsSurjective
import Definitions.hex_c0.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_DuCount
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Definitions.hex_3a.hex_fc.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsRec
import Definitions.hex_ac.hex_2b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_SelfDualAtColLevel
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Definitions.hex_24.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevB
import Definitions.hex_52.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_WeylDimShift
import Definitions.hex_27.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideCounting
import Definitions.hex_2a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharZeroOfSetting
import Theorems.hex_a8.hex_56.Thm_GlobalTheory_ClassRank_card_ssIdx_lamAt
import Theorems.hex_ae.hex_fd.Thm_GlobalTheory_ClassRank_exists_basis_HtupW
import Theorems.hex_c2.hex_e0.Thm_GlobalTheory_ClassRank_actHW
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_e5.hex_0d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_smul
import Theorems.hex_46.hex_b0.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_smul
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_8b.hex_fd.Thm_GlobalTheory_ClassRank_d_eq_card_mul
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.L2.G.Model
noncomputable section
open GlobalTheory GlobalTheory.ClassRank
variable {p : ℕ}
namespace GlobalTheory.ClassRank
theorem _root_.solution (G : GAtP p) [IsFractionRing G.O G.Kf] [CharZero G.Kf] (htriv : G.TrivStab)
    {X : Type} [Fintype X] (cl : G.comp → G.P.Tup → X)
    (hiff : ∀ i i' L L', G.P.IsLatTup L → G.P.IsLatTup L' →
      (cl i L = cl i' L' ↔ i = i' ∧ ∃ γ : (G.lev i).Γ, L' = (G.lev i).smul γ L))
    (hsurj : ∀ x, ∃ i L, G.P.IsLatTup L ∧ cl i L = x) :
    G.d = Fintype.card X * ∏ x : (Σ v : Fin G.P.nV, Fin (G.P.n' v)),
      Nat.card (ssIdx (G.P.m + 1) (G.P.m + 1) (nuOf (G.P.lam0 x.1 x.2))) := by
  classical
  choose idx tup hlat hcl using hsurj
  have hr : ∀ c, IsReps (G.lev c) (fun x : {x : X // idx x = c} => tup x.1) := by
    intro c
    refine ⟨fun x => hlat x.1, fun L hL => ?_, fun x y γ h => ?_⟩
    · obtain ⟨h1, γ, h2⟩ := (hiff _ _ _ _ (hlat (cl c L)) hL).1 (hcl (cl c L))
      generalize cl c L = x at h1 γ h2
      subst h1
      exact ⟨⟨x, rfl⟩, γ, h2⟩
    · obtain ⟨x, rfl⟩ := x
      obtain ⟨y, hy⟩ := y
      apply Subtype.ext
      show x = y
      rw [← hcl x, ← hcl y]
      exact (hiff _ _ _ _ (hlat x) (hlat y)).2 ⟨hy.symm, γ, h.symm⟩
  rw [d_eq_card_mul G (IsFractionRing.injective G.O G.Kf) htriv (actHW G) _ hr ?_ _ ?_, ← Fintype.card_sigma,
    Fintype.card_congr (Equiv.sigmaFiberEquiv idx)]
  · intro c x
    obtain ⟨Q, -, hQ⟩ := exists_basis_HtupW G _ (hlat x.1)
    rw [← hQ]
    exact Submodule.fg_span (Set.finite_range _)
  · intro c x
    obtain ⟨Q, hli, hQ⟩ := exists_basis_HtupW G _ (hlat x.1)
    rw [← hQ, finrank_span_eq_card hli, Fintype.card_pi]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [Fintype.card_fin, card_ssIdx_lamAt _ (G.P.dom y.1)]
end GlobalTheory.ClassRank
