-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.card_pathIndex_weight_mem_eq_mul_choose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:08:15.235026+00:00
-- url     : https://prove2.me/submissions/2be4828a-9a88-4a4c-ac79-f4677c55bac1

import Definitions.hex_61.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestSplit
import Definitions.hex_18.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_CardPathIndexWeightMemEqMulChoose
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.InvariantFactorPaths.GelfandTsetlinBases
variable {n : ℕ}
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (hC : CountCont) {i N : ℕ} (hi : i ≤ N) (isVec : ℕ → Bool) (B : ℕ → ℕ) (pi : Set (Fin n → ℤ)) :
    Nat.card {x : PathIdx n N isVec B // (x.1.1 i) ∈ pi} =
      Nat.card {x : PathIdx n i isVec B // (x.1.1 i) ∈ pi} *
        ∏ l ∈ Finset.Ico i N, (n + B l - 1).choose (B l) := by
  set c : ℕ := ∏ l ∈ Finset.Ico i N, (n + B l - 1).choose (B l) with hc
  have e : ∀ P : PathsWithInitialLettersEndingIn n i isVec B pi,
      Nonempty ({x // ExponentSetCounting.ContP i N isVec B (P.1 i) x} ≃ {x // ExponentSetCounting.ContP i i isVec B (P.1 i) x} × Fin c) := by
    intro P
    have hP : Antitone (P.1 i) := P.2.1.2.1 i le_rfl
    obtain ⟨f1, c1⟩ := hC n i N isVec B (P.1 i) hi hP
    obtain ⟨f2, c2⟩ := hC n i i isVec B (P.1 i) le_rfl hP
    have f1' : Finite {x // ExponentSetCounting.ContP i N isVec B (P.1 i) x} := f1
    have f2' : Finite {x // ExponentSetCounting.ContP i i isVec B (P.1 i) x} := f2
    have c1' : Nat.card {x // ExponentSetCounting.ContP i N isVec B (P.1 i) x} = dGT n (P.1 i) * c := c1
    have c2' : Nat.card {x // ExponentSetCounting.ContP i i isVec B (P.1 i) x} = dGT n (P.1 i) := by
      have : Nat.card {x // ExponentSetCounting.ContP i i isVec B (P.1 i) x} = _ := c2
      simpa using this
    apply Finite.card_eq.1
    rw [Nat.card_prod, c1', c2', Nat.card_fin]
  rw [Nat.card_congr (pathIndexSplitEquiv hi isVec B pi),
    Nat.card_congr (Equiv.sigmaCongrRight fun P => (e P).some),
    ← Nat.card_congr (Equiv.sigmaProdDistrib _ _), Nat.card_prod, Nat.card_fin,
    ← Nat.card_congr (pathIndexSplitEquiv le_rfl isVec B pi)]
end Formalism.MainNotions.G.ColumnFamilies
