-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.t44
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:56:55.053121+00:00
-- url     : https://prove2.me/submissions/558acb6c-72d9-4624-9cb6-b084e4e4ff25

import Definitions.hex_b1.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultiplicityAtIdentity
import Definitions.hex_a8.hex_10.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SymmetricFamilySpan
import Definitions.hex_49.hex_14.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Lemma44IdentityOfRawTail
import Theorems.hex_76.hex_34.Thm_Formalism_MainNotions_ColumnSystems_Pf_wj_smul_pow
import Theorems.hex_f5.hex_72.Thm_Formalism_MainNotions_ColumnSystems_Pf_clean_mono
import Theorems.hex_55.hex_34.Thm_Formalism_MainNotions_ColumnSystems_Pf_clean_smul_pow
import Theorems.hex_26.hex_8a.Thm_Formalism_MainNotions_ColumnSystems_Pf_ssg_int
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 Cde CE1 CE2 : ℝ}
    (X : Loc) [NeZero X.m] [Fact X.p.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra (WF X.p X.n') O] (S : UniformizedDVR X.p O) (mm : ℝ)
    (g : Matrix (Fin (X.m + 1)) (Fin (X.m + 1)) (WF X.p X.n')) (hRT : RawTailBody C0 Cde CE1 CE2 X O S.w mm g) :
    ∀ n : ℕ, n ≤ X.c → ∀ (o : ℕ),
      ∀ σ ∈ SSg O C0 Cde CE1 CE2 X (mm + (n : ℝ) * ka1 X) (((X.c - n : ℕ) : ℝ) * ka1 X) o,
      ∃ F, IsCleanAwayFromPlane X O S.w g o F ∧ InWj S.w (liftSubst X.p X.n' O S.w 1 (hhLetters X.TT) g F - σ) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn o σ hσ
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · refine ⟨0, (cleanSub X O S.w g o).zero_mem, ?_⟩
      rw [map_zero, zero_sub]
      exact (wjSub S.w 0).neg_mem (ssg_int S.w hσ)
    ·
      let M : Submodule O (MvPolynomial ((X.TT × Bool) × Fin (X.m + 1)) (KK O)) :=
        { carrier := {σ | ∃ F, IsCleanAwayFromPlane X O S.w g o F ∧
            InWj S.w (liftSubst X.p X.n' O S.w 1 (hhLetters X.TT) g F - σ) n}
          add_mem' := by
            rintro σ σ' ⟨F, hF, hFσ⟩ ⟨F', hF', hFσ'⟩
            refine ⟨F + F', (cleanSub X O S.w g o).add_mem hF hF', ?_⟩
            rw [map_add, add_sub_add_comm]
            exact (wjSub S.w n).add_mem hFσ hFσ'
          zero_mem' := by
            refine ⟨0, (cleanSub X O S.w g o).zero_mem, ?_⟩
            rw [map_zero, sub_zero]
            exact (wjSub S.w n).zero_mem
          smul_mem' := by
            rintro a σ ⟨F, hF, hFσ⟩
            refine ⟨a • F, (cleanSub X O S.w g o).smul_mem a hF, ?_⟩
            rw [AlgHom.map_smul_of_tower, ← smul_sub]
            exact (wjSub S.w n).smul_mem a hFσ }
      have hle : SSg O C0 Cde CE1 CE2 X (mm + (n : ℝ) * ka1 X) (((X.c - n : ℕ) : ℝ) * ka1 X) o ≤ M := by
        refine Submodule.span_le.2 ?_
        rintro σ ⟨β, hβ, ho, s, hs, rfl⟩
        obtain ⟨raw, τ, hraw, hτ, hcong⟩ := hRT n hn1 hn β hβ s hs
        have hF : ∀ ε ∈ Finset.Ico 1 n, ∃ F, IsCleanAwayFromPlane X O S.w g (ordFam C0 CE1 CE2 X β + ε) F ∧
            InWj S.w (liftSubst X.p X.n' O S.w 1 (hhLetters X.TT) g F - τ ε) (n - ε) := by
          intro ε hε
          have h1 := (Finset.mem_Ico.1 hε).1
          have h2 := (Finset.mem_Ico.1 hε).2
          exact ih (n - ε) (by omega) (by omega) _ _ (hτ ε hε)
        choose! Fe hFe1 hFe2 using hF
        refine ⟨raw - ∑ ε ∈ Finset.Ico 1 n, (S.w ^ ε) • Fe ε, ?_, ?_⟩
        · refine clean_mono ho ((cleanSub X O S.w g _).sub_mem hraw ?_)
          exact (cleanSub X O S.w g _).sum_mem fun ε hε => clean_smul_pow (hFe1 ε hε)
        · have e1 : liftSubst X.p X.n' O S.w 1 (hhLetters X.TT) g (raw - ∑ ε ∈ Finset.Ico 1 n, (S.w ^ ε) • Fe ε) -
              symFam (KK O) X.p C0 CE1 CE2 X β s =
              (liftSubst X.p X.n' O S.w 1 (hhLetters X.TT) g raw - symFam (KK O) X.p C0 CE1 CE2 X β s -
                ∑ ε ∈ Finset.Ico 1 n, (S.w ^ ε) • τ ε) -
              ∑ ε ∈ Finset.Ico 1 n, (S.w ^ ε) • (liftSubst X.p X.n' O S.w 1 (hhLetters X.TT) g (Fe ε) - τ ε) := by
            rw [map_sub, map_sum]
            simp only [AlgHom.map_smul_of_tower, smul_sub, Finset.sum_sub_distrib]
            ring
          rw [e1]
          refine (wjSub S.w n).sub_mem hcong ((wjSub S.w n).sum_mem fun ε hε => ?_)
          have h2 := (Finset.mem_Ico.1 hε).2
          have := wj_smul_pow (hFe2 ε hε) ε
          rwa [Nat.sub_add_cancel h2.le] at this
      exact hle hσ
end Formalism.MainNotions.ColumnSystems.Pf
