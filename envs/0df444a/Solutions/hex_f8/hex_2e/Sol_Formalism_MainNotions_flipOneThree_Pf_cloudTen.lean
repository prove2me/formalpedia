-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.cloudTen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:06:35.493533+00:00
-- url     : https://prove2.me/submissions/d3079800-f03d-4397-933d-f466ca050d18

import Definitions.hex_0f.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LamPolySmulRight
import Definitions.hex_00.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ProdMemHten
import Theorems.hex_17.hex_a8.Thm_Formalism_MainNotions_flipOneThree_Pf_prod_mem_Hten
import Theorems.hex_68.hex_b1.Thm_Formalism_MainNotions_flipOneThree_Pf_prod_mem_Vsp
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b7.hex_36.Thm_Formalism_MainNotions_G_LatticeSystems_lb_zpow_sum
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d7.hex_58.Thm_Formalism_MainNotions_flipOneThree_Pf_Ar_one
import Theorems.hex_64.hex_1d.Thm_Formalism_MainNotions_flipOneThree_Pf_KP_tensorMap
import Theorems.hex_5f.hex_61.Thm_Formalism_MainNotions_flipOneThree_Pf_famD_lat
import Theorems.hex_6d.hex_05.Thm_Formalism_MainNotions_flipOneThree_Pf_lamAt_anti
import Theorems.hex_b9.hex_8f.Thm_Formalism_MainNotions_flipOneThree_Pf_lamPoly_add_left
import Theorems.hex_f6.hex_d5.Thm_Formalism_MainNotions_flipOneThree_Pf_lamPoly_add_right
import Theorems.hex_74.hex_54.Thm_Formalism_MainNotions_flipOneThree_Pf_lamPoly_mem
import Theorems.hex_52.hex_21.Thm_Formalism_MainNotions_flipOneThree_Pf_lamPoly_prod
import Theorems.hex_f1.hex_03.Thm_Formalism_MainNotions_flipOneThree_Pf_lamPoly_smul_left
import Theorems.hex_b1.hex_a0.Thm_Formalism_MainNotions_flipOneThree_Pf_lamPoly_smul_right
import Theorems.hex_ae.hex_30.Thm_Formalism_MainNotions_flipOneThree_Pf_lamPoly_zero_left
import Theorems.hex_16.hex_f2.Thm_Formalism_MainNotions_flipOneThree_Pf_prod_bE_smul
import Theorems.hex_d0.hex_f5.Thm_Formalism_MainNotions_flipOneThree_Pf_tensorLat_mul
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {p n' : ℕ} (R : RS p n') (m : ℕ) (lam0 H Hp ze lo lo' : Fin n' → Fin (m + 1) → ℤ)
    (dlam : IsDominant lam0) (dH : IsDominant H) (dHp : IsDominant Hp) (dze : IsDominant ze) (dlo : IsDominant lo)
    (dlo' : IsDominant lo') (hadd1 : ∀ s, lamAt Hp s = lamAt H s + lamAt ze s)
    (hadd2 : ∀ s, lamAt lam0 s = lamAt H s + lamAt lo s) (d : Fin n' → ℚ) (κ : Fin n' → ℕ)
    (hpos : ∀ s, PosOK R m (lamAt lam0 s) (lamAt H s) (lamAt Hp s) (lamAt ze s) (lamAt lo s) (lamAt lo' s) (d s) (κ s))
    (hCO : CartanOnto) (hIso : CloudIsoP) :
    ∃ (mH : Vsp R.Kf H →ₗ[R.Kf] Vsp R.Kf ze →ₗ[R.Kf] Vsp R.Kf Hp)
      (mU : Vsp R.Kf H →ₗ[R.Kf] Vsp R.Kf lo →ₗ[R.Kf] Vsp R.Kf lam0)
      (abelian₂ : Vsp R.Kf lam0 →ₗ[R.Kf] Vsp R.Kf lo' →ₗ[R.Kf] Vsp R.Kf Hp),
      (∀ M : Fin n' → Submodule R.O (Fin (m + 1) → R.Kf), (∀ s, IsLattice R.O (M s)) →
        (∀ F ∈ toV H (Hten R.O H M), ∀ z ∈ toV ze (Hten R.O ze M), mH F z ∈ toV Hp (Hten R.O Hp M)) ∧
        (∀ F ∈ toV H (Hten R.O H M), ∀ z ∈ toV lo (Hten R.O lo M), mU F z ∈ toV lam0 (Hten R.O lam0 M)) ∧
        (∀ v ∈ toV lam0 (Hten R.O lam0 M), ∀ z ∈ toV lo' (Hten R.O lo' M), abelian₂ v z ∈ toV Hp (Hten R.O Hp M))) ∧
      ∀ gs : Fin n' → Matrix (Fin (m + 1)) (Fin (m + 1)) R.Kf, (∀ s, IsUnit (gs s).det) →
        ∃ (nb : ℕ) (z0 : Vsp R.Kf ze) (s : Fin nb → Vsp R.Kf lo) (s' : Fin nb → Vsp R.Kf lo') (ka : Fin nb → ℕ),
          (nb : ℚ) = ∏ s, d s ∧ (∀ b, ka b ≤ ∑ s, κ s) ∧
          (∀ a' b F, abelian₂ (mU F (s b)) (s' a') = if a' = b then ((p : R.Kf) ^ ka b) • mH F z0 else 0) ∧
          ∀ c : R.Kf, c ≠ 0 →
            (c ^ Ar 1 ze) • z0 ∈ toV ze (Hten R.O ze (famD R.O gs c)) ∧
            (∀ b, (c ^ Ar 1 lo) • s b ∈ toV lo (Hten R.O lo (famD R.O gs c))) ∧
            (∀ a', (c ^ Ar 1 lo') • s' a' ∈ toV lo' (Hten R.O lo' (famD R.O gs c))) ∧
            (∀ F, mH F ((c ^ Ar 1 ze) • z0) ∈ toV Hp (Hten R.O Hp (famD R.O gs c)) →
              F ∈ toV H (Hten R.O H (famD R.O gs c))) := by
  classical
  haveI : IsFractionRing R.O R.Kf := R.std.1.frac_O
  have hw : Irreducible R.w := R.std.2.1
  have hH0 : ∀ (a b : Fin (m + 1) → ℤ), Antitone a → Antitone b →
      ∀ Λ : Submodule R.O (Fin (m + 1) → R.Kf), IsLattice R.O Λ →
        ∀ F ∈ H0 R.O m a Λ, ∀ G ∈ H0 R.O m b Λ, F * G ∈ H0 R.O m (a + b) Λ := by
    intro a b ha hb Λ hΛ F hF G hG
    rw [hCO R.O R.Kf m a b Λ hΛ ha hb]
    exact Submodule.subset_span ⟨F, hF, G, hG, rfl⟩
  unfold PosOK at hpos
  choose Ls hA hB hC using hpos
  obtain ⟨T, hT⟩ := KP.tensorMap (K := R.Kf) (S := Fin n')
    (fun s => (blockEmb R.Kf s).toLinearMap ∘ₗ Ls s)
  have hT' : ∀ Q : Fin n' → MvPolynomial (Bool × (Fin (m + 1) × Fin (m + 1))) R.Kf,
      T (∏ s, rename (fun x => (s, x)) (Q s)) = ∏ s, blockEmb R.Kf s (Ls s (Q s)) := fun Q => hT Q
  have hLV : ∀ V ∈ Vsp R.Kf lam0, ∀ W ∈ Vsp R.Kf lo', lamPoly T V W ∈ Vsp R.Kf Hp := by
    unfold Vsp
    refine lamPoly_mem T Ls hT' _ _ _ (fun s v hv t ht => ?_)
    simp only [if_pos (lamAt_anti lam0 dlam s)] at hv
    simp only [if_pos (lamAt_anti lo' dlo' s)] at ht
    simp only [if_pos (lamAt_anti Hp dHp s)]
    exact hA s v hv t ht
  refine ⟨mulV H ze Hp dH dze dHp hadd1, mulV H lo lam0 dH dlo dlam hadd2,
    LinearMap.mk₂ R.Kf (fun V W => (⟨lamPoly T V.1 W.1, hLV _ V.2 _ W.2⟩ : Vsp R.Kf Hp))
      (fun a b c => Subtype.ext (lamPoly_add_left T _ _ _))
      (fun c a b => Subtype.ext (lamPoly_smul_left T c _ _))
      (fun a b c => Subtype.ext (lamPoly_add_right T _ _ _))
      (fun c a b => Subtype.ext (lamPoly_smul_right T c _ _)), ?_, ?_⟩
  · intro M hM
    refine ⟨fun F hF z hz => ?_, fun F hF z hz => ?_, fun v hv z hz => ?_⟩
    · have hF' : F.1 ∈ tensorLat R.O R.Kf (fun s => H0 R.O m (lamAt H s) (M s)) := hF
      have hz' : z.1 ∈ tensorLat R.O R.Kf (fun s => H0 R.O m (lamAt ze s) (M s)) := hz
      show F.1 * z.1 ∈ tensorLat R.O R.Kf (fun s => H0 R.O m (lamAt Hp s) (M s))
      refine tensorLat_mul _ _ _ (fun s f hf g hg => ?_) _ hF' _ hz'
      rw [hadd1 s]
      exact hH0 _ _ (lamAt_anti H dH s) (lamAt_anti ze dze s) (M s) (hM s) f hf g hg
    · have hF' : F.1 ∈ tensorLat R.O R.Kf (fun s => H0 R.O m (lamAt H s) (M s)) := hF
      have hz' : z.1 ∈ tensorLat R.O R.Kf (fun s => H0 R.O m (lamAt lo s) (M s)) := hz
      show F.1 * z.1 ∈ tensorLat R.O R.Kf (fun s => H0 R.O m (lamAt lam0 s) (M s))
      refine tensorLat_mul _ _ _ (fun s f hf g hg => ?_) _ hF' _ hz'
      rw [hadd2 s]
      exact hH0 _ _ (lamAt_anti H dH s) (lamAt_anti lo dlo s) (M s) (hM s) f hf g hg
    · have hv' : v.1 ∈ tensorLat R.O R.Kf (fun s => H0 R.O m (lamAt lam0 s) (M s)) := hv
      have hz' : z.1 ∈ tensorLat R.O R.Kf (fun s => H0 R.O m (lamAt lo' s) (M s)) := hz
      show lamPoly T v.1 z.1 ∈ tensorLat R.O R.Kf (fun s => H0 R.O m (lamAt Hp s) (M s))
      exact lamPoly_mem T Ls hT' _ _ _ (fun s v' hv'' t ht => hB s (M s) (hM s) v' hv'' t ht) _ hv' _ hz'
  · intro gs hgs
    choose nb z0 sv sv' ka hnb hka hmul hcc using fun s => hC s (gs s) (hgs s)
    let e : Fin (∏ s, nb s) ≃ ((s : Fin n') → Fin (nb s)) := finPiFinEquiv.symm
    have key : ∀ f ∈ Vsp R.Kf H, ∀ a' b : Fin (∏ s, nb s),
        lamPoly T (f * ∏ s, blockEmb R.Kf s (sv s (e b s))) (∏ s, blockEmb R.Kf s (sv' s (e a' s))) =
          if a' = b then ((p : R.Kf) ^ (∑ s, ka s (e b s))) • (f * ∏ s, blockEmb R.Kf s (z0 s)) else 0 := by
      intro f hf a' b
      unfold Vsp tensorLat at hf
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨G, hG, rfl⟩ := hx
        have hGs : ∀ s, G s ∈ dualWeyl R.Kf (m + 1) (m + 1) (nuOf (lamAt H s)) := fun s => by
          have h := hG s
          simp only [if_pos (lamAt_anti H dH s)] at h
          exact h
        rw [show (∏ s, blockEmb R.Kf s (G s)) * ∏ s, blockEmb R.Kf s (sv s (e b s)) =
            ∏ s, blockEmb R.Kf s (G s * sv s (e b s)) by
          rw [← Finset.prod_mul_distrib]; simp only [map_mul]]
        rw [lamPoly_prod T Ls hT']
        by_cases hab : a' = b
        · subst hab
          have hfac : ∀ s, Ls s (blockEmb R.Kf true (G s * sv s (e a' s)) * blockEmb R.Kf false (sv' s (e a' s))) =
              ((p : R.Kf) ^ ka s (e a' s)) • (z0 s * G s) := fun s => by
            rw [hmul s _ _ _ (hGs s), if_pos rfl]
          rw [if_pos rfl]
          simp only [hfac]
          rw [prod_bE_smul, Finset.prod_pow_eq_pow_sum]
          congr 1
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun s _ => by rw [map_mul, mul_comm]
        · rw [if_neg hab]
          have hex : ∃ s, e a' s ≠ e b s := by
            by_contra hcon
            push_neg at hcon
            exact hab (e.injective (funext hcon))
          obtain ⟨s0, hs0⟩ := hex
          apply Finset.prod_eq_zero (Finset.mem_univ s0)
          rw [hmul s0 _ _ _ (hGs s0), if_neg hs0, map_zero]
      | zero => simp only [zero_mul, lamPoly_zero_left, smul_zero, ite_self]
      | add x y _ _ hx hy =>
        rw [add_mul, lamPoly_add_left, hx, hy]
        split_ifs
        · rw [add_mul, smul_add]
        · rw [add_zero]
      | smul c x _ hx =>
        rw [smul_mul_assoc, lamPoly_smul_left, hx]
        split_ifs
        · rw [smul_mul_assoc, smul_comm]
        · rw [smul_zero]
    refine ⟨∏ s, nb s,
      ⟨∏ s, blockEmb R.Kf s (z0 s), prod_mem_Vsp ze dze gs hgs z0 (fun s => (hcc s 1 one_ne_zero).1)⟩,
      fun b => ⟨∏ s, blockEmb R.Kf s (sv s (e b s)),
        prod_mem_Vsp lo dlo gs hgs _ (fun s => (hcc s 1 one_ne_zero).2.2.1 (e b s))⟩,
      fun a' => ⟨∏ s, blockEmb R.Kf s (sv' s (e a' s)),
        prod_mem_Vsp lo' dlo' gs hgs _ (fun s => (hcc s 1 one_ne_zero).2.2.2 (e a' s))⟩,
      fun b => ∑ s, ka s (e b s), ?_, ?_, ?_, ?_⟩
    · rw [Nat.cast_prod]
      exact Finset.prod_congr rfl fun s _ => hnb s
    · intro b
      exact Finset.sum_le_sum fun s _ => hka s _
    · intro a' b F
      obtain ⟨f, hf⟩ := F
      have hk := key f hf a' b
      split_ifs at hk ⊢ with hab
      · exact Subtype.ext hk
      · exact Subtype.ext hk
    · intro c hc
      refine ⟨?_, fun b => ?_, fun a' => ?_, fun F hF => ?_⟩
      · show (c ^ Ar 1 ze) • (∏ s, blockEmb R.Kf s (z0 s)) ∈ Hten R.O ze (famD R.O gs c)
        exact prod_mem_Hten ze gs c hc z0 (fun s => (hcc s c hc).1)
      · show (c ^ Ar 1 lo) • (∏ s, blockEmb R.Kf s (sv s (e b s))) ∈ Hten R.O lo (famD R.O gs c)
        exact prod_mem_Hten lo gs c hc _ (fun s => (hcc s c hc).2.2.1 (e b s))
      · show (c ^ Ar 1 lo') • (∏ s, blockEmb R.Kf s (sv' s (e a' s))) ∈ Hten R.O lo' (famD R.O gs c)
        exact prod_mem_Hten lo' gs c hc _ (fun s => (hcc s c hc).2.2.2 (e a' s))
      · show F.1 ∈ tensorLat R.O R.Kf (fun s => H0 R.O m (lamAt H s) (famD R.O gs c s))
        have hF' : F.1 * ((c ^ Ar 1 ze) • ∏ s, blockEmb R.Kf s (z0 s)) ∈
            tensorLat R.O R.Kf (fun s => H0 R.O m (lamAt Hp s) (famD R.O gs c s)) := hF
        rw [Ar_one, ← Formalism.MainNotions.G.LatticeSystems.lb_zpow_sum c hc, ← prod_bE_smul, mul_comm] at hF'
        simp only [hadd1] at hF'
        have h2 : F.1 ∈ tensorLat R.Kf R.Kf
            (fun s => if Antitone (lamAt H s) then dualWeyl R.Kf (m + 1) (m + 1) (nuOf (lamAt H s)) else ⊥) := F.2
        have hfun : (fun s => if Antitone (lamAt H s) then dualWeyl R.Kf (m + 1) (m + 1) (nuOf (lamAt H s)) else ⊥) =
            fun s => dualWeyl R.Kf (m + 1) (m + 1) (nuOf (lamAt H s)) :=
          funext fun s => if_pos (lamAt_anti H dH s)
        rw [hfun] at h2
        exact hIso R.O R.Kf R.w hw n' m (fun s => lamAt H s) (fun s => lamAt ze s) (lamAt_anti H dH)
          (lamAt_anti ze dze) (famD R.O gs c) (fun s => famD_lat R.O gs hgs c hc s)
          (fun s => c ^ lamAt ze s 0 • z0 s) (fun s => (hcc s c hc).1) (fun s => (hcc s c hc).2.1) F.1 h2 hF'
end Formalism.MainNotions.flipOneThree.Pf
