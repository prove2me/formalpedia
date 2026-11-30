-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.liftb_good_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:43:27.532485+00:00
-- url     : https://prove2.me/submissions/e0800565-da2b-4327-8d71-ba7826205c09

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_44.hex_a5.Thm_Formalism_MainNotions_LiftingTheory_liftb_letE_mem
import Theorems.hex_e3.hex_9f.Thm_Formalism_MainNotions_LiftingTheory_liftb_split
import Theorems.hex_b2.hex_4e.Thm_Formalism_MainNotions_LiftingTheory_liftb_le_Mmax
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_2e.hex_52.Thm_Formalism_MainNotions_LiftingTheory_liftb_Q_unit
import Theorems.hex_15.hex_7a.Thm_Formalism_MainNotions_LiftingTheory_liftb_one_add_X_unit
import Theorems.hex_5f.hex_0c.Thm_Formalism_MainNotions_LiftingTheory_liftb_unit_bij
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
attribute [local instance] liftb_modZ
attribute [local instance] liftb_towZO liftb_towZA
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution [NeZero n] (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (hc : IsCrys PD T.ρ)
    (Mi hi : ZMod n → ℕ) (h2 : Formalism.MainNotions.DeltaInvariantLattices.p2 W T) (h5 : Formalism.MainNotions.DeltaInvariantLattices.p5 W T Mi hi)
    (hQ : ∃ w : LetA O n, W.γA W.gam W.Q = w * W.Q ∧ w - 1 ∈ Ideal.span {W.X}) :
    liftb_Good W T (Mmax n Mi) := by
  have hγN : ∀ x ∈ W.N T, ∃ x' ∈ W.N T, W.γ T x - x = W.X • x' := by
    intro x hx
    obtain ⟨x', hx', h⟩ := h2.2.2 x hx
    exact ⟨x', hx', h.symm⟩
  refine ⟨?_, hγN, ?_, hc⟩
  · intro x hx
    rw [liftb_split W T x, map_sum, Finset.smul_sum]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    have h := h5.1 (j + 1) ((letE j : LetA O n) • x)
      (by rw [add_sub_cancel_right]; exact liftb_letE_mem W T j hx)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (liftb_le_Mmax Mi (j + 1))
    rw [hd, add_comm, pow_add, mul_smul]
    exact (W.N T).smul_mem _ h
  · intro y hy
    obtain ⟨w, hw, hw1⟩ := hQ
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hw1
    generalize Mmax n Mi = M at hy ⊢
    have hwU : IsUnit w := by
      have : w = 1 + W.X * t := by rw [mul_comm, ht]; ring
      rw [this]
      exact liftb_one_add_X_unit W t
    obtain ⟨wi, hwi⟩ := (hwU.pow M).exists_left_inv
    obtain ⟨c0, hc0⟩ : (w - 1) ∣ (w ^ M - 1) := by simpa using sub_dvd_pow_sub_pow w 1 M
    have hc : wi = 1 + W.X * (-(wi * t * c0)) := by
      have h1 : wi - 1 = -(wi * (w ^ M - 1)) := by rw [mul_sub, hwi]; ring
      have h2 : wi = 1 + -(wi * (w ^ M - 1)) := by rw [← h1]; ring
      rw [hc0, ← ht] at h2
      calc wi = 1 + -(wi * (t * W.X * c0)) := h2
        _ = 1 + W.X * (-(wi * t * c0)) := by ring
    obtain ⟨n', hn', hγ⟩ := hγN (W.Q ^ M • y) hy
    have e1 : W.γ T (W.Q ^ M • y) = (w ^ M * W.Q ^ M) • W.γ T y := by
      rw [liftb_γ_smul, map_pow, hw, mul_pow]
    have e2 : W.Q ^ M • W.γ T y = wi • (W.Q ^ M • y + W.X • n') := by
      have : W.γ T (W.Q ^ M • y) = W.Q ^ M • y + W.X • n' := by rw [← hγ]; abel
      rw [← this, e1, smul_smul, ← mul_assoc, hwi, one_mul]
    set c := -(wi * t * c0) with hcdef
    have hn'' : c • (W.Q ^ M • y) + wi • n' ∈ W.N T :=
      (W.N T).add_mem ((W.N T).smul_mem _ hy) ((W.N T).smul_mem _ hn')
    have hbij := liftb_unit_bij W T (W.Q ^ M) (by rw [map_pow]; exact (liftb_Q_unit W).pow M)
    obtain ⟨y', hy'⟩ := hbij.2 (c • (W.Q ^ M • y) + wi • n')
    have hy'' : W.Q ^ M • y' = c • (W.Q ^ M • y) + wi • n' := hy'
    refine ⟨y', by rw [hy'']; exact hn'', ?_⟩
    apply hbij.1
    change W.Q ^ M • (W.γ T y - y) = W.Q ^ M • (W.X • y')
    rw [smul_comm (W.Q ^ M) W.X y', hy'', smul_sub, e2]
    have e3 : wi • (W.Q ^ M • y + W.X • n') =
        (1 + W.X * c) • (W.Q ^ M • y) + W.X • (wi • n') := by
      rw [← hc, smul_add, smul_comm wi W.X n']
    rw [e3, add_smul, one_smul, mul_smul, smul_add]
    abel
end Formalism.MainNotions.LiftingTheory
