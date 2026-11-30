-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.Kon.orbit_of_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:43:42.051037+00:00
-- url     : https://prove2.me/submissions/5b31ced7-dc8a-4920-a923-ae5d9a713a85

import Mathlib
import Definitions.hex_17.hex_59.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsElliptic
import Definitions.hex_50.hex_00.Def_Development_DiscreteGroups_GlobalIrreducibility_OrbitOfAgree
import Theorems.hex_bb.hex_c0.Thm_DiscreteGroups_sglob_DzType_Kon_card_bad_le
import Theorems.hex_a8.hex_a8.Thm_DiscreteGroups_sglob_DzType_Kon_bad_of_deg
import Theorems.hex_66.hex_2c.Thm_DiscreteGroups_sglob_DzType_Kon_char_pow_period
import Theorems.hex_6b.hex_ab.Thm_DiscreteGroups_sglob_DzType_Kon_exists_elliptic
import Theorems.hex_cd.hex_41.Thm_DiscreteGroups_sglob_DzType_Kon_norm_fo_le
import Theorems.hex_d2.hex_ae.Thm_DiscreteGroups_sglob_DzType_Kon_sum_fo_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5d.hex_d7.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_units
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
open Polynomial GlobalTheory.GLq GlobalTheory.Published
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
variable {g : ℕ} [Fact g.Prime] {n : ℕ} {K : Type} [Field K] [Algebra (ZMod g) K]
namespace DiscreteGroups.sglob.DzType.Kon
theorem _root_.solution (hn : 2 ≤ n) (hbig : 16 * n ^ 2 < g) (hK : Nat.card K = g ^ n) (θ θ' : Kˣ →* ℂˣ)
    (hθ : IsRegularChar g n θ)
    (h : ∀ z : Kˣ, (∃ y : Gn g n, Irreducible (y : Mt g n).charpoly ∧ aeval (z : K) (y : Mt g n).charpoly = 0) →
      fo g n θ z = fo g n θ' z) : ∃ i < n, θ' = θ ^ g ^ i := by
  classical
  have hgp : g.Prime := Fact.out
  have hg : 1 < g := hgp.one_lt
  have hn0 : 0 < n := by omega
  have hKpos : 0 < Nat.card K := by rw [hK]; exact pow_pos hgp.pos _
  have : Finite K := Nat.finite_of_card_ne_zero hKpos.ne'
  let _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = g ^ n := by rw [← Nat.card_eq_fintype_card, hK]
  have : FiniteDimensional (ZMod g) K := Module.Finite.of_finite
  have hfr : Module.finrank (ZMod g) K = n := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod g) (V := K)
    rw [ZMod.card, hcard] at h1
    exact (Nat.pow_right_injective hgp.two_le h1).symm
  by_contra hno
  push_neg at hno
  have hne : ∀ i < n, ∀ j < n, θ ^ g ^ i ≠ θ' ^ g ^ j := by
    intro i hi j hj heq
    apply hno ((i + (n - j)) % n) (Nat.mod_lt _ hn0)
    have e1 : θ' = (θ' ^ g ^ j) ^ g ^ (n - j) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hj.le, char_pow_period hcard θ' hgp.pos n, Nat.mod_self,
        pow_zero, pow_one]
    rw [e1, ← heq, ← pow_mul, ← pow_add, char_pow_period hcard θ hgp.pos]
  have hS' : ∑ z : Kˣ, fo g n θ z * fo g n θ' z⁻¹ = 0 := by
    rw [sum_fo_mul]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    rw [if_neg (hne i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj))]
  have hS : ∑ z : Kˣ, fo g n θ z * fo g n θ z⁻¹ = (n : ℂ) * (Fintype.card Kˣ : ℂ) := by
    rw [sum_fo_mul]
    have e : ∀ i ∈ Finset.range n, (∑ j ∈ Finset.range n,
        if θ ^ g ^ i = θ ^ g ^ j then (Fintype.card Kˣ : ℂ) else 0) = Fintype.card Kˣ := by
      intro i hi
      rw [Finset.sum_eq_single i]
      · rw [if_pos rfl]
      · intro j hj hji
        rw [if_neg (fun h' => hji (hθ i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h').symm)]
      · intro h'; exact absurd hi h'
    rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  set B := Finset.univ.filter fun z : Kˣ => ∃ i ∈ Finset.Icc 1 (n / 2), z ^ g ^ i = z with hB
  have hgood : ∀ z : Kˣ, z ∉ B → fo g n θ z⁻¹ = fo g n θ' z⁻¹ := by
    intro z hz
    apply h
    apply exists_elliptic hfr
    by_contra hd
    obtain ⟨i, hi, hzi⟩ := bad_of_deg hn0 hfr z⁻¹ hd
    apply hz
    simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨i, hi, ?_⟩
    rw [inv_pow] at hzi; exact inv_injective hzi
  have hdiff : (n : ℂ) * (Fintype.card Kˣ : ℂ) =
      ∑ z ∈ B, fo g n θ z * (fo g n θ z⁻¹ - fo g n θ' z⁻¹) := by
    rw [← hS, ← sub_zero (∑ z : Kˣ, fo g n θ z * fo g n θ z⁻¹), ← hS', ← Finset.sum_sub_distrib]
    rw [← Finset.sum_subset (Finset.subset_univ B)]
    · exact Finset.sum_congr rfl fun z _ => by ring
    · intro z _ hz; rw [hgood z hz]; ring
  have hnorm : (n : ℝ) * (Fintype.card Kˣ : ℝ) ≤ (B.card : ℝ) * ((n : ℝ) * (2 * n)) := by
    have h1 := congrArg norm hdiff
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast] at h1
    rw [h1]
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun z _ => ?_
    rw [norm_mul]
    refine mul_le_mul (norm_fo_le g n θ z) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (Nat.cast_nonneg _)
    linarith [norm_fo_le g n θ z⁻¹, norm_fo_le g n θ' z⁻¹]
  have hU : Fintype.card Kˣ = g ^ n - 1 := by rw [Fintype.card_units, hcard]
  have hnat : n * (g ^ n - 1) ≤ B.card * (n * (2 * n)) := by
    rw [← hU]; exact_mod_cast hnorm
  have h2 : g ^ n - 1 ≤ B.card * (2 * n) := by
    have : n * (g ^ n - 1) ≤ n * (B.card * (2 * n)) := by
      calc n * (g ^ n - 1) ≤ B.card * (n * (2 * n)) := hnat
        _ = n * (B.card * (2 * n)) := by ring
    exact Nat.le_of_mul_le_mul_left this hn0
  have hcB := card_bad_le (g := g) (n := n) (K := K)
  set m := n / 2 with hm
  have hm2 : 2 * m ≤ n := Nat.mul_div_le n 2
  have hmn : m + 1 ≤ n := by omega
  have h3 : g ^ n - 1 ≤ n * n * g ^ m := by
    calc g ^ n - 1 ≤ B.card * (2 * n) := h2
      _ ≤ (m * g ^ m) * (2 * n) := Nat.mul_le_mul_right _ hcB
      _ = (2 * m) * n * g ^ m := by ring
      _ ≤ n * n * g ^ m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm2)
  have h4 : g ^ m * g ≤ g ^ n := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right hgp.pos hmn
  have hgm : 0 < g ^ m := pow_pos hgp.pos _
  have h5 : g ^ m * (16 * n ^ 2 + 1) ≤ g ^ m * g := Nat.mul_le_mul_left _ hbig
  have h6 : n * n * g ^ m + 1 < g ^ n := by nlinarith
  omega
end DiscreteGroups.sglob.DzType.Kon
