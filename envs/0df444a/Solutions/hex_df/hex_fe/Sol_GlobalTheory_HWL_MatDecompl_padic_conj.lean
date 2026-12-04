-- Prove2me | solution 1 for GlobalTheory.HWL.MatDecompl.padic_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:32:08.715281+00:00
-- url     : https://prove2.me/submissions/d9d020ea-e322-40a3-9524-bf45a25aab1c

import Mathlib
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfPrecomplete
import Theorems.hex_0a.hex_bd.Thm_GlobalTheory_HWL_MatDecompl_isUnit_of_mul_eq
import Theorems.hex_d2.hex_7a.Thm_GlobalTheory_HWL_MatDecompl_map_pow_smul
import Theorems.hex_33.hex_0f.Thm_GlobalTheory_HWL_MatDecompl_map_natCast_smul
import Theorems.hex_26.hex_3c.Thm_GlobalTheory_HWL_MatDecompl_mem_of_pow_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_27.hex_40.Thm_GlobalTheory_Cyc_AveragingRankOne_step
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step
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
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.FrobDescent
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.MatDecompl
variable {E A R : Type} [CommRing E] [CommRing A] [CommRing R] {n : Type} [Fintype n]
  [DecidableEq n] {ι : A →+* R} {p : ℕ} {t : R}
namespace GlobalTheory.HWL.MatDecompl
theorem _root_.solution {φ : R →+* R} {io : E →+* R} {S : Subring R} (hφS : ∀ x ∈ S, φ x ∈ S)
    (hioS : ∀ e, io e ∈ S) (hsat : ∀ x, (p : R) * x ∈ S → x ∈ S)
    (hJ : ∀ x : R, IsUnit (1 + (p : R) * x))
    (sep : ∀ x : R, (∀ k : ℕ, (p : R) ^ k ∣ x) → x = 0)
    (compS : ∀ x : ℕ → R, (∀ i, x i ∈ S) → ∃ y ∈ S, ∀ k : ℕ, ∃ r,
      y - ∑ i ∈ Finset.range k, (p : R) ^ i * x i = (p : R) ^ k * r)
    (compE : ∀ x : ℕ → E, ∃ y, ∀ k : ℕ, ∃ r,
      y - ∑ i ∈ Finset.range k, (p : E) ^ i * x i = (p : E) ^ k * r)
    (F : Matrix n n R) (hF : F ∈ matS S) (e : Matrix n n E) (r₀ : Matrix n n R)
    (he : F = io.mapMatrix e + (p : R) • r₀)
    (hL : ∀ y ∈ matS S, ∃ z ∈ matS S, ∃ (d : Matrix n n E) (r : Matrix n n R),
      y + io.mapMatrix e * φ.mapMatrix z - z * io.mapMatrix e = io.mapMatrix d + (p : R) • r) :
    ∃ e', Conj φ S F (io.mapMatrix e') := by
  have hpS : ∀ (k : ℕ), ∀ z ∈ matS S, (p : R) ^ k • z ∈ matS (n := n) S :=
    fun k z hz i j => mul_mem (pow_mem (natCast_mem S p) k) (hz i j)
  let Inv : ℕ → Matrix n n R → Matrix n n E → Prop := fun k V D =>
    V ∈ matS S ∧ ∃ v d ρ, V = 1 + (p : R) • v ∧ D = e + (p : E) • d ∧
      F * φ.mapMatrix V - V * io.mapMatrix D = (p : R) ^ (k + 1) • ρ
  have step : ∀ k V D, ∃ z d', Inv k V D →
      z ∈ matS S ∧ Inv (k + 1) (V + (p : R) ^ (k + 1) • z) (D + (p : E) ^ (k + 1) • d') := by
    intro k V D
    by_cases h : Inv k V D
    swap
    · exact ⟨0, 0, fun h' => absurd h' h⟩
    obtain ⟨hV, v, d, ρ, hv, hd, hρ⟩ := h
    have hρS : ρ ∈ matS S := mem_of_pow_smul hsat (k + 1) _ (hρ ▸ sub_mem
      (mul_mem hF (show φ.mapMatrix V ∈ matS S from fun i j => hφS _ (hV i j)))
      (mul_mem hV (show io.mapMatrix D ∈ matS S from fun i j => hioS _)))
    obtain ⟨z, hz, d', r, hr⟩ := hL ρ hρS
    refine ⟨z, d', fun _ => ⟨hz, add_mem hV (hpS _ _ hz), v + (p : R) ^ k • z,
      d + (p : E) ^ k • d', r + r₀ * φ.mapMatrix z - v * io.mapMatrix d' - z * io.mapMatrix d -
        (p : R) ^ k • (z * io.mapMatrix d'), ?_, ?_, ?_⟩⟩
    · rw [hv]; module
    · rw [hd]; module
    · have h2 : F * φ.mapMatrix z =
          io.mapMatrix e * φ.mapMatrix z + (p : R) • (r₀ * φ.mapMatrix z) := by
        rw [he, add_mul, smul_mul_assoc]
      have h3 : V * io.mapMatrix d' = io.mapMatrix d' + (p : R) • (v * io.mapMatrix d') := by
        rw [hv, add_mul, smul_mul_assoc, one_mul]
      have h4 : z * io.mapMatrix D = z * io.mapMatrix e + (p : R) • (z * io.mapMatrix d) := by
        rw [hd, map_add, map_natCast_smul, mul_add, mul_smul_comm]
      simp only [map_add, map_pow_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      linear_combination (norm := module) hρ + (p : R) ^ (k + 1) • hr + (p : R) ^ (k + 1) • h2 -
        (p : R) ^ (k + 1) • h3 - (p : R) ^ (k + 1) • h4
  choose z d hstep using step
  let q : ℕ → Matrix n n R × Matrix n n E := fun k => Nat.rec (1, e) (fun k x =>
    (x.1 + (p : R) ^ (k + 1) • z k x.1 x.2, x.2 + (p : E) ^ (k + 1) • d k x.1 x.2)) k
  have hq : ∀ k, Inv k (q k).1 (q k).2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨one_mem _, 0, 0, r₀, by simp [q], by simp [q], ?_⟩
      change F * φ.mapMatrix 1 - 1 * io.mapMatrix e = _
      rw [map_one, mul_one, one_mul, he, zero_add, pow_one, add_sub_cancel_left]
    | succ k ih => exact (hstep k _ _ ih).2
  have hs : ∀ k, (q k).1 = 1 + (p : R) • ∑ i ∈ Finset.range k, (p : R) ^ i • z i (q i).1 (q i).2 ∧
      (q k).2 = e + (p : E) • ∑ i ∈ Finset.range k, (p : E) ^ i • d i (q i).1 (q i).2 := by
    intro k
    induction k with
    | zero => simp [q]
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, smul_add, smul_add, ← add_assoc,
        ← add_assoc, ← ih.1, ← ih.2, smul_smul, smul_smul, ← pow_succ', ← pow_succ']
      exact ⟨rfl, rfl⟩
  choose s hsS a ha using fun i j =>
    compS (fun k => z k (q k).1 (q k).2 i j) fun k => (hstep k _ _ (hq k)).1 i j
  choose σ b hb using fun i j => compE fun k => d k (q k).1 (q k).2 i j
  have ha' : ∀ k, 1 + (p : R) • Matrix.of s =
      (q k).1 + (p : R) ^ (k + 1) • Matrix.of fun i j => a i j k := fun k => by
    have : Matrix.of s - ∑ i ∈ Finset.range k, (p : R) ^ i • z i (q i).1 (q i).2 =
        (p : R) ^ k • Matrix.of fun i j => a i j k := Matrix.ext fun i j => by
      rw [Matrix.sub_apply, Matrix.sum_apply]; exact ha i j k
    linear_combination (norm := module) (p : R) • this - (hs k).1
  have hb' : ∀ k, e + (p : E) • Matrix.of σ =
      (q k).2 + (p : E) ^ (k + 1) • Matrix.of fun i j => b i j k := fun k => by
    have : Matrix.of σ - ∑ i ∈ Finset.range k, (p : E) ^ i • d i (q i).1 (q i).2 =
        (p : E) ^ k • Matrix.of fun i j => b i j k := Matrix.ext fun i j => by
      rw [Matrix.sub_apply, Matrix.sum_apply]; exact hb i j k
    linear_combination (norm := module) (p : E) • this - (hs k).2
  refine ⟨e + (p : E) • Matrix.of σ, 1 + (p : R) • Matrix.of s,
    add_mem (one_mem _) (by simpa using hpS 1 (Matrix.of s) hsS),
    isUnit_of_mul_eq hJ (mul_one _), ?_⟩
  rw [← sub_eq_zero]
  refine Matrix.ext fun i j => sep _ fun k => ?_
  obtain ⟨-, -, -, ρ, -, -, hρ⟩ := hq k
  rw [ha' k, hb' k]
  generalize (Matrix.of fun i j => a i j k) = a'
  generalize (Matrix.of fun i j => b i j k) = b'
  have : F * φ.mapMatrix ((q k).1 + (p : R) ^ (k + 1) • a') - ((q k).1 + (p : R) ^ (k + 1) • a') *
      io.mapMatrix ((q k).2 + (p : E) ^ (k + 1) • b') = (p : R) ^ k • (p : R) •
        (ρ + F * φ.mapMatrix a' - (q k).1 * io.mapMatrix b' - a' * io.mapMatrix (q k).2 -
          (p : R) ^ (k + 1) • (a' * io.mapMatrix b')) := by
    simp only [map_add, map_pow_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    linear_combination (norm := module) hρ
  rw [this]
  exact ⟨_, rfl⟩
end GlobalTheory.HWL.MatDecompl
