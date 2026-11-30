-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_eq_zpow_mul_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:40:36.244047+00:00
-- url     : https://prove2.me/submissions/e009359c-7647-4197-bf18-ada87b0c14a8

import Mathlib
import Definitions.hex_98.hex_fc.Def_GroundTheory_PAdicHodge_SlopeDescentBounded
import Definitions.hex_97.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaFixedBridge
import Definitions.hex_cc.hex_73.Def_GroundTheory_PAdicHodge_ExtRobbaFixedUnif
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
import Theorems.hex_27.hex_e2.Thm_GroundTheory_PAdicHodge_eq_rpow_of_logConvex
import Theorems.hex_5c.hex_ee.Thm_GroundTheory_PAdicHodge_TeichLift_tildeOf_one
import Theorems.hex_8d.hex_ef.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_ofRad_of_fixed
import Theorems.hex_05.hex_2b.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extNorm_pow_of_fixed
import Theorems.hex_a4.hex_e2.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_tildeFrob_econToTilde
import Theorems.hex_42.hex_1c.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_mul
import Theorems.hex_82.hex_c4.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_pow_mul
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_fe.hex_b0.Thm_GroundTheory_PAdicHodge_TeichLift_DigLe_convAll
import Theorems.hex_da.hex_b9.Thm_GroundTheory_PAdicHodge_TeichLift_DigLe_gaussNorm_le
import Theorems.hex_9c.hex_8b.Thm_GroundTheory_PAdicHodge_TeichLift_IsUnitTerm_convAll
import Theorems.hex_51.hex_26.Thm_GroundTheory_PAdicHodge_TeichLift_IsUnitTerm_gaussNorm_mul_teich
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_32.hex_08.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow_zero
import Theorems.hex_f0.hex_b7.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_tildeFrob_tildeOf
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_bf.hex_5a.Thm_GroundTheory_PAdicHodge_TeichLift_econToTilde_injective
import Theorems.hex_50.hex_4b.Thm_GroundTheory_PAdicHodge_TeichLift_exists_gamma_of_extNorm_le
import Theorems.hex_62.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_exists_rpow_small
import Theorems.hex_61.hex_44.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_ofAll
import Theorems.hex_f3.hex_2d.Thm_GroundTheory_PAdicHodge_TeichLift_mem_Econ
import Theorems.hex_40.hex_04.Thm_GroundTheory_PAdicHodge_TeichLift_mem_int_iff
import Theorems.hex_ab.hex_6c.Thm_GroundTheory_PAdicHodge_TeichLift_norm_le_one_of_forall_weight_le
import Theorems.hex_09.hex_de.Thm_GroundTheory_PAdicHodge_TeichLift_tildeOf_congr
import Theorems.hex_b6.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_tildeOf_eq
import Theorems.hex_24.hex_1c.Thm_GroundTheory_PAdicHodge_TeichLift_tildeOf_mul
import Theorems.hex_74.hex_3d.Thm_P2M_GroundTheory_PAdicHodge_TeichLift__Ext_pow_eq_ofAll_b381a5ec6797
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution [CompleteSpace L] (ha : 0 < F.a) {z : Γ} (hz : z ∈ T.int)
    (hz1 : ‖T.red z‖ = 1) (hzφ : F.φ (T.π * z) = T.π * z) {x : T.RobbaTilde} (hx0 : x ≠ 0)
    (hx : F.tildeFrob x = x) :
    ∃ (c : ℤ) (u : Γ), u ∈ T.int ∧ ‖T.red u‖ = 1 ∧ F.φ u = u ∧
      ∃ h : T.ConvAll ((T.πB * algebraMap Γ T.B z) ^ c * algebraMap Γ T.B u),
        x = T.tildeOf _ h := by
  obtain ⟨σ, x₀, hxσ, hfix⟩ := F.exists_ofRad_of_fixed hx
  have hσ0 : (0 : ℝ) < σ := σ.2.1
  have hσ1 : (σ : ℝ) < 1 := σ.2.2
  have hx₀ : x₀ ≠ 0 := fun h => hx0 (by rw [← hxσ, h, map_zero])
  set Q : ℕ := p ^ F.a with hQ
  have hQ2 : 2 ≤ Q := by
    have := hp.out.two_le
    calc 2 ≤ p := this
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ F.a := Nat.pow_le_pow_right hp.out.pos ha

  let f : ℝ → ℝ := fun s => if h : 0 < s ∧ s ≤ σ then T.extNorm σ ⟨s, h.1, h.2⟩ x₀ else 0
  have hf : ∀ (s : ℝ) (h0 : 0 < s) (h1 : s ≤ σ), f s = T.extNorm σ ⟨s, h0, h1⟩ x₀ := by
    intro s h0 h1; simp only [f, dif_pos (And.intro h0 h1)]
  obtain ⟨c, hc⟩ := eq_rpow_of_logConvex hσ0 hσ1 hQ2 f
    (fun s h0 h1 => by rw [hf s h0 h1]; exact T.extNorm_pos hx₀ _)
    (fun s h0 h1 => by
      have hs1 : s ^ Q ≤ σ :=
        (pow_le_of_le_one h0.le (h1.trans hσ1.le) (by omega)).trans h1
      rw [hf _ (pow_pos h0 Q) hs1, hf s h0 h1]
      exact F.extNorm_pow_of_fixed hfix ⟨s, h0, h1⟩)
    (fun a r b t ha0 har hrb hbσ ht0 ht1 hr => by
      rw [hf a ha0 (har.trans (hrb.trans hbσ)), hf r (ha0.trans_le har) (hrb.trans hbσ),
        hf b (ha0.trans_le (har.trans hrb)) hbσ]
      exact T.extNorm_interp_le _ _ _ ht0 ht1 hr x₀)
  have hN : ∀ s : Set.Ioc (0 : ℝ) σ, T.extNorm σ s x₀ = (s : ℝ) ^ c := by
    intro s
    have := hc s s.2.1 s.2.2
    rwa [hf s s.2.1 s.2.2] at this

  set Pu : T.B := T.πB * algebraMap Γ T.B z with hPudef
  have hPu : T.IsUnitTerm Pu 1 := ⟨z, hz, hz1, by rw [zpow_one]⟩
  have hPuφ : F.toB Pu = Pu := by
    rw [hPudef, πB, ← map_mul, F.toB_algebraMap, hzφ]
  set m : ℤ := ⌊c⌋ with hm
  have hP := hPu.zpow (-m)
  have hPc : T.ConvAll (Pu ^ (-m)) := hP.convAll
  have hPnorm : ∀ s : ℝ, 0 < s → s < 1 → gaussNorm (T.coeffB (Pu ^ (-m))) s = s ^ (-m : ℝ) := by
    intro s h0 h1
    have := hP.gaussNorm_mul_teich 1 h0 h1
    rw [T.teich_one, map_one, mul_one, norm_one, mul_one, mul_one] at this
    rw [this, ← Real.rpow_intCast]
    push_cast
    ring_nf
  set d : ℝ := c - m with hd
  have hd0 : 0 ≤ d := by rw [hd]; linarith [Int.floor_le c]
  have hd1 : d < 1 := by rw [hd]; linarith [Int.lt_floor_add_one c]
  set y := T.ofAll _ hPc σ * x₀ with hy
  have hyN : ∀ s : Set.Ioc (0 : ℝ) σ, T.extNorm σ s y = (s : ℝ) ^ d := by
    intro s
    have hs0 : (0 : ℝ) < s := s.2.1
    rw [hy, extNorm_mul, extNorm_ofAll, hPnorm s hs0 (s.2.2.trans_lt hσ1), hN s,
      ← Real.rpow_add hs0, hd]
    ring_nf
  obtain ⟨w, hwE, hw⟩ := exists_gamma_of_extNorm_le y (C := 1) (β := 0) 0 (by norm_num)
    (fun s => by
      rw [hyN s, neg_zero, Real.rpow_zero, one_mul]
      exact Real.rpow_le_one s.2.1.le (s.2.2.trans hσ1.le) hd0)
  rw [← πExt_pow_eq_ofAll, _root_.pow_zero, one_mul] at hw
  set bw : T.B := algebraMap Γ T.B w with hbw
  have hwc : ConvergesAt (T.zcoeff w) σ := by
    have := (T.mem_Econ).1 hwE
    rwa [coeffB_algebraMap] at this
  have hwN : ∀ s : Set.Ioc (0 : ℝ) σ, gaussNorm (T.zcoeff w) s = (s : ℝ) ^ d := by
    intro s
    rw [← hyN s, hw, extNorm_coe, coeffB_algebraMap]

  have hd_eq : d = 0 := by
    by_contra hdne
    have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hdne)
    have hw0 : T.coeff w 0 = 0 := by
      by_contra h0
      have hpos : 0 < ‖T.coeff w 0‖ := norm_pos_iff.2 h0
      obtain ⟨t, ht0, htσ, htC⟩ := exists_rpow_small hσ0 hdpos zero_le_one (half_pos hpos)
      have h1 := T.weight_natCast_le (convergesAt_of_le (T.zcoeff_neg_exists w) hwc ht0 htσ) 0
      rw [hwN ⟨t, ht0, htσ⟩] at h1
      simp only [Nat.cast_zero, zpow_zero, mul_one] at h1
      linarith
    have hs2 : (0 : ℝ) < σ / 2 := by positivity
    have hs2σ : (σ : ℝ) / 2 ≤ σ := by linarith
    have hbound : gaussNorm (T.zcoeff w) (σ / 2) ≤ (1 / 2) * gaussNorm (T.zcoeff w) σ := by
      refine gaussNorm_le fun n => ?_
      have hG : 0 ≤ gaussNorm (T.zcoeff w) σ := gaussNorm_nonneg hσ0
      rcases lt_or_ge n 1 with hn | hn
      · rcases lt_or_ge n 0 with hn0 | hn0
        · rw [T.zcoeff_of_neg _ hn0, norm_zero, zero_mul]; positivity
        · have : n = ((0 : ℕ) : ℤ) := by omega
          rw [this, T.zcoeff_natCast, hw0, norm_zero, zero_mul]; positivity
      · have h1 := hwc.le_gaussNorm n
        have h2 : ((σ : ℝ) / 2) ^ n ≤ (1 / 2) * (σ : ℝ) ^ n := by
          rw [div_eq_mul_one_div, mul_zpow, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (zpow_pos hσ0 n).le
          calc (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (1 : ℤ) :=
                zpow_le_zpow_right_of_le_one₀ (by norm_num) (by norm_num) hn
            _ = 1 / 2 := zpow_one _
        calc ‖T.zcoeff w n‖ * ((σ : ℝ) / 2) ^ n ≤ ‖T.zcoeff w n‖ * ((1 / 2) * (σ : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          _ = (1 / 2) * (‖T.zcoeff w n‖ * (σ : ℝ) ^ n) := by ring
          _ ≤ (1 / 2) * gaussNorm (T.zcoeff w) σ := mul_le_mul_of_nonneg_left h1 (by norm_num)
    have hσN : gaussNorm (T.zcoeff w) σ = (σ : ℝ) ^ d := hwN (topRad σ)
    have h2N : gaussNorm (T.zcoeff w) ((σ : ℝ) / 2) = ((σ : ℝ) / 2) ^ d :=
      hwN ⟨σ / 2, Set.mem_Ioc.2 ⟨hs2, hs2σ⟩⟩
    rw [h2N, hσN] at hbound
    rw [Real.div_rpow hσ0.le (by norm_num)] at hbound
    have h2d : (2 : ℝ) ^ d < 2 := by
      calc (2 : ℝ) ^ d < 2 ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hd1
        _ = 2 := Real.rpow_one 2
    have hσd : 0 < (σ : ℝ) ^ d := Real.rpow_pos_of_pos hσ0 d
    have h2pos : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos (by norm_num) d
    rw [div_le_iff₀ h2pos] at hbound
    nlinarith
  have hcm : c = m := by linarith
  have hwN1 : ∀ s : Set.Ioc (0 : ℝ) σ, gaussNorm (T.zcoeff w) s = 1 := fun s => by
    rw [hwN s, hd_eq, Real.rpow_zero]

  have hxR : T.tildeOf _ hPc * x = T.econToTilde σ ⟨bw, hwE⟩ := by
    rw [T.tildeOf_eq _ hPc σ, ← hxσ, ← map_mul, ← hy, hw]
    rfl
  have hwφ : F.φ w = w := by
    have h1 : F.tildeFrob (T.tildeOf _ hPc * x) = T.tildeOf _ hPc * x := by
      rw [map_mul, hx, F.tildeFrob_tildeOf]
      congr 1
      exact T.tildeOf_congr _ _ (by rw [map_zpow₀, hPuφ])
    rw [hxR, F.tildeFrob_econToTilde,
      T.econToTilde_eq _ (T.Econ_anti (F.powRadius_le_self σ) hwE)] at h1
    have h2 := congrArg Subtype.val (T.econToTilde_injective _ h1)
    simp only [hbw, F.toB_algebraMap] at h2
    exact T.algebraMap_injective h2
  have htoB : F.toB bw = bw := by rw [hbw, F.toB_algebraMap, hwφ]

  have hall : ∀ k : ℕ, ∀ ρ : Set.Ioo (0 : ℝ) 1, (ρ : ℝ) ^ Q ^ k ≤ σ →
      bw ∈ T.Econ ρ ∧ gaussNorm (T.coeffB bw) ρ = 1 := by
    intro k
    induction k with
    | zero =>
      intro ρ hρ
      rw [_root_.pow_zero, pow_one] at hρ
      refine ⟨T.Econ_anti hρ hwE, ?_⟩
      rw [hbw, coeffB_algebraMap]; exact hwN1 ⟨ρ, ρ.2.1, hρ⟩
    | succ k ih =>
      intro ρ hρ
      have h1 : ((F.powRadius ρ : Set.Ioo (0 : ℝ) 1) : ℝ) ^ Q ^ k ≤ σ := by
        show ((ρ : ℝ) ^ p ^ F.a) ^ Q ^ k ≤ σ
        rw [← pow_mul, ← _root_.pow_succ']; exact hρ
      obtain ⟨hE, hn⟩ := ih _ h1
      refine ⟨F.toB_mem_Econ_iff.1 (by rw [htoB]; exact hE), ?_⟩
      have h2 := F.gaussNorm_toB_pow ρ.2.1 ρ.2.2 (F.toB_mem_Econ_iff.1 (by rw [htoB]; exact hE))
      rw [htoB] at h2
      change gaussNorm (T.coeffB bw) ((ρ : ℝ) ^ p ^ F.a) = _ at hn
      rw [hn] at h2
      exact ((pow_eq_one_iff_of_nonneg (gaussNorm_nonneg ρ.2.1) (by positivity)).1 h2.symm)
  have hall' : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ConvergesAt (T.zcoeff w) ρ ∧ gaussNorm (T.zcoeff w) ρ = 1 := by
    intro ρ h0 h1
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hσ0 h1
    have hk' : ρ ^ Q ^ k ≤ σ :=
      (pow_le_pow_of_le_one h0.le h1.le (Nat.lt_pow_self (by omega)).le).trans hk.le
    obtain ⟨hE, hn⟩ := hall k ⟨ρ, h0, h1⟩ hk'
    rw [hbw, coeffB_algebraMap] at hn
    refine ⟨?_, hn⟩
    have := (T.mem_Econ).1 hE
    rwa [hbw, coeffB_algebraMap] at this

  have hwint : w ∈ T.int := by
    refine T.mem_int_iff.2 fun n => norm_le_one_of_forall_weight_le (n := n) fun ρ h0 h1 => ?_
    have h := T.weight_natCast_le (hall' ρ h0 h1).1 n
    rwa [(hall' ρ h0 h1).2, zpow_natCast] at h
  have hwred : ‖T.red w‖ = 1 := by
    refine le_antisymm (T.norm_red_le_one w hwint) ?_
    by_contra hlt
    rw [not_le] at hlt
    have hG : gaussNorm (T.zcoeff w) (1 / 2) ≤ max ‖T.red w‖ (1 / 2) := by
      refine gaussNorm_le fun n => ?_
      rcases lt_or_ge n 0 with hn0 | hn0
      · rw [T.zcoeff_of_neg _ hn0, norm_zero, zero_mul]; positivity
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, (Int.toNat_of_nonneg hn0).symm⟩
        rw [T.zcoeff_natCast, zpow_natCast]
        rcases k with _ | k
        · rw [_root_.pow_zero, mul_one, T.coeff_zero]; exact le_max_left _ _
        · refine le_max_of_le_right ?_
          calc ‖T.coeff w (k + 1)‖ * (1 / 2 : ℝ) ^ (k + 1) ≤ 1 * (1 / 2 : ℝ) ^ (k + 1) :=
                mul_le_mul_of_nonneg_right (T.mem_int_iff.1 hwint _) (by positivity)
            _ ≤ 1 / 2 := by
                rw [one_mul]
                exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega) |>.trans
                  (by norm_num)
    rw [(hall' (1 / 2) (by norm_num) (by norm_num)).2] at hG
    have : max ‖T.red w‖ (1 / 2) < 1 := max_lt hlt (by norm_num)
    linarith

  have hbwc : T.ConvAll bw := fun ρ h0 h1 => by
    rw [hbw, coeffB_algebraMap]; exact (hall' ρ h0 h1).1
  refine ⟨m, w, hwint, hwred, hwφ, ((hPu.zpow m).convAll).mul hbwc, ?_⟩
  have hbwT : T.econToTilde σ ⟨bw, hwE⟩ = T.tildeOf bw hbwc := by
    rw [T.tildeOf_eq _ hbwc σ]; rfl
  rw [hbwT] at hxR
  have hone : T.tildeOf (Pu ^ m) (hPu.zpow m).convAll * T.tildeOf _ hPc = 1 := by
    rw [← tildeOf_mul, ← tildeOf_one]
    exact T.tildeOf_congr _ _ (by rw [← zpow_add₀ hPu.ne_zero, add_neg_cancel, zpow_zero])
  rw [tildeOf_mul (hPu.zpow m).convAll hbwc, ← hxR, ← mul_assoc, hone, one_mul]
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
