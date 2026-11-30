-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.starAt_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:21:28.810782+00:00
-- url     : https://prove2.me/submissions/18250522-25ce-4f28-9c90-eb3de3ce5362

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Theorems.hex_cf.hex_26.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_partner_count_of_central
import Theorems.hex_9e.hex_1c.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_base
import Theorems.hex_d7.hex_00.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_Mn_nonneg
import Theorems.hex_ed.hex_ab.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_gU_lower
import Theorems.hex_1a.hex_d9.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_orbit_facts
import Theorems.hex_20.hex_90.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_caseD_arith
import Theorems.hex_a6.hex_ca.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_lg_ge_one
import Theorems.hex_41.hex_5d.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_lo_D
import Theorems.hex_92.hex_42.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_La_nonneg
import Theorems.hex_0f.hex_9e.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_rG_ge_one
import Theorems.hex_41.hex_1d.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_delta1_pos
import Theorems.hex_61.hex_15.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_one_lt_a
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.St
theorem _root_.solution (X : Inst D L) {K : Consts} (hK : K.Nonneg) (P : ParameterChoice' D L) {C31 C bo : ℝ}
    (A1 : adm1 D L X C31) (hC31 : 0 < C31) (Nn : NumStar D L K C31 C bo) {a b : HH D → ℤ} (hW : InWin L a b)
    {p : ℕ} (hcand : Cand D L K p) (h0 : (p : ℝ) < L.sc.p0 D.R.k) {t0 : HH D} (ht0 : t0 ∈ goodReps X p) {j : ℕ}
    (hj : j ∈ SizeData₂.lifts D) : StarAt X K C bo a b p j t0 := by
  classical
  obtain ⟨hN1, hnd, hnG⟩ := orbit_facts X A1 hC31 Nn hcand ht0
  obtain ⟨hp, hX, hc, hord, _⟩ := hcand
  obtain ⟨hLa, _, _, htII, hDII, _, _, _, _, _, _, _, _, _, _⟩ := hK
  obtain ⟨h500, hcw, hwb, hc0, _⟩ := base P
  have hlg := lg_ge_one P hp hX
  have hgl := gU_lower X K P hW hp hlg hj t0
  have hMn : 0 ≤ ∑ s ∈ (topsOn X p t0).filter (fun s => IsV X p s), Mn X a b p j s :=
    Finset.sum_nonneg (fun s hs => Mn_nonneg X P hW j (Finset.mem_filter.1 (Finset.mem_filter.1 hs).1).1)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have ha := sc_one_lt_a L.sc
  have hη := L.etaSz_pos
  have hδ := sc_delta1_pos L.sc
  have hr := rG_ge_one L.sc
  have hNm0 : 0 ≤ Nm D := by unfold Nm; exact Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (addOrderOf (hP D p) : ℝ) := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ (D.R.k : ℝ) := Nat.cast_nonneg _
  have hlp : 0 ≤ Real.logb p L.sc.a := Real.logb_nonneg hp1 ha.le
  have hQ0 : 0 ≤ Qp L.sc p := by unfold Qp; positivity
  have hc00 : 0 ≤ c0num L := by unfold c0num; linarith
  have hS1 : 0 ≤ La K L.sc * L.sc.a / ((p : ℝ) * D.R.k) + L.sc.a * (p : ℝ) ^ (-(L1 D L.sc p : ℝ)) :=
    add_nonneg (div_nonneg (mul_nonneg (La_nonneg K hLa _) (by linarith)) (mul_nonneg hp0.le hk0))
      (mul_nonneg (by linarith) (Real.rpow_nonneg hp0.le _))
  have hDw0 : 0 ≤ K.DII * ((N1 L.sc : ℝ) ^ 3 + (rG L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 2) * Real.logb p L.sc.a :=
    mul_nonneg (mul_nonneg hDII (by positivity)) hlp
  have har := caseD_arith (Nv X p t0 : ℝ) (addOrderOf (hP D p) : ℝ) ((addOrderOf (hP D p) : ℝ) * L.sc.delta1)
    (rG L.sc : ℝ) (Real.log L.sc.x) L.sc.b' (C31 * Real.log L.sc.x / L.sc.delta1)
    (L.sc.w'' D.R.n + L.etaSz + cG L + Nm D) (cG L) (c0num L) ((D.R.k : ℝ) * Qp L.sc p)
    (La K L.sc * L.sc.a / ((p : ℝ) * D.R.k) + L.sc.a * (p : ℝ) ^ (-(L1 D L.sc p : ℝ)))
    (K.DII * ((N1 L.sc : ℝ) ^ 3 + (rG L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 2) * Real.logb p L.sc.a) C31 3 K.tII C
    hN1 hn0 (mul_nonneg hn0 hδ.le) hr Nn.hlx (by linarith) hnG hnd Nn.hGu hc0 (by linarith) Nn.hc0 hc00
    (Nn.hkQ p hp h0) hS1 hDw0 (Nn.hDII p hp) (by norm_num) htII hC31.le Nn.hCt Nn.hCD
  have hPr : Pr X K b p j t0 ≤ 3 * (rG L.sc : ℝ) * ((Nv X p t0 : ℝ) * L.sc.b' +
      (addOrderOf (hP D p) : ℝ) * (L.sc.w'' D.R.n + L.etaSz + cG L + Nm D)) := by
    unfold Pr
    rw [if_neg (not_le.2 h0), partner_count_of_central hc]
    have e1 : (Nv X p t0 : ℝ) * (2 * L.sc.b' + cG L) ≤ (Nv X p t0 : ℝ) * (3 * L.sc.b') :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e2 : 0 ≤ (addOrderOf (hP D p) : ℝ) * (L.sc.w'' D.R.n + L.etaSz + cG L + Nm D) :=
      mul_nonneg hn0 (by linarith)
    have e3 : (Nv X p t0 : ℝ) * (2 * L.sc.b' + cG L) +
        (addOrderOf (hP D p) : ℝ) * (L.sc.w'' D.R.n + L.etaSz + cG L + Nm D) ≤
        3 * ((Nv X p t0 : ℝ) * L.sc.b' +
          (addOrderOf (hP D p) : ℝ) * (L.sc.w'' D.R.n + L.etaSz + cG L + Nm D)) := by linarith
    have e4 := mul_le_mul_of_nonneg_left e3 (by linarith : (0 : ℝ) ≤ (rG L.sc : ℝ))
    linarith
  have htv : tv X K a b p t0 = tIIf K L p (addOrderOf (hP D p)) (Nv X p t0) := by
    unfold tv
    rw [if_pos h0, partner_count_of_central hc]
  have hDp : Dp K L p = DIIf K L p (addOrderOf (hP D p)) := by
    unfold Dp
    rw [if_pos h0, partner_count_of_central hc]
  have hN0 : (0 : ℝ) ≤ (Nv X p t0 : ℝ) := by linarith
  have hr0 : (0 : ℝ) ≤ (rG L.sc : ℝ) := by linarith
  have ht0' : 0 ≤ tIIf K L p (addOrderOf (hP D p)) (Nv X p t0) := by
    unfold tIIf
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg htII hr0) hN0)
      (by have := mul_nonneg hk0 hQ0; linarith)) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr0) hn0) hc0)
  have hceil := (Nat.ceil_lt_add_one ht0').le
  have hNp0 : 0 ≤ NplusF L.sc (addOrderOf (hP D p)) := by
    unfold NplusF
    exact mul_nonneg (mul_nonneg (by norm_num) hn0) hδ.le
  have hD := (Nat.ceil_lt_add_one (a := K.DII * NplusF L.sc (addOrderOf (hP D p)) *
      ((N1 L.sc : ℝ) ^ 3 + (rG L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 2) *
      Real.logb p L.sc.a + 2 * (rG L.sc : ℝ) * (addOrderOf (hP D p) : ℝ) * cG L +
      (rG L.sc : ℝ) * NplusF L.sc (addOrderOf (hP D p)) * c0num L)
    (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hDII hNp0) (by positivity)) hlp)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr0) hn0) hc0)) (mul_nonneg (mul_nonneg hr0 hNp0) hc00))).le
  have hs : (Nv X p t0 : ℝ) * (3 * cG L * Real.logb p (2 * L.sc.a)) ≤
      (Nv X p t0 : ℝ) * (C * (cG L + L.etaSz) * Real.logb p (2 * L.sc.a)) := by
    apply mul_le_mul_of_nonneg_left _ hN0
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    have h1 := mul_le_mul_of_nonneg_right Nn.hC3 hc0
    have h2 : 0 ≤ C * L.etaSz := mul_nonneg (by linarith [Nn.hC3]) hη.le
    linarith
  unfold StarAt
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, lo_D K L C bo hc h0 hX, htv, hDp]
  have hcard : ((topsOn X p t0).card : ℝ) = (Nv X p t0 : ℝ) := rfl
  rw [hcard]
  unfold tIIf at hceil
  unfold NplusF at hD
  have hDD : (DIIf K L p (addOrderOf (hP D p)) : ℝ) ≤ K.DII * (40 * (addOrderOf (hP D p) : ℝ) * L.sc.delta1) *
      ((N1 L.sc : ℝ) ^ 3 + (rG L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 2) *
      Real.logb p L.sc.a + 2 * (rG L.sc : ℝ) * (addOrderOf (hP D p) : ℝ) * cG L +
      (rG L.sc : ℝ) * (40 * (addOrderOf (hP D p) : ℝ) * L.sc.delta1) * c0num L + 1 := hD
  unfold tIIf
  linarith [hgl, hMn, har, hceil, hDD, hs, hPr]
end Formalism.MainNotions.AuxBlock8.Pf.St
