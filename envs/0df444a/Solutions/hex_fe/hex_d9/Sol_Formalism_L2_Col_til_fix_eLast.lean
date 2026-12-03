-- Prove2me | solution 1 for Formalism.L2.Col.til_fix_eLast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:02:39.013431+00:00
-- url     : https://prove2.me/submissions/d1598a28-0b8b-4462-b87b-a13847811c12

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_05.hex_42.Thm_Formalism_L2_Col_posStar_of_conj
import Theorems.hex_0a.hex_aa.Thm_Formalism_L2_Col_hStd_pos
import Theorems.hex_e7.hex_ad.Thm_Formalism_L2_Col_int_eq_one_of_small
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution (hconj : ∀ (τ : E →+* ℂ) (a : E), τ (star a) = starRingEnd ℂ (τ a))
    (hbig : 2 ^ Module.finrank ℚ E < ∏ P ∈ ST, Ideal.absNorm P.asIdeal)
    {d₁ d₂ : Deco E n ∅ SG} {pi : 𝓞 E} (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal)
    {γ : Sp E (n + 1) ≃ₗ[E] Sp E (n + 1)} (hγ : γ ∈ UF E (n + 1)) {h : GLG E (n + 1) SG}
    (H : (d₁.til (ST := ST) pi).act γ h = d₂.til (ST := ST) pi) : γ (eLast E n) = eLast E n := by
  have he : eLast E n ∈ tilN d₁.N := (mem_tilN _ _).2 ⟨by simp, 1, by simp⟩
  have hN : gmap γ (tilN d₁.N) = tilN d₂.N := congrArg Deco.N H
  have hy : γ (eLast E n) ∈ tilN d₂.N := by
    rw [← hN, mem_gmap]
    simpa using he
  obtain ⟨-, c, hcl⟩ := (mem_tilN _ _).1 hy

  have hcP : ∀ P ∈ ST, c - 1 ∈ P.asIdeal := by
    intro P hP
    have h1 : (d₁.til (ST := ST) pi).f ⟨P, hP⟩ (γ.symm (γ (eLast E n))) =
        (d₂.til (ST := ST) pi).f ⟨P, hP⟩ (γ (eLast E n)) :=
      congrFun (congrFun (congrArg Deco.f H) ⟨P, hP⟩) (γ (eLast E n))
    rw [LinearEquiv.symm_apply_apply] at h1
    have h2 : (d₁.til (ST := ST) pi).f ⟨P, hP⟩ (eLast E n) =
        redP P (hStd E (n + 1) (z0 E n (algebraMap (𝓞 E) E pi)) (eLast E n)) :=
      if_pos (le_locP _ _ he)
    have h3 : (d₂.til (ST := ST) pi).f ⟨P, hP⟩ (γ (eLast E n)) =
        redP P (hStd E (n + 1) (z0 E n (algebraMap (𝓞 E) E pi)) (γ (eLast E n))) :=
      if_pos (le_locP _ _ hy)
    rw [h2, h3, hermStd_lastVector_apply, hermStd_lastVector_apply, eLast_last, mul_one, ← hcl, ← map_mul, reduction_coe, reduction_coe] at h1
    have h4 : cO E pi * (c - 1) ∈ P.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, mul_sub, mul_one, map_sub, ← h1, sub_self]
    exact (P.isPrime.mem_or_mem h4).resolve_left (hT ⟨P, hP⟩)

  have hnorm : hStd E n (initL E n (γ (eLast E n))) (initL E n (γ (eLast E n))) +
      star (algebraMap (𝓞 E) E c) * algebraMap (𝓞 E) E c = 1 := by
    have h1 := hγ (eLast E n) (eLast E n)
    rw [hStd_succ, hStd_succ, ← hcl] at h1
    rw [h1]
    simp
  have hcσ : ∀ σ : E →ₐ[ℚ] ℂ, ‖σ (algebraMap (𝓞 E) E c)‖ ≤ 1 := by
    intro σ
    have h1 := congrArg σ hnorm
    rw [map_add, map_mul, map_one, hStd_apply, map_sum,
      show σ (star (algebraMap (𝓞 E) E c)) = starRingEnd ℂ (σ (algebraMap (𝓞 E) E c)) from
        hconj σ.toRingHom _, mul_comm (starRingEnd ℂ _), Complex.mul_conj] at h1
    have h2 : ∀ i, σ (star (initL E n (γ (eLast E n)) i) * initL E n (γ (eLast E n)) i) =
        ((Complex.normSq (σ (initL E n (γ (eLast E n)) i)) : ℝ) : ℂ) := by
      intro i
      rw [map_mul, show σ (star (initL E n (γ (eLast E n)) i)) =
        starRingEnd ℂ (σ (initL E n (γ (eLast E n)) i)) from hconj σ.toRingHom _, mul_comm,
        Complex.mul_conj]
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Complex.ofReal_sum, ← Complex.ofReal_add] at h1
    have h3 : (∑ i, Complex.normSq (σ (initL E n (γ (eLast E n)) i))) +
        Complex.normSq (σ (algebraMap (𝓞 E) E c)) = 1 := by exact_mod_cast h1
    have h4 : 0 ≤ ∑ i, Complex.normSq (σ (initL E n (γ (eLast E n)) i)) :=
      Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    have h5 : Complex.normSq (σ (algebraMap (𝓞 E) E c)) ≤ 1 := by linarith
    rw [Complex.normSq_eq_norm_sq] at h5
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 h5
  have hc1 : c = 1 := int_eq_one_of_small hcσ hcP hbig
  rw [hc1, map_one, star_one, one_mul] at hnorm
  have h0 : hStd E n (initL E n (γ (eLast E n))) (initL E n (γ (eLast E n))) = 0 := by
    have := hnorm
    rwa [add_eq_right] at this
  have hl : initL E n (γ (eLast E n)) = 0 := by
    by_contra hne
    have := hStd_pos (posStar_of_conj hconj) _ hne
    rw [h0, map_zero] at this
    exact lt_irrefl _ this
  apply sp_ext
  · rw [hl, initL_eLast]
  · rw [← hcl, hc1, map_one, eLast_last]
end Formalism.L2.Col
