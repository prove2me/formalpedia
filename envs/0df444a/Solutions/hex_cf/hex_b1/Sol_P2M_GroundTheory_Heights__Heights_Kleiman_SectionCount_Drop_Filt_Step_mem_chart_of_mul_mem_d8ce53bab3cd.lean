-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mem_chart_of_mul_mem_d8ce53bab3cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:58:25.833674+00:00
-- url     : https://prove2.me/submissions/caa0e990-02eb-4ed9-82e1-84ddfb63d2ff

import Mathlib
import Definitions.hex_dc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltStepSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_02.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltStep
import Theorems.hex_6e.hex_66.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mem_idealMod_of_mul_mem_aaa906f21219

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.SectionCount GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step
theorem _root_.solution {J₁ pp : Ideal (Poly S N)} (hJ : primeOf (S := S) x ≤ J₁)
    {g : Poly S N} {e : ℕ} (hpp : ∀ f, f ∈ pp ↔ f * g ∈ J₁) (hg : g.IsHomogeneous e)
    (I : Chart x) {i : Fin (N + 1)} (hi : i ∈ I.1) (Qi Q' : Submodule (chartRing S x I) Ω)
    (hQ : Qi * Q' = 1) {y : Ω} (hy : y ∈ twistMod S x (-(e : ℤ)) I * Qi)
    (hgy : aeval x g * y ∈ idealMod J₁ I * Qi) :
    y ∈ idealMod pp I * (twistMod S x (-(e : ℤ)) I * Qi) := by
  rw [twistMod_eq_span _ I hi] at hy ⊢
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.mp hy
  have hγ : aeval x g * (x i ^ (-(e : ℤ)) * q) = aeval x g / x i ^ e * q := by
    rw [← mul_assoc, zpow_neg, zpow_natCast, div_eq_mul_inv]
  rw [hγ] at hgy
  have hle : Submodule.span (chartRing S x I) {q} * Q' ≤ idealMod pp I := by
    refine Submodule.mul_le.mpr fun m hm n hn ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hm
    have hqn : q * n ∈ (1 : Submodule (chartRing S x I) Ω) := hQ ▸ Submodule.mul_mem_mul hq hn
    obtain ⟨a, ha⟩ := Submodule.mem_one.mp hqn
    have ha' : (a : Ω) = q * n := ha
    have h1 := Submodule.mul_mem_mul hgy hn
    rw [mul_assoc (idealMod J₁ I), hQ, mul_one] at h1
    have h2 : (a : Ω) * (aeval x g / x i ^ e) ∈ idealMod J₁ I := by
      rw [ha']
      convert h1 using 1
      ring
    have h3 := mem_idealMod_of_mul_mem hJ hpp hg hi a h2
    rw [smul_mul_assoc, ← ha']
    exact Submodule.smul_mem _ c h3
  have hq1 : q ∈ idealMod pp I * Qi := by
    have h1 : q ∈ Submodule.span (chartRing S x I) {q} * (Qi * Q') := by
      rw [hQ, mul_one]; exact Submodule.mem_span_singleton_self q
    rw [mul_comm Qi Q', ← mul_assoc] at h1
    exact (Submodule.mul_le.mpr fun m hm n hn ↦ Submodule.mul_mem_mul (hle hm) hn) h1
  rw [mul_left_comm]
  exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hq1
end GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step
