-- Prove2me | solution 1 for Formalism.L2.Ker.KS.conj_pi_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:36:10.482278+00:00
-- url     : https://prove2.me/submissions/9ecbf141-867f-4b4f-ae5b-91d776fdcb41

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_92.hex_41.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapSplit
import Theorems.hex_e2.hex_88.Thm_Formalism_L2_Ker_KS_exists_conj
import Theorems.hex_a1.hex_2e.Thm_Formalism_L2_Ker_KS_norm_int
import Theorems.hex_bb.hex_98.Thm_Formalism_L2_Ker_KS_dvd_of_mem
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_7c.hex_14.Thm_Formalism_FG_FormalGroupLawMap_coe_injective
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_e0.hex_50.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_conj_conj
import Theorems.hex_da.hex_6e.Thm_Formalism_L2_Ker_conj_conj
import Theorems.hex_3d.hex_e3.Thm_Formalism_L2_Ker_splitKSplits
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS
open Formalism.MainNotions Formalism.FrobeniusOrbits
variable {D : D7}
variable {γ₀ : IsoK D} (k : KapChoice γ₀) (p : ℕ) (hp : p.Prime) (hs : SplitK D p)
include hp hs
namespace Formalism.L2.Ker.KS
theorem _root_.solution (b : 𝓞 D.host.K)
    (hb : ((b : D.host.K) : D.host.E) = D.host.conj (((k.pi p : 𝓞 D.host.K) : D.host.K) : D.host.E)) :
    b ∉ (k.pp p).asIdeal := by
  intro hbm
  have hinj : ∀ x y : 𝓞 D.host.K, ((x : D.host.K) : D.host.E) = ((y : D.host.K) : D.host.E) → x = y := fun x y h =>
    NumberField.RingOfIntegers.coe_injective (Subtype.val_injective h)

  have hstab : ∀ t t' : 𝓞 D.host.K, ((t' : D.host.K) : D.host.E) = D.host.conj ((t : D.host.K) : D.host.E) →
      t ∈ (k.pp p).asIdeal → t' ∈ (k.pp p).asIdeal := by
    intro t t' ht htm
    have h1 : t ^ classNumber D.host.K ∈ Ideal.span {k.pi p} := by
      rw [← k.pi_gen p hp hs]; exact Ideal.pow_mem_pow htm _
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 h1
    obtain ⟨r', hr'⟩ := exists_conj r
    have h2 : t' ^ classNumber D.host.K = r' * b := by
      apply hinj
      have e1 : (((t' ^ classNumber D.host.K : 𝓞 D.host.K) : D.host.K) : D.host.E) = ((t' : D.host.K) : D.host.E) ^ classNumber D.host.K := by
        push_cast; rfl
      have e2 : (((r' * b : 𝓞 D.host.K) : D.host.K) : D.host.E) = ((r' : D.host.K) : D.host.E) * ((b : D.host.K) : D.host.E) := by
        push_cast; rfl
      have e3 : (((r * k.pi p : 𝓞 D.host.K) : D.host.K) : D.host.E) = ((r : D.host.K) : D.host.E) * ((k.pi p : D.host.K) : D.host.E) := by
        push_cast; rfl
      have e4 : (((t ^ classNumber D.host.K : 𝓞 D.host.K) : D.host.K) : D.host.E) = ((t : D.host.K) : D.host.E) ^ classNumber D.host.K := by
        push_cast; rfl
      rw [e1, e2, ht, hr', hb, ← map_pow, ← map_mul, ← e3, ← e4, hr]
    have h3 : t' ^ classNumber D.host.K ∈ (k.pp p).asIdeal := by
      rw [h2]; exact Ideal.mul_mem_left _ _ hbm
    exact (k.pp p).isPrime.mem_of_pow_mem _ h3
  obtain ⟨P, hP, hpP, a₁, b₁, hab, ha₁, hb₁⟩ := splitKSplits D p hp hs
  have hle : P ≤ (k.pp p).asIdeal := by
    intro t ht
    obtain ⟨t', ht'⟩ := exists_conj t
    obtain ⟨n, hn⟩ := norm_int t t' ht'
    have hnP : (n : 𝓞 D.host.K) ∈ P := by rw [← hn]; exact Ideal.mul_mem_right _ _ ht
    obtain ⟨m, hm⟩ := dvd_of_mem P hP p hp hpP n hnP
    have hnp : t * t' ∈ (k.pp p).asIdeal := by
      rw [hn, hm]
      push_cast
      exact Ideal.mul_mem_right _ _ (k.pp_over p hp hs)
    rcases (k.pp p).isPrime.mem_or_mem hnp with h | h
    · exact h
    · refine hstab t' t ?_ h
      rw [ht', conj_conj]
  have hPne : P ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.mem_bot] at hpP
    exact hp.ne_zero (by exact_mod_cast hpP)
  have hmax : P.IsMaximal := hP.isMaximal hPne
  have hPeq : P = (k.pp p).asIdeal := hmax.eq_of_le (k.pp p).isPrime.ne_top hle
  apply hb₁
  rw [hPeq]
  exact hstab a₁ b₁ hab.symm (hPeq ▸ ha₁)
end Formalism.L2.Ker.KS
