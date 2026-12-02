-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.core_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:40:39.583616+00:00
-- url     : https://prove2.me/submissions/c931d929-329e-402f-8c45-94d89cf81dc1

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Theorems.hex_6b.hex_10.Thm_Formalism_ExponentWindows_G_BR_exists_retr
import Theorems.hex_8b.hex_f6.Thm_Formalism_ExponentWindows_G_BR_cf_Fy_nat
import Theorems.hex_0e.hex_c6.Thm_Formalism_ExponentWindows_G_BR_ev_smul_tmul
import Theorems.hex_19.hex_37.Thm_Formalism_ExponentWindows_G_BR_ev_kill
import Theorems.hex_79.hex_4f.Thm_Formalism_ExponentWindows_G_BR_ex_smul
import Theorems.hex_87.hex_7c.Thm_Formalism_ExponentWindows_G_BR_ex_mem
import Theorems.hex_85.hex_0e.Thm_Formalism_ExponentWindows_G_BR_ex_apply
import Theorems.hex_cc.hex_3c.Thm_Formalism_ExponentWindows_G_BR_ex_split
import Theorems.hex_8d.hex_09.Thm_Formalism_ExponentWindows_G_BR_sat_of_uIs
import Theorems.hex_c7.hex_51.Thm_Formalism_ExponentWindows_G_BR_exists_theta
import Theorems.hex_3f.hex_ce.Thm_Formalism_ExponentWindows_G_BR_compl_vec
import Theorems.hex_38.hex_46.Thm_Formalism_ExponentWindows_G_PT_coeffs_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices PT
open Formalism.ExponentWindows.G.BR
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {LL : Type} [Field LL] [Algebra O LL] [IsFractionRing O LL] {Ks : Type} [CommRing Ks]
  [Algebra LL Ks] {D : Type} [AddCommGroup D] [Module LL D] {r : ℕ}
variable (lam : Fin r → D) (ρ : PowerSeries O →+* PowerSeries Ks)
variable {lam} {ρ}
namespace Formalism.ExponentWindows.G.BR
theorem _root_.solution (hϖ : Irreducible ϖ) (hI : LinearIndependent LL lam)
    (hS : Submodule.span LL (Set.range lam) = ⊤) {W : Submodule LL D}
    {U : Submodule O (Fin r → O)}
    (hU : ∀ v : Fin r → O, v ∈ U ↔ ∑ k, algebraMap O LL (v k) • lam k ∈ W)
    (hρ : ∀ a : O, ρ (PowerSeries.C a) = PowerSeries.C (algebraMap LL Ks (algebraMap O LL a)))
    {p : PowerSeries O}
    (hC : ∀ (k : ℕ) (a : PowerSeries O), PowerSeries.X ^ k ∣ ρ a →
      ∃ (N : ℕ) (z : PowerSeries O), PowerSeries.C (ϖ ^ N) * a = p ^ k * z)
    (m m' : ℕ) (y : Fin r → PowerSeries O) (h : FA LL lam ρ y ∈ Xi Ks (St m m' W)) :
    ∃ (N : ℕ) (c z : Fin r → PowerSeries O), c ∈ ext U ∧
      PowerSeries.C (ϖ ^ N) • y = p ^ m • c + p ^ m' • z := by
  obtain ⟨π, hπ1, hπ2⟩ := exists_retr hϖ U (sat_of_uIs (LL := LL) hϖ lam W U hU)
  have h1 : ∀ k, PowerSeries.X ^ m ∣ ρ (y k) := by
    intro k
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    have h4 := h (i : ℤ)
    rw [FA, cf_Fy_nat] at h4
    simp only [St] at h4
    rw [if_pos (by exact_mod_cast hi), Submodule.baseChange_bot, Submodule.mem_bot] at h4
    exact coeffs_zero lam hI _ h4 k
  have h2 : ∀ l, PowerSeries.X ^ m' ∣ ρ (ex (LinearMap.id - π) y l) := by
    intro l
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    obtain ⟨f, hf1, hf2⟩ := exists_theta (LL := LL) hϖ lam hI hS W U hU (LinearMap.id - π)
      (fun v hv => by rw [LinearMap.sub_apply, LinearMap.id_apply, hπ2 v hv, sub_self]) l
    have h4 : cf (FA LL lam ρ y) (i : ℤ) ∈ W.baseChange Ks := by
      have h5 := h (i : ℤ)
      simp only [St] at h5
      rw [if_pos (show (i : ℤ) < (m' : ℤ) by exact_mod_cast hi)] at h5
      split_ifs at h5
      · rw [Submodule.baseChange_bot, Submodule.mem_bot] at h5
        rw [h5]
        exact Submodule.zero_mem _
      · exact h5
    have h5 := ev_kill f W hf2 h4
    rw [FA, cf_Fy_nat, map_sum] at h5
    simp only [ev_smul_tmul, hf1] at h5
    rw [ex_apply, map_sum, map_sum]
    simp only [map_mul, hρ, PowerSeries.coeff_mul_C]
    exact h5
  obtain ⟨N1, z1, hz1⟩ := compl_vec hC m y h1
  obtain ⟨N2, z2, hz2⟩ := compl_vec hC m' _ h2
  refine ⟨N1 + N2, PowerSeries.C (ϖ ^ N2) • ex π z1, PowerSeries.C (ϖ ^ N1) • z2,
    Submodule.smul_mem _ _ (ex_mem π U hπ1 z1), ?_⟩
  calc PowerSeries.C (ϖ ^ (N1 + N2)) • y
      = PowerSeries.C (ϖ ^ (N1 + N2)) • (ex π y + ex (LinearMap.id - π) y) := by
        rw [← ex_split π y]
    _ = PowerSeries.C (ϖ ^ N2) • ex π (PowerSeries.C (ϖ ^ N1) • y) +
          PowerSeries.C (ϖ ^ N1) • (PowerSeries.C (ϖ ^ N2) • ex (LinearMap.id - π) y) := by
        rw [ex_smul, smul_add, pow_add, map_mul, mul_smul, mul_smul,
          smul_comm (PowerSeries.C (ϖ ^ N1)) (PowerSeries.C (ϖ ^ N2)) (ex π y)]
    _ = _ := by
        rw [hz1, hz2, ex_smul, smul_comm (PowerSeries.C (ϖ ^ N2)) (p ^ m),
          smul_comm (PowerSeries.C (ϖ ^ N1)) (p ^ m')]
end Formalism.ExponentWindows.G.BR
