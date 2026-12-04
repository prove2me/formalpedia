-- Prove2me | solution 1 for Formalism.L2.G.Oc_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:25:35.672078+00:00
-- url     : https://prove2.me/submissions/d61505f3-f44e-4208-9406-72d0b4db5fcd

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
import Theorems.hex_4e.hex_4e.Thm_Formalism_L2_G_p_inv_notMem_Oc
import Theorems.hex_f6.hex_e3.Thm_Formalism_L2_G_gL_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9f.hex_26.Thm_Formalism_L2_G_IntCl_frac
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.FormalGroupSystem IsLocalRing IntermediateField Polynomial
variable (p : ℕ) [hp : Fact p.Prime]
variable (n : ℕ)
variable {p n}
namespace Formalism.L2.G
theorem _root_.solution (L : IntermediateField (KO p n) (Om p n)) [FiniteDimensional (KO p n) L] (x : L) :
    gL L x ∈ Oc p ↔ x ∈ Set.range (algebraMap (OL p n L) L) := by
  constructor
  · intro hx
    by_contra hnot
    have hF : IsFractionRing (OL p n L) L := IntCl.frac (OO p n) (KO p n) L
    rcases ValuationRing.isInteger_or_isInteger (OL p n L) x with h | ⟨b, hb⟩
    · exact hnot h
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hnot ⟨0, map_zero _⟩

    have hbm : b ∈ maximalIdeal (OL p n L) := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      rintro ⟨u, rfl⟩
      refine hnot ⟨((u⁻¹ : (OL p n L)ˣ) : OL p n L), ?_⟩
      have h1 : algebraMap (OL p n L) L (u : OL p n L) * algebraMap (OL p n L) L ((u⁻¹ : (OL p n L)ˣ) : OL p n L) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [hb] at h1
      exact (eq_inv_of_mul_eq_one_right h1).trans (inv_inv x)
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (OL p n L)
    have hp0 : (p : OL p n L) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hp0 hϖ
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hbm
    obtain ⟨c, rfl⟩ := hbm

    have h2 : (ϖ * c) ^ e = (p : OL p n L) * ((u : OL p n L) * c ^ e) := by
      rw [mul_pow, ← hu]; ring
    have h3 : (x⁻¹) ^ e = (p : L) * algebraMap (OL p n L) L ((u : OL p n L) * c ^ e) := by
      rw [← hb, ← map_pow, h2, map_mul, map_natCast]
    have h4 : gL L (algebraMap (OL p n L) L ((u : OL p n L) * c ^ e)) ∈ Oc p :=
      gL_mem L ((u : OL p n L) * c ^ e).2
    have h5 : (p : Kc p)⁻¹ = (gL L x) ^ e * gL L (algebraMap (OL p n L) L ((u : OL p n L) * c ^ e)) := by
      have h6 := congrArg (gL L) h3
      rw [map_pow, map_inv₀, map_mul, map_natCast] at h6
      have hg : gL L x ≠ 0 := (_root_.map_ne_zero _).2 hx0
      have h7 : (gL L x) ^ e * ((gL L x)⁻¹) ^ e = 1 := by rw [← mul_pow, mul_inv_cancel₀ hg, one_pow]
      rw [h6] at h7
      have h8 : (p : Kc p) * ((gL L x) ^ e * gL L (algebraMap (OL p n L) L ((u : OL p n L) * c ^ e))) = 1 := by
        rw [← h7]; ring
      exact (eq_inv_of_mul_eq_one_right h8).symm
    exact p_inv_notMem_Oc p (h5 ▸ (Oc p).mul_mem ((Oc p).pow_mem hx e) h4)
  · rintro ⟨b, rfl⟩
    exact gL_mem L b.2
end Formalism.L2.G
