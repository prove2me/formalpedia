-- Prove2me | solution 1 for PI.GoodTwo.ChainBetweenPairs.two_tors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:49:11.334199+00:00
-- url     : https://prove2.me/submissions/310ff95b-2aae-4278-834e-d247a8702d86

import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_f8.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPA
import Definitions.hex_5c.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPB
import Theorems.hex_df.hex_a4.Thm_PI_GoodTwo_ChainBetweenPairs_int_mul_mem
import Theorems.hex_5f.hex_f6.Thm_PI_GoodTwo_ChainBetweenPairs_half_mem
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open PI PI.GoodTwo PI.GoodTwo.ChainBetweenPairs
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.F (scalePair MulStable)
namespace PI.GoodTwo.ChainBetweenPairs
theorem _root_.solution (L : PeriodPair) (π : ℂ) (hπ : ¬ MulStable L (π / 2)) (hπL : MulStable L π)
    {u v : ℂ} (hu1 : π * u ∈ L.lattice) (hu2 : 2 * u ∈ L.lattice) (hu3 : u ∉ L.lattice)
    (hv1 : π * v ∈ L.lattice) (hv2 : 2 * v ∈ L.lattice) (hv3 : v ∉ L.lattice) :
    u - v ∈ L.lattice := by
  by_contra huv
  apply hπ
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.1 hu2
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.1 hv2
  have key : ∀ p q r s : ZMod 2, ¬ (p = 0 ∧ q = 0) → ¬ (r = 0 ∧ s = 0) →
      ¬ (p - r = 0 ∧ q - s = 0) → p * s - q * r ≠ 0 := by decide
  have hdet : ((a * e - b * c : ℤ) : ZMod 2) ≠ 0 := by
    push_cast
    refine key _ _ _ _ (fun h => hu3 (half_mem L u a b hab h)) (fun h => hv3 (half_mem L v c e hce h))
      (fun h => huv (half_mem L (u - v) (a - c) (b - e) ?_ ?_))
    · push_cast
      linear_combination hab - hce
    · push_cast
      exact h
  have hodd : Odd (a * e - b * c) := by
    rw [← Int.not_even_iff_odd, even_iff_two_dvd]
    intro h2
    exact hdet ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (by exact_mod_cast h2))
  obtain ⟨m, hm⟩ := hodd
  have hmC : (a : ℂ) * e - b * c = 2 * m + 1 := by exact_mod_cast hm
  have e1 : L.ω₁ / 2 = (e : ℂ) * u - b * v - m * L.ω₁ := by
    linear_combination ((e : ℂ) / 2) * hab - ((b : ℂ) / 2) * hce - (L.ω₁ / 2) * hmC
  have e2 : L.ω₂ / 2 = (a : ℂ) * v - c * u - m * L.ω₂ := by
    linear_combination ((a : ℂ) / 2) * hce - ((c : ℂ) / 2) * hab - (L.ω₂ / 2) * hmC
  have h1 : π * (L.ω₁ / 2) ∈ L.lattice := by
    have f : π * ((e : ℂ) * u - b * v - m * L.ω₁) = (e : ℂ) * (π * u) - b * (π * v) - m * (π * L.ω₁) := by
      ring
    rw [e1, f]
    exact sub_mem (sub_mem (int_mul_mem L e hu1) (int_mul_mem L b hv1))
      (int_mul_mem L m (hπL _ L.ω₁_mem_lattice))
  have h2 : π * (L.ω₂ / 2) ∈ L.lattice := by
    have f : π * ((a : ℂ) * v - c * u - m * L.ω₂) = (a : ℂ) * (π * v) - c * (π * u) - m * (π * L.ω₂) := by
      ring
    rw [e2, f]
    exact sub_mem (sub_mem (int_mul_mem L a hv1) (int_mul_mem L c hu1))
      (int_mul_mem L m (hπL _ L.ω₂_mem_lattice))
  intro w hw
  obtain ⟨p, q, rfl⟩ := PeriodPair.mem_lattice.1 hw
  have f : π / 2 * ((p : ℂ) * L.ω₁ + q * L.ω₂) = (p : ℂ) * (π * (L.ω₁ / 2)) + q * (π * (L.ω₂ / 2)) := by
    ring
  rw [f]
  exact add_mem (int_mul_mem L p h1) (int_mul_mem L q h2)
end PI.GoodTwo.ChainBetweenPairs
