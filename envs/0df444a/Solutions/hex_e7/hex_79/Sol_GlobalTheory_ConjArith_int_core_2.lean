-- Prove2me | solution 2 for GlobalTheory.ConjArith.int_core
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T05:30:40.310844+00:00
-- url     : https://prove2.me/submissions/782a8b3f-c49e-4c95-bd9e-36b957be75a8

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_86.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFunctionRatioDetermined
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (upIdele IsLatOf)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConjArith
theorem solution {S : Type} (m n : S → ℤ)
    (h : ∀ k : ℕ, 0 < k → ∃ a : ℤ, ∃ b : ℕ, Nat.Coprime b k ∧ IsCoprime a (k : ℤ) ∧
      ∀ s, (k : ℤ) ∣ n s - a * b * m s)
    (s₀ : S) (hm : m s₀ ≠ 0) (hpos : 0 < m s₀ * n s₀) : ∀ s, n s = m s := by
  intro s
  have hn0 : n s₀ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos
  obtain ⟨a, b, -, -, hk⟩ := h (m s₀).natAbs (Int.natAbs_pos.mpr hm)
  have d1 : m s₀ ∣ n s₀ := by
    have h3 := hk s₀
    rw [Int.natCast_natAbs, abs_dvd] at h3
    have h4 : m s₀ ∣ a * b * m s₀ := dvd_mul_left _ _
    have := dvd_add h3 h4
    rwa [sub_add_cancel] at this
  obtain ⟨a', b', hb', ha', hk'⟩ := h (n s₀).natAbs (Int.natAbs_pos.mpr hn0)
  have d2 : n s₀ ∣ m s₀ := by
    have h3 := hk' s₀
    rw [Int.natCast_natAbs, abs_dvd] at h3
    have h4 : n s₀ ∣ m s₀ * (a' * b') := by
      have := dvd_sub (dvd_refl (n s₀)) h3
      rw [sub_sub_cancel] at this
      rw [mul_comm]; exact this
    have hca : IsCoprime a' (n s₀) := ha'.of_isCoprime_of_dvd_right (Int.dvd_natAbs.mpr dvd_rfl)
    have hcb : IsCoprime (b' : ℤ) (n s₀) :=
      (Nat.isCoprime_iff_coprime.mpr hb').of_isCoprime_of_dvd_right (Int.dvd_natAbs.mpr dvd_rfl)
    exact (hca.mul_left hcb).symm.dvd_of_dvd_mul_right h4
  have heq : n s₀ = m s₀ := by
    have := Int.natAbs_eq_of_dvd_dvd d1 d2
    rcases Int.natAbs_eq_natAbs_iff.mp this with h5 | h5
    · exact h5.symm
    · rw [h5] at hpos; nlinarith [sq_nonneg (n s₀)]
  have hprop : n s * m s₀ - n s₀ * m s = 0 := by
    obtain ⟨c, d, -, -, hk2⟩ := h ((n s * m s₀ - n s₀ * m s).natAbs + 1) (Nat.succ_pos _)
    have hd : (((n s * m s₀ - n s₀ * m s).natAbs + 1 : ℕ) : ℤ) ∣ n s * m s₀ - n s₀ * m s := by
      have e : n s * m s₀ - n s₀ * m s = (n s - c * d * m s) * m s₀ - (n s₀ - c * d * m s₀) * m s := by ring
      have h6 := dvd_sub (dvd_mul_of_dvd_left (hk2 s) (m s₀)) (dvd_mul_of_dvd_left (hk2 s₀) (m s))
      rwa [← e] at h6
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    rw [Int.natAbs_natCast]
    omega
  rw [heq] at hprop
  have : (n s - m s) * m s₀ = 0 := by linarith
  have := (mul_eq_zero.mp this).resolve_right hm
  linarith
