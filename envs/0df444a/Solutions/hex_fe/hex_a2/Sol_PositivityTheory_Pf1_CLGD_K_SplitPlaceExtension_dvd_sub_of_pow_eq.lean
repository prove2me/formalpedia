-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension.dvd_sub_of_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:07:04.818743+00:00
-- url     : https://prove2.me/submissions/a9fc9626-a14c-4fe6-8e22-1ac15e7c6fcb

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_69.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_SplitPlaceExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension
theorem solution {k : Type*} [Field k] [Fintype k] {q f m n : ℕ} (hq : 1 < q)
    (hk : Fintype.card k = q ^ f) (hmn : m ≤ n) (h : ∀ y : k, y ^ (q ^ n) = y ^ (q ^ m)) : f ∣ n - m := by
  classical
  have hf : f ≠ 0 := by
    rintro rfl
    have h0 := Fintype.one_lt_card (α := k)
    rw [hk, pow_zero] at h0
    exact lt_irrefl _ h0
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  have hord : orderOf g = q ^ f - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg]
    simp only [Nat.card_eq_fintype_card]
    rw [Fintype.card_units, hk]
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have h1 : (g ^ (q ^ m)) ^ (q ^ d) = g ^ (q ^ m) := by
    apply Units.ext
    push_cast
    rw [← pow_mul, ← pow_add]
    exact h g
  have hd1 : 1 ≤ q ^ d := Nat.one_le_pow _ _ (by omega)
  have h2 : g ^ (q ^ m * (q ^ d - 1)) = 1 := by
    have h3 : (g ^ (q ^ m)) ^ (q ^ d - 1) * g ^ (q ^ m) = g ^ (q ^ m) := by
      rw [← pow_succ, Nat.sub_add_cancel hd1, h1]
    rw [pow_mul]
    exact mul_eq_right.mp h3
  have h3 : q ^ f - 1 ∣ q ^ m * (q ^ d - 1) := hord ▸ orderOf_dvd_of_pow_eq_one h2
  have hq1 : 1 ≤ q ^ f := Nat.one_le_pow _ _ (by omega)
  have hcop : Nat.Coprime (q ^ f - 1) (q ^ m) := by
    have c1 : Nat.Coprime (q ^ f - 1) (q ^ f) := by
      obtain ⟨N, hN⟩ : ∃ N, q ^ f = N + 1 := ⟨q ^ f - 1, by omega⟩
      rw [hN, Nat.add_sub_cancel]
      exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right N)
    exact (c1.coprime_dvd_right (dvd_pow_self q hf)).pow_right m
  have h4 : q ^ f - 1 ∣ q ^ d - 1 := hcop.dvd_of_dvd_mul_left h3
  have h5 : Nat.gcd (q ^ f - 1) (q ^ d - 1) = q ^ f - 1 := Nat.gcd_eq_left h4
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at h5
  have h6 : q ^ Nat.gcd f d = q ^ f := by
    have := Nat.one_le_pow (Nat.gcd f d) q (by omega)
    omega
  have h7 : Nat.gcd f d = f := Nat.pow_right_injective hq h6
  exact h7 ▸ Nat.gcd_dvd_right f d
