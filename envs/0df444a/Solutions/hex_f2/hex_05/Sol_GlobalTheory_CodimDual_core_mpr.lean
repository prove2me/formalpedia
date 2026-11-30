-- Prove2me | solution 1 for GlobalTheory.CodimDual.core_mpr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:10:08.029421+00:00
-- url     : https://prove2.me/submissions/0be10733-773b-442e-8265-61fa0c368205

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_91.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdDifferentIdealIffPowSuccDvdMap
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_0a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemLocalizationIffForallPrime
import Theorems.hex_a5.hex_3c.Thm_GlobalTheory_CodimDual_loc_pow
import Theorems.hex_6d.hex_6a.Thm_GlobalTheory_CodimDual_different_exponent
import Theorems.hex_a7.hex_c2.Thm_GlobalTheory_CodimDual_trace_mem_iff
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm



set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
open GlobalTheory GlobalTheory.CodimDual
variable {A B : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B] [CharZero (IsLocalRing.ResidueField A)]
variable (F K : Type) [Field F] [Field K] [Algebra A F] [IsFractionRing A F] [Algebra B K] [IsFractionRing B K]
  [Algebra F K] [Algebra A K] [IsScalarTower A F K] [IsScalarTower A B K] [FiniteDimensional F K]
  [Algebra.IsSeparable F K]
namespace GlobalTheory.CodimDual
theorem _root_.solution (π : A) (hπ : IsLocalRing.maximalIdeal A = Ideal.span {π}) (z : K)
    (hz : ∀ Q : Ideal B, Q.IsMaximal → ∃ (s : B) (e : ℕ), 1 ≤ e ∧ s ∈ Q ∧ (∀ y ∈ Q, ∃ c r : B, r ∉ Q ∧ r * y = c * s) ∧
      (∃ a r : B, a ∉ Q ∧ r ∉ Q ∧ r * algebraMap A B π = a * s ^ e) ∧
      ∃ c r : B, r ∉ Q ∧ algebraMap B K r * (algebraMap B K s ^ (e - 1) * z) = algebraMap B K c) :
    ∀ b : B, Algebra.trace F K (z * algebraMap B K b) ∈ (algebraMap A F).range := by
  rw [trace_mem_iff (A := A) F K z]
  intro d hd
  let I : Ideal B := (LinearMap.range (Algebra.linearMap B K)).comap
    (LinearMap.toSpanSingleton B K (z * algebraMap B K d))
  have hI : ∀ r : B, r ∈ I ↔ ∃ c : B, algebraMap B K c = algebraMap B K r * (z * algebraMap B K d) := by
    intro r
    simp only [I, Submodule.mem_comap, LinearMap.mem_range, LinearMap.toSpanSingleton_apply, Algebra.smul_def,
      Algebra.linearMap_apply]
  have htop : I = ⊤ := by
    by_contra hne
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨s, e, he, hsQ, hs, ⟨a, r, ha, hr, h⟩, c, r', hr', hc⟩ := hz Q hQ
    obtain ⟨h1, -⟩ := different_exponent π hπ Q s e he hsQ hs a r ha hr h
    obtain ⟨c', r'', hr'', e'⟩ := loc_pow Q s hs (e - 1) d (Ideal.dvd_iff_le.1 h1 hd)
    refine (hQ.isPrime.mem_or_mem (hle ((hI (r' * r'')).2 ⟨c * c', ?_⟩))).elim hr' hr''
    have e2 := congrArg (algebraMap B K) e'
    simp only [map_mul, map_pow] at e2 ⊢
    linear_combination (-algebraMap B K c') * hc - (algebraMap B K r' * z) * e2
  obtain ⟨c, hc⟩ := (hI 1).1 (htop ▸ Submodule.mem_top)
  exact ⟨c, by simpa using hc⟩
end GlobalTheory.CodimDual
