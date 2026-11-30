-- Prove2me | solution 1 for GlobalTheory.CodimDual.trace_mem_localization_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:11:45.084666+00:00
-- url     : https://prove2.me/submissions/6925a3e4-6b16-4bf5-8aae-a7392ed9be96

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_91.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdDifferentIdealIffPowSuccDvdMap
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_0a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemLocalizationIffForallPrime
import Theorems.hex_ad.hex_14.Thm_GlobalTheory_CodimDual_core_mp
import Theorems.hex_f2.hex_05.Thm_GlobalTheory_CodimDual_core_mpr
import Theorems.hex_47.hex_92.Thm_GlobalTheory_CodimDual_gen_up
import Theorems.hex_40.hex_aa.Thm_GlobalTheory_CodimDual_loc_down
import Theorems.hex_c8.hex_2d.Thm_GlobalTheory_CodimDual_mem_range_iff
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
open GlobalTheory GlobalTheory.CodimDual
namespace GlobalTheory.CodimDual
theorem _root_.solution (A F K : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [Field F] [Field K] [Algebra A F] [IsFractionRing A F] [Algebra F K] [Algebra A K] [IsScalarTower A F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] (hchar : ∀ n : ℕ, n ≠ 0 → IsUnit (n : A))
    (p : Ideal A) [hp : p.IsPrime] (hp1 : p.height = 1) (t : A) (hpt : p = Ideal.span {t})
    (hdata : ∀ Q : Ideal (integralClosure A K), Q.IsPrime → Q.under A = p →
      ∃ (s : integralClosure A K) (e : ℕ), 1 ≤ e ∧ s ∈ Q ∧ (∀ y ∈ Q, ∃ c r, r ∉ Q ∧ r * y = c * s) ∧
        (∃ a r : integralClosure A K, a ∉ Q ∧ r ∉ Q ∧ r * algebraMap A _ t = a * s ^ e)) (z : K) :
    (∀ b : integralClosure A K, ∃ r c : A, r ∉ p ∧ algebraMap A F r * Algebra.trace F K (z * b) = algebraMap A F c) ↔
      ∀ Q : Ideal (integralClosure A K), Q.IsPrime → Q.under A = p →
        ∀ (s : integralClosure A K) (e : ℕ), 1 ≤ e → s ∈ Q → (∀ y ∈ Q, ∃ c r, r ∉ Q ∧ r * y = c * s) →
          (∃ a r : integralClosure A K, a ∉ Q ∧ r ∉ Q ∧ r * algebraMap A _ t = a * s ^ e) →
          ∃ c r : integralClosure A K, r ∉ Q ∧ (r : K) * ((s : K) ^ (e - 1) * z) = c := by
  let Ap := Localization.subalgebra.ofField F p.primeCompl p.primeCompl_le_nonZeroDivisors
  haveI : IsLocalization.AtPrime Ap p := inferInstance
  haveI : IsDiscreteValuationRing Ap := GlobalTheory.isDiscreteValuationRing_of_height_eq_one p hp1 Ap
  haveI : CharZero (IsLocalRing.ResidueField Ap) := charZero_of_inj_zero fun n hn => by
    by_contra h
    have := ((hchar n h).map ((IsLocalRing.residue Ap).comp (algebraMap A Ap))).ne_zero
    rw [map_natCast] at this
    exact this hn
  let B := integralClosure A K
  let Bp := integralClosure Ap K
  haveI : IsDedekindDomain Bp := integralClosure.isDedekindDomain Ap F K
  haveI : Module.Finite Ap Bp := IsIntegralClosure.finite Ap F K Bp
  haveI : IsFractionRing Bp K := integralClosure.isFractionRing_of_finite_extension F K
  have hinj : Function.Injective (algebraMap Ap K) := by
    rw [IsScalarTower.algebraMap_eq Ap F K]
    exact (algebraMap F K).injective.comp (IsFractionRing.injective Ap F)
  haveI : FaithfulSMul Ap Bp := (faithfulSMul_iff_algebraMap_injective Ap Bp).2 fun x y h =>
    hinj (congrArg (fun w : Bp => (w : K)) h)
  haveI : Module.IsTorsionFree Ap Bp := inferInstance
  letI : Algebra B Bp := (RingHom.codRestrict B.val.toRingHom Bp fun b => IsIntegral.tower_top (A := Ap) b.2).toAlgebra
  haveI : IsScalarTower B Bp K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower A B Bp := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization (Algebra.algebraMapSubmonoid K p.primeCompl) K := IsLocalization.self (by
    rintro _ ⟨a, ha, rfl⟩
    rw [IsUnit.mem_submonoid_iff, IsScalarTower.algebraMap_apply A Ap K]
    exact (IsLocalization.map_units Ap (⟨a, ha⟩ : p.primeCompl)).map _)
  let M := Algebra.algebraMapSubmonoid B p.primeCompl
  haveI : IsLocalization M Bp := IsLocalization.integralClosure (R := A) (S := K) (Rf := Ap) (Sf := K) p.primeCompl
  have hπ : IsLocalRing.maximalIdeal Ap = Ideal.span {algebraMap A Ap t} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p Ap]
    conv_lhs => rw [hpt]
    rw [Ideal.map_span, Set.image_singleton]
  have hrel : ∀ (s a r : B) (e : ℕ), r * algebraMap A B t = a * s ^ e →
      algebraMap B Bp r * algebraMap Ap Bp (algebraMap A Ap t) = algebraMap B Bp a * algebraMap B Bp s ^ e := by
    intro s a r e h
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B Bp, ← map_mul, h, map_mul, map_pow]
  constructor
  · intro hL Q hQ hQp s e he hsQ hs ⟨a, r, ha, hr, h⟩
    have hz : ∀ b : Bp, Algebra.trace F K (z * algebraMap Bp K b) ∈ (algebraMap Ap F).range := by
      intro b
      obtain ⟨⟨b0, _, m, hm, rfl⟩, hb⟩ := IsLocalization.surj M b
      obtain ⟨r, c, hr, h⟩ := hL b0
      refine (mem_range_iff p _).2 ⟨r * m, c, fun h' => (hp.mem_or_mem h').elim hr hm, ?_⟩
      have e1 : (b0 : K) = (b : K) * algebraMap A K m := (congrArg (fun w : Bp => (w : K)) hb).symm
      have e2 : z * (b0 : K) = algebraMap A F m • (z * algebraMap Bp K b) := by
        rw [e1, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
        change _ = _ * (z * (b : K))
        ring
      rw [← h, e2, map_smul, map_mul, smul_eq_mul, mul_assoc]
    have hdis : Disjoint (M : Set B) (Q : Set B) := by
      rw [Set.disjoint_left]
      rintro _ ⟨m, hm, rfl⟩ hmQ
      exact hm (hQp ▸ hmQ : m ∈ p)
    haveI := IsLocalization.isPrime_of_isPrime_disjoint M Bp Q hQ hdis
    have hu := IsLocalization.under_map_of_isPrime_disjoint M Bp hQ hdis
    generalize Ideal.map (algebraMap B Bp) Q = Q' at *
    subst hu
    obtain ⟨c', r', hr', h'⟩ := core_mp F K _ hπ z hz Q' (algebraMap B Bp s) e he hsQ (gen_up M Q' s hs) _ _ ha hr
      (hrel s a r e h)
    exact loc_down M Q' _ c' r' hr' h'
  · intro hR b
    refine (mem_range_iff (A' := Ap) p _).1 (core_mpr F K _ hπ z (fun Q' hQ' => ?_) (algebraMap B Bp b))
    have hQp : (Q'.under B).under A = p := by
      have h1 : Q'.under Ap = IsLocalRing.maximalIdeal Ap :=
        IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q')
      rw [Ideal.under_under, ← Ideal.under_under (B := Ap), h1]
      ext x
      exact IsLocalization.AtPrime.to_map_mem_maximal_iff Ap p x
    obtain ⟨s, e, he, hsQ, hs, a, r, ha, hr, h⟩ := hdata (Q'.under B) inferInstance hQp
    obtain ⟨c, r', hr', h'⟩ := hR (Q'.under B) inferInstance hQp s e he hsQ hs ⟨a, r, ha, hr, h⟩
    exact ⟨algebraMap B Bp s, e, he, hsQ, gen_up M Q' s hs, ⟨_, _, ha, hr, hrel s a r e h⟩,
      algebraMap B Bp c, algebraMap B Bp r', hr', h'⟩
end GlobalTheory.CodimDual
