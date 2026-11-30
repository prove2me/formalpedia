-- Prove2me | solution 1 for RootFieldNumerics.RF.Smooth.pres_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:35:26.892032+00:00
-- url     : https://prove2.me/submissions/76836f55-5a9e-448b-a06c-4f2992abcef6

import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_50.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariantStatement
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_ba.hex_ba.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsUnitMetric
import Theorems.hex_4f.hex_09.Thm_RootFieldNumerics_RF_Smooth_evC_mul
import Theorems.hex_e6.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_mConeMap_homog

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
namespace RootFieldNumerics.RF.Smooth
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {Ω : Type} [Field Ω]
private theorem homog_mul_lemma_3 {p q : MRing J} {d1 d2 : K → ℕ} (hp : IsMultiHomog p d1)
    (hq : IsMultiHomog q d2) : IsMultiHomog (p * q) (d1 + d2) := by
  classical
  intro m hm k
  obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hm)
  simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, hp m1 hm1 k, hq m2 hm2 k]
end RootFieldNumerics.RF.Smooth
end
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
open RootFieldNumerics RootFieldNumerics.RF RootFieldNumerics.RF.Smooth
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {Ω : Type} [Field Ω]
namespace RootFieldNumerics.RF.Smooth
theorem _root_.solution {y : (Σ k, J k) → Ω} (hP : IsMultiHomogIdeal (mCoordIdeal y)) (a : K → ℤ) (c₀ : Ω)
    {w : (Σ k, J k) → ℂ} (hw : ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0) (hn : w ∉ mcPts (mCoordIdeal y)) :
    ∃ g h dg dh, Pres y a c₀ g h dg dh ∧ evC w g ≠ 0 ∧ evC w h ≠ 0 := by
  classical
  have hne : ∃ f ∈ mCoordIdeal y, evC w f ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hn ⟨hw, fun f hf => hc f hf⟩
  obtain ⟨S, hS, hPS⟩ := hP
  have hgen : ∃ s0 ∈ S, evC w s0 ≠ 0 := by
    by_contra hc
    push_neg at hc
    obtain ⟨f, hf, hfw⟩ := hne
    let φ : MRing J →+* ℂ := (MvPolynomial.eval w).comp (MvPolynomial.map (Int.castRingHom ℂ))
    have hle : mCoordIdeal y ≤ RingHom.ker φ := by
      rw [hPS, Ideal.span_le]
      intro s hs
      exact RingHom.mem_ker.2 (hc s hs)
    exact hfw (RingHom.mem_ker.1 (hle hf))
  obtain ⟨s0, hs0S, hs0⟩ := hgen
  obtain ⟨e, he⟩ := hS s0 hs0S
  have hs0y : aeval y s0 = 0 := by
    have h1 : s0 ∈ mCoordIdeal y := hPS ▸ Ideal.subset_span hs0S
    rw [mCoordIdeal, RingHom.mem_ker, mConeMap_homog y he] at h1
    have hX : (∏ k, (X k : MvPolynomial K Ω) ^ e k) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (X_ne_zero k)
    exact C_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hX)
  choose i hi using hw
  let mon : (K → ℕ) → MRing J := fun n =>
    monomial (Finsupp.equivFunOnFinite.symm fun p => if p.2 = i p.1 then n p.1 else 0) 1
  have hmon : ∀ n, IsMultiHomog (mon n) n := by
    intro n m hm k
    have hm' := MvPolynomial.support_monomial_subset hm
    rw [Finset.mem_singleton] at hm'
    subst hm'
    simp [Finset.sum_ite_eq']
  have hmonw : ∀ n, evC w (mon n) ≠ 0 := by
    intro n
    simp only [mon, evC, MvPolynomial.map_monomial, MvPolynomial.eval_monomial, map_one, one_mul]
    rw [Finsupp.prod]
    refine Finset.prod_ne_zero_iff.2 fun p hp => ?_
    rcases p with ⟨k, j⟩
    have hj : j = i k := by
      by_contra hj
      simp [hj] at hp
    subst hj
    exact pow_ne_zero _ (hi k)
  clear_value mon
  refine ⟨s0 * mon (fun k => (a k).toNat), s0 * mon (fun k => (-a k).toNat),
    e + fun k => (a k).toNat, e + fun k => (-a k).toNat,
    ⟨homog_mul_lemma_3 he (hmon _), homog_mul_lemma_3 he (hmon _), fun k => ?_, ?_⟩, ?_, ?_⟩
  · show ((e k + (a k).toNat : ℕ) : ℤ) - ((e k + (-a k).toNat : ℕ) : ℤ) = a k
    push_cast
    omega
  · rw [map_mul, map_mul, hs0y, zero_mul, zero_mul, mul_zero]
  · rw [evC_mul]
    exact mul_ne_zero hs0 (hmonw _)
  · rw [evC_mul]
    exact mul_ne_zero hs0 (hmonw _)
end RootFieldNumerics.RF.Smooth
