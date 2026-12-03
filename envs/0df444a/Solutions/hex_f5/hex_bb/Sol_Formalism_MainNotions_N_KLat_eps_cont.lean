-- Prove2me | solution 1 for Formalism.MainNotions.N.KLat.eps_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:36:42.29361+00:00
-- url     : https://prove2.me/submissions/31cb0a66-8a2b-4daa-80a0-9288a9028eaa

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_8e.hex_57.Thm_Formalism_NG_IdemLiftAlt_mul_mem_left
import Theorems.hex_92.hex_8b.Thm_Formalism_NG_IdemLiftAlt_mul_mem_right
import Theorems.hex_ba.hex_d4.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLat
open Matrix
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
namespace Formalism.MainNotions.N.KLat
theorem _root_.solution (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (hO : PadicCoeff ℓ O) {Ek Ω : Type} [Field Ek] [Field Ω] [Algebra Ek Ω]
    [CharZero Ω] [IsAlgClosed Ω] (ε : (Ω ≃ₐ[Ek] Ω) →* Oˣ) (hc : IsCycG ℓ ε) :
    Continuous fun g => ((ε g : Oˣ) : O) := by
  haveI := hO.ring
  have hB : ∀ U ∈ nhds (0 : O), ∃ n : ℕ, ((Ideal.span {(ℓ : O) ^ n} : Ideal O) : Set O) ⊆ U := by
    intro U hU
    obtain ⟨k, hk⟩ := (isAdic_iff.1 hO.adic).2 U hU
    exact ⟨k, fun x hx => hk ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_pow hO.p_mem k) hx)⟩
  have hA : ∀ n : ℕ, ∃ W : Set (Ω ≃ₐ[Ek] Ω), IsOpen W ∧ (1 : Ω ≃ₐ[Ek] Ω) ∈ W ∧
      ∀ h ∈ W, ((ε h : Oˣ) : O) - 1 ∈ Ideal.span {(ℓ : O) ^ n} := by
    intro n
    have hN : 0 < ℓ ^ n := pow_pos hℓ.out.pos n
    haveI : NeZero ((ℓ ^ n : ℕ) : Ω) := ⟨Nat.cast_ne_zero.2 hN.ne'⟩
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (ℓ ^ n) Ω)
      (Polynomial.degree_cyclotomic_pos _ Ω hN).ne'
    have hprim : IsPrimitiveRoot ζ (ℓ ^ n) := Polynomial.isRoot_cyclotomic_iff.1 hζ
    have hint : IsIntegral Ek ζ := IsIntegral.of_pow hN (by rw [hprim.pow_eq_one]; exact isIntegral_one)
    haveI : FiniteDimensional Ek (IntermediateField.adjoin Ek {ζ}) :=
      IntermediateField.adjoin.finiteDimensional hint
    refine ⟨((IntermediateField.adjoin Ek {ζ}).fixingSubgroup : Set (Ω ≃ₐ[Ek] Ω)),
      IntermediateField.fixingSubgroup_isOpen _, (IntermediateField.adjoin Ek {ζ}).fixingSubgroup.one_mem,
      fun h hh => ?_⟩
    have hfix : h ζ = ζ := by
      first
        | exact ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hh) ζ (IntermediateField.mem_adjoin_simple_self Ek ζ)
        | exact (IntermediateField.mem_fixingSubgroup_iff _).1 hh ζ (IntermediateField.mem_adjoin_simple_self Ek ζ)
        | exact hh ⟨ζ, IntermediateField.mem_adjoin_simple_self Ek ζ⟩
    obtain ⟨a, ha1, ha2⟩ := hc h n ζ hprim.pow_eq_one
    rw [hfix] at ha1
    have hz : ζ ≠ 0 := hprim.ne_zero hN.ne'
    have hdvd : ((ℓ ^ n : ℕ) : ℤ) ∣ (a : ℤ) - 1 := by
      rw [← hprim.zpow_eq_one_iff_dvd, zpow_sub₀ hz, zpow_natCast, zpow_one, ← ha1, div_self hz]
    obtain ⟨m, hm⟩ := hdvd
    have hm' := congrArg (Int.cast : ℤ → O) hm
    push_cast at hm'
    have he : ((ε h : Oˣ) : O) - 1 = (((ε h : Oˣ) : O) - a) + (ℓ : O) ^ n * (m : O) := by
      linear_combination hm'
    rw [he]
    exact Ideal.add_mem _ ha2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [continuous_iff_continuousAt]
  intro g₀
  refine Filter.tendsto_def.2 fun V hV => ?_
  have hV' : (fun x => ((ε g₀ : Oˣ) : O) + x) ⁻¹' V ∈ nhds (0 : O) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨n, hn⟩ := hB _ hV'
  obtain ⟨W, hWo, hW1, hW⟩ := hA n
  have hWn : (fun g => g₀⁻¹ * g) ⁻¹' W ∈ nhds g₀ :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hWo.mem_nhds hW1)
  refine Filter.mem_of_superset hWn fun g hg => ?_
  have h1 := hW _ hg
  have hg' : g = g₀ * (g₀⁻¹ * g) := by group
  have he : ((ε g : Oˣ) : O) = ((ε g₀ : Oˣ) : O) + ((ε g₀ : Oˣ) : O) * (((ε (g₀⁻¹ * g) : Oˣ) : O) - 1) := by
    conv_lhs => rw [hg']
    rw [map_mul, Units.val_mul]
    ring
  rw [Set.mem_preimage, he]
  exact hn (Ideal.mul_mem_left _ _ h1)
end Formalism.MainNotions.N.KLat
