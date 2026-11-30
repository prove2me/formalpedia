-- Prove2me | solution 1 for GlobalTheory.ChevalleySUnits.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:47:57.202836+00:00
-- url     : https://prove2.me/submissions/63882332-e289-4357-b810-7a5a3a139eee

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_f1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChevalleyUnits
import Definitions.hex_8f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowDescentCyclotomic
import Definitions.hex_76.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFrobFixesRootOfOneModPlace
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsNumberFieldFg
import Definitions.hex_b2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKummerField
import Theorems.hex_73.hex_d1.Thm_GlobalTheory_ChevalleySUnits_exists_kummer_field
import Theorems.hex_7b.hex_af.Thm_GlobalTheory_ChevalleySUnits_exists_integral_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2c.hex_39.Thm_GlobalTheory_exists_pow_descent_cyclotomic
import Theorems.hex_05.hex_fa.Thm_GlobalTheory_frob_fixes_root_of_one_mod
import Theorems.hex_6d.hex_31.Thm_P2M_GlobalTheory_Published_chebotarevDegreeOne__50981e18e528
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.ChevalleySUnits
namespace GlobalTheory.ChevalleySUnits
theorem _root_.solution (E : Type) [Field E] [NumberField E] (Γ : Subgroup Eˣ) [Group.FG Γ] (S : Finset (HeightOneSpectrum (𝓞 E)))
    (l r : ℕ) (hl : l.Prime) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 E)), Disjoint S T ∧
      ∀ x ∈ Γ, (∀ t ∈ T, t.valuation E ((x : E) - 1) < 1) → ∃ y : E, y ^ (l ^ r) = x := by
  classical
  obtain ⟨M, hM, -, hdesc⟩ := GlobalTheory.exists_pow_descent_cyclotomic E l r hl
  haveI : NeZero M := ⟨hM.ne'⟩
  haveI : CharZero (AlgebraicClosure E) :=
    charZero_of_injective_algebraMap (algebraMap E (AlgebraicClosure E)).injective
  obtain ⟨ζ, hζr⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic M (AlgebraicClosure E))
    (Polynomial.degree_cyclotomic_pos M _ hM).ne'
  have hζ : IsPrimitiveRoot ζ M := Polynomial.isRoot_cyclotomic_iff.mp hζr
  set K : IntermediateField E (AlgebraicClosure E) := IntermediateField.adjoin E {ζ} with hK
  have hζint : IsIntegral E ζ := (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  haveI : FiniteDimensional E K := IntermediateField.adjoin.finiteDimensional hζint
  haveI : NumberField K := NumberField.of_module_finite E K
  haveI : IsAlgClosure K (AlgebraicClosure E) := ⟨inferInstance, Algebra.IsAlgebraic.extendScalars (algebraMap E K).injective⟩
  let ζK : K := ⟨ζ, IntermediateField.mem_adjoin_simple_self E ζ⟩
  have hζK : IsPrimitiveRoot ζK M :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap K (AlgebraicClosure E)) hζ
      (algebraMap K (AlgebraicClosure E)).injective
  obtain ⟨L, hLfin, hLgal, hLroots⟩ := exists_kummer_field E K (AlgebraicClosure E) Γ M hM ζK hζK
  haveI := hLfin
  haveI := hLgal

  have hSne : ∀ s : HeightOneSpectrum (𝓞 E), ∃ b ∈ s.asIdeal, b ≠ 0 :=
    fun s => Submodule.exists_mem_ne_zero_of_ne_bot s.ne_bot
  choose a ha ha0 using hSne
  set N : 𝓞 E := (M : 𝓞 E) * ∏ s ∈ S, a s with hN
  have hN0 : N ≠ 0 := by
    rw [hN]
    refine mul_ne_zero (by exact_mod_cast hM.ne') (Finset.prod_ne_zero_iff.mpr fun s _ => ha0 s)
  set N' : 𝓞 K := algebraMap (𝓞 E) (𝓞 K) N with hN'
  have hN'0 : N' ≠ 0 := by
    rw [hN']
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) (𝓞 K))).mpr hN0
  set MainNotions : Set (HeightOneSpectrum (𝓞 K)) := {w | N' ∈ w.asIdeal} with hSK
  have hSKfin : MainNotions.Finite := by
    have hI : Ideal.span {N'} ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact hN'0
    refine (Ideal.finite_factors hI).subset ?_
    intro w hw
    exact Ideal.dvd_span_singleton.mpr hw
  have hcheb := fun τ : L ≃ₐ[K] L =>
    GlobalTheory.Published.chebotarevDegreeOne' K (AlgebraicClosure E) L τ MainNotions hSKfin
  choose v hvS _ B hB _ σ hσ hres using hcheb
  refine ⟨Finset.univ.image (fun τ => HeightOneSpectrum.under (𝓞 E) (v τ)), ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro s hs hsT
    obtain ⟨τ, -, hτ⟩ := Finset.mem_image.mp hsT
    apply hvS τ
    show N' ∈ (v τ).asIdeal
    have has : a s ∈ (HeightOneSpectrum.under (𝓞 E) (v τ)).asIdeal := hτ ▸ ha s
    have hdvd : a s ∣ N := Dvd.dvd.mul_left (Finset.dvd_prod_of_mem a hs) _
    obtain ⟨c, hc⟩ := hdvd
    rw [hN', hc, map_mul]
    exact Ideal.mul_mem_right _ _ has
  · intro x hx hxT
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap E (AlgebraicClosure E) (x : E)) hM
    have hwL : w ∈ L := hLroots ⟨x, hx⟩ w hw
    have hfix : ∀ τ : L ≃ₐ[K] L, τ ⟨w, hwL⟩ = ⟨w, hwL⟩ := by
      intro τ
      set t := HeightOneSpectrum.under (𝓞 E) (v τ) with ht
      have htT : t ∈ Finset.univ.image (fun τ => HeightOneSpectrum.under (𝓞 E) (v τ)) :=
        Finset.mem_image.mpr ⟨τ, Finset.mem_univ _, rfl⟩
      obtain ⟨d, z, hd0, hz, hz1⟩ := exists_integral_mul t (x : E) (hxT t htT) M hM
      have hzK : algebraMap (𝓞 E) (𝓞 K) z - 1 ∈ (v τ).asIdeal := by
        have h1 : z - 1 ∈ (v τ).asIdeal.comap (algebraMap (𝓞 E) (𝓞 K)) := hz1
        rw [Ideal.mem_comap, map_sub, map_one] at h1
        exact h1
      have hMv : ((M : ℕ) : 𝓞 K) ∉ (v τ).asIdeal := by
        intro hMin
        apply hvS τ
        show N' ∈ (v τ).asIdeal
        rw [hN', hN, map_mul, map_natCast]
        exact Ideal.mul_mem_right _ _ hMin
      have hroot : (algebraMap E (AlgebraicClosure E) d * w) ^ M =
          algebraMap K (AlgebraicClosure E) ((algebraMap (𝓞 E) (𝓞 K) z : 𝓞 K) : K) := by
        have hzc : ((algebraMap (𝓞 E) (𝓞 K) z : 𝓞 K) : K) = algebraMap E K (z : E) := rfl
        rw [hzc, ← IsScalarTower.algebraMap_apply, hz, mul_pow, hw, map_mul, map_pow]
      have hσw := GlobalTheory.frob_fixes_root_of_one_mod K (AlgebraicClosure E) M ζK hζK (v τ) hMv (B τ) (hB τ) (σ τ)
        (hσ τ) _ hzK _ hroot
      have hσd : (σ τ) (algebraMap E (AlgebraicClosure E) d) = algebraMap E (AlgebraicClosure E) d := by
        rw [IsScalarTower.algebraMap_apply E K (AlgebraicClosure E)]
        exact (σ τ).commutes _
      have hdΩ : algebraMap E (AlgebraicClosure E) d ≠ 0 := (_root_.map_ne_zero _).mpr hd0
      rw [map_mul, hσd] at hσw
      have hσw' : (σ τ) w = w := mul_left_cancel₀ hdΩ hσw
      apply Subtype.ext
      rw [← hres τ]
      change ((σ τ).restrictNormal L ⟨w, hwL⟩ : AlgebraicClosure E) = w
      have hc := AlgEquiv.restrictNormal_commutes (σ τ) L ⟨w, hwL⟩
      exact hc.trans hσw'
    have hbot : (⟨w, hwL⟩ : L) ∈ (⊥ : IntermediateField K L) := (IsGalois.mem_bot_iff_fixed _).mpr hfix
    rw [IntermediateField.mem_bot] at hbot
    obtain ⟨k, hk⟩ := hbot
    have hwK : w ∈ K := by
      have hkw : ((k : K) : AlgebraicClosure E) = w := congrArg Subtype.val hk
      rw [← hkw]
      exact k.2
    exact hdesc (AlgebraicClosure E) ζ hζ (x : E) w hwK hw
end GlobalTheory.ChevalleySUnits
