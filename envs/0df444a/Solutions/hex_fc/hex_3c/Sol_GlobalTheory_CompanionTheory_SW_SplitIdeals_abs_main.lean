-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.SplitIdeals.abs_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:38:40.98586+00:00
-- url     : https://prove2.me/submissions/916fd52c-2c45-4b10-a3f2-5b6f54e833b1

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_1b.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorIntegerRingAlmostAllPlaces
import Definitions.hex_70.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPower
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_1e.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBasisIntegralOrder
import Theorems.hex_36.hex_33.Thm_GlobalTheory_CompanionTheory_SW_SplitIdeals_br_mul
import Theorems.hex_69.hex_44.Thm_GlobalTheory_CompanionTheory_SW_SplitIdeals_br_diag
import Theorems.hex_81.hex_7d.Thm_GlobalTheory_CompanionTheory_SW_SplitIdeals_br_swap
import Theorems.hex_2f.hex_6e.Thm_GlobalTheory_CompanionTheory_SW_SplitIdeals_br_inj
import Theorems.hex_c5.hex_48.Thm_GlobalTheory_CompanionTheory_SW_SplitIdeals_exists_br
import Theorems.hex_95.hex_7e.Thm_GlobalTheory_CompanionTheory_SW_SplitIdeals_br_mem_iff
import Theorems.hex_d5.hex_55.Thm_GlobalTheory_CompanionTheory_SW_SplitIdeals_pow_eq_of_unit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.SplitIdeals
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
namespace GlobalTheory.CompanionTheory.SW.SplitIdeals
theorem _root_.solution (Rs : Subring K) (τ : A →+* A) (B : Module.Basis (Fin 2) K A) (hB0 : B 0 = 1)
    (e : K) (h2 : (2 : K) ≠ 0) (he : e ≠ 0) (hδ : B 1 * B 1 = algebraMap K A (e ^ 2))
    (hτa : ∀ c, τ (algebraMap K A c) = algebraMap K A c) (hτδ : τ (B 1) = -B 1)
    (heR : e ∈ Rs) (heR' : e⁻¹ ∈ Rs) (h2R : (2 : K)⁻¹ ∈ Rs)
    (ϖ : K) (hϖ0 : ϖ ≠ 0) (hϖR : ϖ ∈ Rs) (hϖ' : ϖ⁻¹ ∉ Rs)
    (hfac : ∀ a ∈ Rs, a ≠ 0 → ∃ (u : K) (n : ℕ), u ∈ Rs ∧ u⁻¹ ∈ Rs ∧ a = u * ϖ ^ n)
    (S : Set A) (hS : ∀ y, y ∈ S ↔ ∀ j, B.repr y j ∈ Rs) :
    ¬ IsField A ∧ ∃ c : ℕ × ℕ → A, (∀ i, IsUnit (c i) ∧ c i ∈ S) ∧
      (∀ i : ℕ × ℕ, algebraMap K A (ϖ ^ (i.1 + i.2)) = τ (c i) * c i) ∧
      (∀ x ∈ S, IsUnit x → ∃ i, ∃ u ∈ S, ∃ u' ∈ S, u * u' = 1 ∧ x = c i * u) ∧
      (∀ i j, ∀ u ∈ S, ∀ u' ∈ S, u * u' = 1 → c i = c j * u → i = j) := by
  have hmul := br_mul (B 1) e h2 he hδ
  have hone : br (B 1) e (1 : K) 1 = 1 := by rw [br_diag _ _ h2, map_one]
  have hzero : br (B 1) e (0 : K) 0 = 0 := by rw [br_diag _ _ h2, map_zero]
  have hinj : ∀ {a b a' b' : K}, br (B 1) e a b = br (B 1) e a' b' → a = a' ∧ b = b' :=
    fun h => br_inj B hB0 e h2 he h
  have hmem : ∀ a b : K, br (B 1) e a b ∈ S ↔ a ∈ Rs ∧ b ∈ Rs := fun a b =>
    (hS _).trans (br_mem_iff Rs B hB0 e h2 he heR heR' h2R a b)
  have hall : ∀ y : A, ∃ a b : K, y = br (B 1) e a b := fun y => by
    obtain ⟨a, b, h, -, -⟩ := exists_br B hB0 e h2 he y
    exact ⟨a, b, h⟩
  refine ⟨fun hf => ?_, fun i => br (B 1) e (ϖ ^ i.1) (ϖ ^ i.2), ?_, ?_, ?_, ?_⟩
  · have hne : br (B 1) e (1 : K) 0 ≠ 0 := fun h => by
      rw [← hzero] at h
      exact one_ne_zero (hinj h).1
    have hne' : br (B 1) e (0 : K) 1 ≠ 0 := fun h => by
      rw [← hzero] at h
      exact one_ne_zero (hinj h).2
    obtain ⟨w, hw⟩ := hf.mul_inv_cancel hne
    have h0 : br (B 1) e (1 : K) 0 * br (B 1) e (0 : K) 1 = 0 := by
      rw [hmul, mul_zero, zero_mul, hzero]
    apply hne'
    calc br (B 1) e (0 : K) 1 = (br (B 1) e (1 : K) 0 * w) * br (B 1) e (0 : K) 1 := by
          rw [hw, one_mul]
      _ = (br (B 1) e (1 : K) 0 * br (B 1) e (0 : K) 1) * w := by ring
      _ = 0 := by rw [h0, zero_mul]
  · intro i
    refine ⟨IsUnit.of_mul_eq_one (br (B 1) e ((ϖ ^ i.1)⁻¹) ((ϖ ^ i.2)⁻¹)) ?_, ?_⟩
    · rw [hmul, mul_inv_cancel₀ (pow_ne_zero _ hϖ0), mul_inv_cancel₀ (pow_ne_zero _ hϖ0), hone]
    · exact (hmem _ _).2 ⟨Rs.pow_mem hϖR _, Rs.pow_mem hϖR _⟩
  · intro i
    show _ = τ (br (B 1) e (ϖ ^ i.1) (ϖ ^ i.2)) * br (B 1) e (ϖ ^ i.1) (ϖ ^ i.2)
    rw [br_swap _ _ τ hτa hτδ, hmul, ← br_diag (B 1) e h2, pow_add, mul_comm (ϖ ^ i.2)]
  · intro x hx hxu
    obtain ⟨a, b, rfl⟩ := hall x
    obtain ⟨ha, hb⟩ := (hmem a b).1 hx
    obtain ⟨w, hw⟩ := hxu.exists_right_inv
    obtain ⟨a', b', rfl⟩ := hall w
    rw [hmul, ← hone] at hw
    obtain ⟨h1, h2'⟩ := hinj hw
    have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one h1
    have hb0 : b ≠ 0 := left_ne_zero_of_mul_eq_one h2'
    obtain ⟨u₁, i₁, hu₁, hu₁', rfl⟩ := hfac a ha ha0
    obtain ⟨u₂, i₂, hu₂, hu₂', rfl⟩ := hfac b hb hb0
    have hu₁0 : u₁ ≠ 0 := left_ne_zero_of_mul ha0
    have hu₂0 : u₂ ≠ 0 := left_ne_zero_of_mul hb0
    refine ⟨(i₁, i₂), br (B 1) e u₁ u₂, (hmem _ _).2 ⟨hu₁, hu₂⟩, br (B 1) e u₁⁻¹ u₂⁻¹,
      (hmem _ _).2 ⟨hu₁', hu₂'⟩, ?_, ?_⟩
    · rw [hmul, mul_inv_cancel₀ hu₁0, mul_inv_cancel₀ hu₂0, hone]
    · show _ = br (B 1) e (ϖ ^ i₁) (ϖ ^ i₂) * br (B 1) e u₁ u₂
      rw [hmul, mul_comm u₁, mul_comm u₂]
  · intro i j u hu u' hu' huu h
    obtain ⟨a, b, rfl⟩ := hall u
    obtain ⟨a', b', rfl⟩ := hall u'
    obtain ⟨ha, hb⟩ := (hmem a b).1 hu
    obtain ⟨ha', hb'⟩ := (hmem a' b').1 hu'
    rw [hmul, ← hone] at huu
    obtain ⟨h1, h2'⟩ := hinj huu
    have h' : br (B 1) e (ϖ ^ i.1) (ϖ ^ i.2) = br (B 1) e (ϖ ^ j.1 * a) (ϖ ^ j.2 * b) := by
      rw [← hmul]; exact h
    obtain ⟨e1, e2⟩ := hinj h'
    exact Prod.ext (pow_eq_of_unit Rs ϖ hϖ0 hϖR hϖ' ha ha' h1 e1)
      (pow_eq_of_unit Rs ϖ hϖ0 hϖR hϖ' hb hb' h2' e2)
end GlobalTheory.CompanionTheory.SW.SplitIdeals
