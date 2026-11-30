-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Iwa.iwa_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:37:27.384865+00:00
-- url     : https://prove2.me/submissions/db325338-ed5a-445c-b080-3237470ea510

import Mathlib
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_1c.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicPrimitiveVectorCompactRescaleStatement
import Definitions.hex_12.hex_11.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramOrbitCompactRepresentativeStatement
import Definitions.hex_b7.hex_b5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HyperbolicAndBlockOneNondegenerateStatement
import Definitions.hex_1f.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupLocallyCompactStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_d8.hex_f3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HyperbolicUnitaryStabilizerCocompact
import Theorems.hex_93.hex_b0.Thm_GlobalTheory_CompanionTheory_SW_Iwa_hform_eq
import Theorems.hex_44.hex_1c.Thm_GlobalTheory_CompanionTheory_SW_Iwa_hform_smul_right
import Theorems.hex_b4.hex_ba.Thm_GlobalTheory_CompanionTheory_SW_Iwa_hform_smul_left
import Theorems.hex_c2.hex_9c.Thm_GlobalTheory_CompanionTheory_SW_Iwa_partner_spec
import Theorems.hex_1f.hex_b8.Thm_GlobalTheory_CompanionTheory_SW_Iwa_continuous_pair
import Theorems.hex_24.hex_57.Thm_GlobalTheory_CompanionTheory_SW_Iwa_gram_pair
import Theorems.hex_8d.hex_ce.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_hform_eq
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d6.hex_21.Thm_GlobalTheory_CompanionTheory_SW_TraceCoord_hform_eq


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Iwa
variable {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] {N : ℕ}
namespace GlobalTheory.CompanionTheory.SW.Iwa
theorem _root_.solution {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (s : K →+* K) (hsc : Continuous s) (hs : ∀ x, s (s x) = x) (L Li : Matrix (Fin N) (Fin N) K)
    (hL : ∀ i j, s (L j i) = L i j) (hLi : Li * L = 1) (half : K) (hh : s half = half)
    (h2 : 2 * half = 1) (act : H → (Fin N → K) → Fin N → K)
    (hmul : ∀ g k v, act (g * k) v = act g (act k v)) (hone : ∀ v, act 1 v = v)
    (hsmul : ∀ g (a : K) v, act g (a • v) = a • act g v)
    (hpres : ∀ g x y, hform s L (act g x) (act g y) = hform s L x y)
    (X : Fin 2 → Fin N → K) (hX : ∀ a b, hform s L (X a) (X b) = (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) a b)
    (Ω : Set (Fin 1 → Fin N → K)) (hΩ : IsCompact Ω)
    (hprim : ∀ y : Fin 1 → Fin N → K, (∃ z : Fin N → K, z ⬝ᵥ y 0 = 1) →
      ∃ (a : Kˣ) (z : Fin 1 → Fin N → K), (a : K) • y ∈ Ω ∧ z ∈ Ω ∧ z 0 ⬝ᵥ ((a : K) • y) 0 = 1)
    (hproper : ∀ Ω₂ : Set (Fin 2 → Fin N → K), IsCompact Ω₂ → ∃ C : Set H, IsCompact C ∧ ∀ Y ∈ Ω₂,
      (∀ a b, hform s L (Y a) (Y b) = (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) a b) →
        ∃ c ∈ C, ∀ i, act c (X i) = Y i) :
    ∃ C : Set H, IsCompact C ∧ ∀ h : H, ∃ c ∈ C, ∃ a : Kˣ, act (h * c⁻¹) (X 0) = (a : K) • X 0 := by
  obtain ⟨C₀, hC₀, hprop⟩ := hproper _ ((hΩ.prod hΩ).image (continuous_pair s hsc L Li half))
  refine ⟨Inv.inv '' C₀, hC₀.image continuous_inv, fun h => ?_⟩
  have hG00 : hform s L (act h⁻¹ (X 0)) (act h⁻¹ (X 0)) = 0 := by
    rw [hpres, hX]; rfl
  have hG10 : hform s L (act h⁻¹ (X 1)) (act h⁻¹ (X 0)) = 1 := by
    rw [hpres, hX]; rfl
  have hunim : ∃ z : Fin N → K, z ⬝ᵥ (fun _ : Fin 1 => act h⁻¹ (X 0)) 0 = 1 := by
    refine ⟨(fun i => s (act h⁻¹ (X 1) i)) ᵥ* L, ?_⟩
    rw [← Matrix.dotProduct_mulVec, ← hform_eq]
    exact hG10
  obtain ⟨a, z, hay, hz, hza⟩ := hprim (fun _ => act h⁻¹ (X 0)) hunim
  have hww : hform s L ((a : K) • act h⁻¹ (X 0)) ((a : K) • act h⁻¹ (X 0)) = 0 := by
    rw [hform_smul_left, hform_smul_right, hG00, mul_zero, mul_zero]
  have hza' : z 0 ⬝ᵥ ((a : K) • act h⁻¹ (X 0)) = 1 := hza
  obtain ⟨p1, p2, p3⟩ := partner_spec s L Li half hs hL hLi hh h2 (z 0) ((a : K) • act h⁻¹ (X 0)) hww hza'
  have hmem : (![((a : K) • act h⁻¹ (X 0)), partner s L Li half (z 0) ((a : K) • act h⁻¹ (X 0))] : Fin 2 → Fin N → K)
      ∈ (fun p : (Fin 1 → Fin N → K) × (Fin 1 → Fin N → K) =>
      (![p.1 0, partner s L Li half (p.2 0) (p.1 0)] : Fin 2 → Fin N → K)) '' (Ω ×ˢ Ω) :=
    ⟨((a : K) • (fun _ => act h⁻¹ (X 0)), z), ⟨hay, hz⟩, rfl⟩
  obtain ⟨c, hc, hcY⟩ := hprop _ hmem (gram_pair s L _ _ hww p1 p2 p3)
  refine ⟨c⁻¹, ⟨c, hc, rfl⟩, a, ?_⟩
  have h0 : act c (X 0) = (a : K) • act h⁻¹ (X 0) := hcY 0
  rw [inv_inv, hmul, h0, hsmul, ← hmul, mul_inv_cancel, hone]
end GlobalTheory.CompanionTheory.SW.Iwa
