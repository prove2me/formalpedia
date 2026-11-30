-- Prove2me | solution 1 for Formalism.ExponentWindows.down_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:35:15.380195+00:00
-- url     : https://prove2.me/submissions/f3f72aca-2c43-47ab-bca0-ed8914f88da1

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_01.hex_e7.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DescentEstimateDownUp
import Theorems.hex_a0.hex_30.Thm_Formalism_ExponentWindows_coprimeRat_pow_pow
import Theorems.hex_aa.hex_51.Thm_Formalism_ExponentWindows_coprimeRat_prod_left
import Theorems.hex_00.hex_b4.Thm_Formalism_ExponentWindows_unitDist_ne_zero
import Theorems.hex_a8.hex_d8.Thm_Formalism_ExponentWindows_mem_of_mul_mem_coprime
import Theorems.hex_44.hex_98.Thm_Formalism_ExponentWindows_mem_span_prod
import Theorems.hex_22.hex_5f.Thm_Formalism_ExponentWindows_extF_cst
import Theorems.hex_3a.hex_41.Thm_Formalism_ExponentWindows_extF_eq_zero
import Theorems.hex_0f.hex_3e.Thm_Formalism_ExponentWindows_extF_mem_of_levelCond
import Theorems.hex_95.hex_4c.Thm_Formalism_ExponentWindows_mem_span_pow_of_uniformizer_mul
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {ℓ ell r : ℕ} {p : ℕ → PowerSeries O}
    {H b : ℕ → ℕ} {kind : ℕ → Kind} {V : ℕ → Submodule O (Fin r → O)}
    (hP : DistinguishedFamily ϖ ℓ ell p) (hup : ∀ s < ell, kind s = Kind.up → b s ≤ H s)
    {s₁ : ℕ} (hs₁ : s₁ < ell) (hk₁ : kind s₁ = Kind.down) {y : Fin r → PowerSeries O}
    (hII : II ϖ p H b kind V ell y) (φ : (Fin r → O) →ₗ[O] O) (hφ : ∀ v ∈ V s₁, φ v = 0)
    (d : Fin r → O) (k : ℕ)
    (h₁ : LevelCond ϖ (p s₁) (H s₁) (b s₁) (kind s₁) (V s₁)
      (PowerSeries.C (ϖ ^ k) • y - abelian₂ p H ell • cst d)) :
    ∃ w : PowerSeries O, PowerSeries.C (ϖ ^ k) * w -
      (∏ s ∈ Finset.range ell, p s ^ (if kind s = Kind.up then b s else 0)) *
        PowerSeries.C (φ d) ∈ Ideal.span {p s₁ ^ b s₁} := by
  have hΛs : ∀ s < ell, abelian₂ p H ell = p s ^ H s * ∏ t ∈ (Finset.range ell).erase s, p t ^ H t :=
    fun s hs => (Finset.mul_prod_erase _ _ (Finset.mem_range.2 hs)).symm
  have hmem : ∀ s ∈ Finset.range ell, extF φ y ∈
      Ideal.span {p s ^ (fun t => if kind t = Kind.up then H t - b t else H t) s} := by
    intro s hs
    obtain ⟨d', k', h'⟩ := hII s (Finset.mem_range.1 hs)
    exact extF_mem_of_levelCond hϖ φ (hP.1 s (Finset.mem_range.1 hs))
      (hΛs s (Finset.mem_range.1 hs)) (hup s (Finset.mem_range.1 hs)) h'
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp
    (mem_span_prod hϖ hP _ (extF φ y) (Finset.range ell) subset_rfl hmem)
  refine ⟨w, ?_⟩
  have hΛ : abelian₂ p H ell =
      (∏ s ∈ Finset.range ell, p s ^ (if kind s = Kind.up then H s - b s else H s)) *
        ∏ s ∈ Finset.range ell, p s ^ (if kind s = Kind.up then b s else 0) := by
    unfold abelian₂
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun s hs => ?_)
    rw [← pow_add]
    congr 1
    split_ifs with hk
    · have := hup s (Finset.mem_range.1 hs) hk; omega
    · simp
  have hPE : (∏ s ∈ Finset.range ell, p s ^ (if kind s = Kind.up then H s - b s else H s)) =
      p s₁ ^ H s₁ * ∏ s ∈ (Finset.range ell).erase s₁,
        p s ^ (if kind s = Kind.up then H s - b s else H s) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hs₁)]
    simp [hk₁]
  rw [hk₁] at h₁
  obtain ⟨N, c, z, hc, hz⟩ := h₁
  have e := congrArg (extF φ) hz
  simp only [map_smul, map_sub, map_add, extF_cst, smul_eq_mul, extF_eq_zero φ hφ hc, mul_zero,
    zero_add] at e
  rw [← hw, hΛ, hPE] at e
  have hne : p s₁ ^ H s₁ ≠ 0 := pow_ne_zero _ (unitDist_ne_zero (hP.1 s₁ hs₁))
  have h2 : (PowerSeries.C (ϖ ^ N) * (PowerSeries.C (ϖ ^ k) * w -
      (∏ s ∈ Finset.range ell, p s ^ (if kind s = Kind.up then b s else 0)) *
        PowerSeries.C (φ d))) *
      (∏ s ∈ (Finset.range ell).erase s₁, p s ^ (if kind s = Kind.up then H s - b s else H s)) =
      p s₁ ^ b s₁ * extF φ z := by
    apply mul_left_cancel₀ hne
    linear_combination e
  have hcop : CoprimeRat ϖ
      (∏ s ∈ (Finset.range ell).erase s₁, p s ^ (if kind s = Kind.up then H s - b s else H s))
      (p s₁ ^ b s₁) := by
    refine coprimeRat_prod_left _ _ (fun s hs => ?_)
    exact coprimeRat_pow_pow (hP.2 s (Finset.mem_range.1 (Finset.mem_of_mem_erase hs)) s₁ hs₁
      (Finset.ne_of_mem_erase hs)) _ _
  have h3 := mem_of_mul_mem_coprime hϖ (hP.1 s₁ hs₁) (b s₁) hcop
    (Ideal.mem_span_singleton'.mpr ⟨extF φ z, by rw [h2, mul_comm]⟩)
  exact mem_span_pow_of_uniformizer_mul O ϖ hϖ _ _ (hP.1 s₁ hs₁) _ N _ h3
end Formalism.ExponentWindows
