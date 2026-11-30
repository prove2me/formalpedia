-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.isDegOn_of_tens_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:41:48.114498+00:00
-- url     : https://prove2.me/submissions/91a2d632-1ae6-4e56-ba39-e81f8afddc20

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_42.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GradedDegreeFormulaStatement
import Definitions.hex_1f.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExistStatement
import Definitions.hex_15.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundGenericStatement
import Definitions.hex_f3.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundCharZeroStatement
import Definitions.hex_a6.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundOfFlagStatement
import Definitions.hex_5d.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianLineMetricBoundStatement
import Definitions.hex_69.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogCardQuotientBoundStatement
import Definitions.hex_08.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRatioProductFormulaStatement
import Definitions.hex_7b.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtComplexEmbeddingStatement
import Definitions.hex_99.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtComplexEmbeddingStatement
import Definitions.hex_13.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelValueLiftStatement
import Definitions.hex_e7.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramDetNeZeroOfIndepStatement
import Definitions.hex_57.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLineDegreeFormula
import Theorems.hex_a6.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_Flag_tens_gen
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt
open GroundTheory.Heights₂.Heights
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {K : Type} [Fintype K] {J : K → Type}
  {y : (Σ k, J k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.RootHt
theorem _root_.solution {Λ : Lat ξ Ω} (hΛ : ∀ p, ∃ t, Λ.IsGenAt p t) {a : K → ℤ} {e₀ : Ω}
    (h : (Lat.tens (fun _ : Unit => Λ) fun _ => -1).IsDegOn Set.univ y a e₀) :
    Λ.IsDegOn Set.univ y (-a) e₀⁻¹ := by
  refine ⟨inv_ne_zero h.1, fun p hp c hc => ?_⟩
  obtain ⟨t, ht⟩ := hΛ p
  have tg := Flag.tens_gen (fun _ : Unit => Λ) (fun _ => -1) p (fun _ => t) fun _ => ht
  have hs := h.2 p hp c hc
  rw [tg.2] at hs
  simp only [Finset.univ_unique, Finset.prod_singleton, _root_.zpow_neg, zpow_one] at hs
  set g : Ω := (∏ k, y ⟨k, c k⟩ ^ a k) • e₀ with hg
  have hy : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k hk => hc.1 (Finset.prod_eq_zero (Finset.mem_univ k) hk)
  have hg0 : g ≠ 0 := by
    rw [hg, smul_eq_mul]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hy k)) h.1
  have hgi : (∏ k, y ⟨k, c k⟩ ^ (-a) k) • e₀⁻¹ = g⁻¹ := by
    rw [hg, smul_eq_mul, smul_eq_mul, mul_inv, ← Finset.prod_inv_distrib]
    simp [_root_.zpow_neg]
  rw [hgi, ht.2]
  have h1 : t⁻¹ ∈ Submodule.span (regAt ξ p) {g} := hs ▸ Submodule.mem_span_singleton_self _
  have h2 : g ∈ Submodule.span (regAt ξ p) {t⁻¹} := hs ▸ Submodule.mem_span_singleton_self _
  obtain ⟨r₁, hr₁⟩ := Submodule.mem_span_singleton.mp h1
  obtain ⟨r₂, hr₂⟩ := Submodule.mem_span_singleton.mp h2
  have ht0 := ht.1
  have e₁ : (r₁ : Ω) * g = t⁻¹ := hr₁
  have e₂ : (r₂ : Ω) * t⁻¹ = g := hr₂
  apply le_antisymm
  · refine (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.mem_span_singleton.mpr ⟨r₂, ?_⟩)
    show (r₂ : Ω) * g⁻¹ = t
    have hr : (r₂ : Ω) = g * t := by
      calc (r₂ : Ω) = r₂ * t⁻¹ * t := by field_simp
        _ = g * t := by rw [e₂]
    rw [hr]; field_simp
  · refine (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.mem_span_singleton.mpr ⟨r₁, ?_⟩)
    show (r₁ : Ω) * t = g⁻¹
    have hr : (r₁ : Ω) = t⁻¹ * g⁻¹ := by
      calc (r₁ : Ω) = r₁ * g * g⁻¹ := by field_simp
        _ = t⁻¹ * g⁻¹ := by rw [e₁]
    rw [hr]; field_simp
end GlobalTheory.CompanionTheory.Ar.RootHt
