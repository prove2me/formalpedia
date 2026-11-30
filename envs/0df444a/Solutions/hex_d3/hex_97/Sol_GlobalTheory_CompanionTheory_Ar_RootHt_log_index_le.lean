-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.log_index_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:03:04.806372+00:00
-- url     : https://prove2.me/submissions/f1c34927-108a-417d-bbc6-3719bfbc4298

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_6f.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FieldChange
import Definitions.hex_23.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseHeight
import Definitions.hex_c3.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogCardQuotientBound
import Theorems.hex_a7.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_IndexLog_place_le_iSup
import Theorems.hex_e8.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_IndexLog_support_log_finite
import Theorems.hex_38.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_IndexLog_log_card_eq
import Theorems.hex_0b.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_IndexLog_abs_finsum_le
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_25.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_finsum_log_finitePlace_natCast_57ee4ad9864c
import Theorems.hex_5a.hex_26.Thm_P2M_GroundTheory_Heights__Heights_hasFiniteMulSupport_iSup_place_6bf3c48ba8b2
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.RootHt
theorem _root_.solution :
    ∀ (L : Type) [Field L] [NumberField L] (Bc : Type) [AddCommGroup Bc] [Module (𝓞 L) Bc]
    (F₀ F₁ : Submodule (𝓞 L) Bc) (φ : F₁ →ₗ[𝓞 L] L) (s : F₁) (m : ℕ) (ρ : FinitePlace L → ℝ),
    F₁.FG → (∀ x, φ x = 0 ↔ (x : Bc) ∈ F₀) → φ s ≠ 0 → 0 < m → (∀ v, 0 < ρ v) → (Function.mulSupport ρ).Finite →
    (∀ v : FinitePlace L, (∀ x, v (φ x) ≤ (v (m : L))⁻¹ * ρ v) ∧ ∃ x, v (m : L) * ρ v ≤ v (φ x)) →
    |Real.log (Nat.card (F₁ ⧸ (F₀ ⊔ Submodule.span (𝓞 L) {(s : Bc)}).comap F₁.subtype)) -
      ∑ᶠ v : FinitePlace L, (Real.log (ρ v) - Real.log (v (φ s)))| ≤ Module.finrank ℚ L * Real.log m := by
  intro L _ _ Bc _ _ F₀ F₁ φ s m ρ hfg hker hs hm hρ hρf hloc
  classical
  haveI : Module.Finite (𝓞 L) F₁ := Module.Finite.iff_fg.mpr hfg
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := 𝓞 L) (M := F₁)
  have hC : (F₀ ⊔ Submodule.span (𝓞 L) {(s : Bc)}).comap F₁.subtype =
      (Submodule.span (𝓞 L) {φ s}).comap φ := by
    ext x
    simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_sup,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨f, hf, _, ⟨r, rfl⟩, hx⟩
      refine ⟨r, ?_⟩
      have hmem : ((x - r • s : F₁) : Bc) ∈ F₀ := by
        have : ((x - r • s : F₁) : Bc) = f := by
          rw [Submodule.coe_sub, Submodule.coe_smul, ← hx]; abel
        rw [this]; exact hf
      have := (hker _).mpr hmem
      rw [map_sub, map_smul, sub_eq_zero] at this
      exact this.symm
    · rintro ⟨r, hr⟩
      have h0 : φ (x - r • s) = 0 := by rw [map_sub, map_smul, hr, sub_self]
      refine ⟨_, (hker _).mp h0, _, ⟨r, rfl⟩, ?_⟩
      rw [Submodule.coe_sub, Submodule.coe_smul]; abel
  rw [hC, IndexLog.log_card_eq φ g hg s hs]
  have hmL : (m : L) ≠ 0 := by exact_mod_cast hm.ne'
  have hvm : ∀ v : FinitePlace L, 0 < v (m : L) := fun v ↦ FinitePlace.pos_iff.mpr hmL
  have hvs : ∀ v : FinitePlace L, 0 < v (φ s) := fun v ↦ FinitePlace.pos_iff.mpr hs
  have hne : Nonempty (Fin n) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    apply hs
    have hs' : s ∈ Submodule.span (𝓞 L) (Set.range g) := hg ▸ Submodule.mem_top
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hs'
    rw [hs', map_zero]
  have hlow : ∀ v : FinitePlace L, v (m : L) * ρ v ≤ ⨆ i, v (φ (g i)) := fun v ↦ by
    obtain ⟨x, hx⟩ := (hloc v).2
    exact hx.trans (IndexLog.place_le_iSup φ g hg v x)
  have hup : ∀ v : FinitePlace L, (⨆ i, v (φ (g i))) ≤ (v (m : L))⁻¹ * ρ v := fun v ↦
    ciSup_le fun i ↦ (hloc v).1 (g i)
  have hvt : ∀ v : FinitePlace L, 0 < ⨆ i, v (φ (g i)) := fun v ↦
    (mul_pos (hvm v) (hρ v)).trans_le (hlow v)
  have fs := IndexLog.support_log_finite (FinitePlace.hasFiniteMulSupport hs)
  have fm := IndexLog.support_log_finite (FinitePlace.hasFiniteMulSupport hmL)
  have fρ := IndexLog.support_log_finite hρf
  have hy0 : (fun i ↦ φ (g i)) ≠ 0 := fun h ↦ by
    have hs' : s ∈ Submodule.span (𝓞 L) (Set.range g) := hg ▸ Submodule.mem_top
    have hle : Submodule.span (𝓞 L) (Set.range g) ≤ LinearMap.ker φ :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact congrFun h i)
    exact hs (hle hs')
  have ft := IndexLog.support_log_finite (hasFiniteMulSupport_iSup_place hy0)
  have e : ∑ᶠ v : FinitePlace L, (Real.log (⨆ i, v (φ (g i))) - Real.log (v (φ s))) -
        ∑ᶠ v : FinitePlace L, (Real.log (ρ v) - Real.log (v (φ s))) =
      ∑ᶠ v : FinitePlace L, (Real.log (⨆ i, v (φ (g i))) - Real.log (ρ v)) := by
    rw [finsum_sub_distrib ft fs, finsum_sub_distrib fρ fs, finsum_sub_distrib ft fρ]
    ring
  rw [e]
  have hb : ∀ v : FinitePlace L, |Real.log (⨆ i, v (φ (g i))) - Real.log (ρ v)| ≤ -Real.log (v (m : L)) := by
    intro v
    have h1 := Real.log_le_log (mul_pos (hvm v) (hρ v)) (hlow v)
    have h2 := Real.log_le_log (hvt v) (hup v)
    rw [Real.log_mul (hvm v).ne' (hρ v).ne'] at h1
    rw [Real.log_mul (inv_ne_zero (hvm v).ne') (hρ v).ne', Real.log_inv] at h2
    rw [abs_le]
    constructor <;> linarith
  have hfin : (Function.support fun v : FinitePlace L ↦ -Real.log (v (m : L))).Finite := by
    simpa [Function.support_neg] using fm
  refine (IndexLog.abs_finsum_le hfin hb).trans (le_of_eq ?_)
  rw [finsum_neg_distrib, finsum_log_finitePlace_natCast hm, neg_neg]
end GlobalTheory.CompanionTheory.Ar.RootHt
