-- Prove2me | solution 1 for GlobalTheory.DiagAH.eq_diagonal_of_comm
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T03:19:50.264944+00:00
-- url     : https://prove2.me/submissions/735ddea7-ea13-4c25-be76-6f045788c01e

import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_2c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertUniformizationStatement
import Definitions.hex_90.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertRealMultiplicationStatement
import Definitions.hex_4c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalFrameStatement
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DiagAH
theorem solution {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}
    (Hm : Matrix (Fin n) (Fin n) ℂ) (hH : Hm.IsHermitian) (e : Fin n → (F →+* ℂ)) (he : Function.Injective e)
    (h : ∀ (a : 𝓞 F) i j, e i (a : F) * Hm i j = Hm i j * starRingEnd ℂ (e j (a : F))) :
    Hm = Matrix.diagonal fun j ↦ ((Hm j j).re : ℂ) := by
  have hconj : ∀ (φ : F →+* ℂ) (x : F), starRingEnd ℂ (φ x) = φ x := by
    intro φ x
    have hr : NumberField.ComplexEmbedding.IsReal φ := by
      have := IsTotallyReal.isReal (NumberField.InfinitePlace.mk φ)
      exact NumberField.InfinitePlace.isReal_mk_iff.1 this
    have := RingHom.congr_fun hr x
    simpa using this
  have hex : ∀ φ ψ : F →+* ℂ, φ ≠ ψ → ∃ a : 𝓞 F, φ (a : F) ≠ ψ (a : F) := by
    intro φ ψ hne
    by_contra hc
    simp only [not_exists, not_not] at hc
    apply hne
    ext x
    obtain ⟨y, m, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (𝓞 F)) x
    simp only [IsFractionRing.mk'_eq_div, map_div₀, hc]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    have h2 := hH.apply i i
    exact (Complex.conj_eq_iff_re.1 h2).symm
  · rw [Matrix.diagonal_apply_ne _ hij]
    have hne : e i ≠ e j := fun h' => hij (he h')
    obtain ⟨a, ha⟩ := hex _ _ hne
    have h1 := h a i j
    rw [hconj] at h1
    have h3 : (e i (a : F) - e j (a : F)) * Hm i j = 0 := by
      rw [sub_mul, h1]; ring
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 ha)
